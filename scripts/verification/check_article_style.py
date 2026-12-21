"""Reject new article-authoring style findings using Lean's parser."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from article_layer_advisory import CONTENT_ROLES, ROOT, STRUCTURAL_ROLES
from sync_registry import is_semantics_test


def git(*args, check=True):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, check=check)


def changed_articles(base, head):
    revisions = [base, head] if base else ["--cached"]
    paths = git(
        "diff", *revisions, "--name-only", "-z", "--no-renames", "--diff-filter=ACM",
        "--", "CnLaw/Semantics",
    ).stdout.decode("utf-8").split("\0")
    for path in paths:
        if not path.endswith(".lean") or is_semantics_test(ROOT / path, ROOT):
            continue
        after = git("show", f"{head if base else ''}:{path}").stdout
        before = git("show", f"{base or 'HEAD'}:{path}", check=False).stdout
        if b"formalized_article" in after or b"formalized_article" in before:
            yield path, before, after


def rollout_base(base, branch):
    policy = Path(__file__).resolve().relative_to(ROOT).as_posix()
    if git("cat-file", "-e", f"{base}:{policy}", check=False).returncode == 0:
        return base
    initial = git("log", "--first-parent", "--diff-filter=A", "--reverse",
                  "--format=%H", branch, "--", policy).stdout.decode().splitlines()
    if len(initial) != 1:
        raise ValueError("Cannot locate a unique article style policy introduction on the PR branch")
    return git("rev-parse", "--verify", f"{initial[0]}^1").stdout.decode().strip()


def findings(document):
    if not document["articles"]:
        return []
    rows = list(document["style"])
    for article in document["articles"]:
        for leaf in article["bareLeaves"]:
            if leaf["role"] in CONTENT_ROLES | STRUCTURAL_ROLES:
                rows.append({
                    "line": leaf["line"], "kind": leaf["reason"],
                    "text": leaf["quotation"],
                    "scope": leaf.get("ownerText"),
                })
    return rows


def new_findings(base, staged):
    def identity(row):
        return row["kind"], row["text"], row.get("scope")

    existing = Counter(map(identity, findings(base)))
    for row in findings(staged):
        key = identity(row)
        if existing[key]:
            existing[key] -= 1
        else:
            yield row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", help="compare committed revisions instead of staged changes")
    parser.add_argument("--head", default="HEAD", help="candidate revision when using --base")
    parser.add_argument("--rollout-branch", help="PR head for the first policy rollout")
    args = parser.parse_args()
    if args.rollout_branch and not args.base:
        parser.error("--rollout-branch requires --base")
    if args.head != "HEAD" and not args.base:
        parser.error("--head requires --base")
    base = rollout_base(args.base, args.rollout_branch) if args.rollout_branch else args.base
    articles = list(changed_articles(base, args.head))
    if not articles:
        return 0
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        inputs = []
        for number, (path, base, staged) in enumerate(articles):
            before = directory / f"{number}-base.lean"
            after = directory / f"{number}-staged.lean"
            before.write_bytes(base)
            after.write_bytes(staged)
            inputs.append((path, before, after))
        manifest = directory / "inputs.txt"
        manifest.write_text(
            "\n".join(str(file) for _, before, after in inputs for file in (before, after)),
            encoding="utf-8",
        )
        # A Git hook inherits index and worktree variables. Lake may launch Git
        # in a dependency checkout, where those variables refer to the wrong repo.
        git_environment = set(git("rev-parse", "--local-env-vars").stdout.decode().split())
        parser_environment = {k: v for k, v in os.environ.items() if k not in git_environment}
        output = subprocess.run(
            ["lake", "env", "lean", str(ROOT / "scripts/verification/PrintArticleLayers.lean")],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
            env={**parser_environment, "CNLAW_ARTICLE_LAYER_INPUT": str(manifest), "CNLAW_ARTICLE_STYLE": "1"},
        )
        if output.returncode:
            print(output.stdout + output.stderr, file=sys.stderr, end="")
            print("Article style audit failed. Build CnLaw.Syntax.Article and retry.", file=sys.stderr)
            return 1
        documents = json.loads(output.stdout)

    failed = False
    for path, before, after in inputs:
        base, staged = documents[str(before)], documents[str(after)]
        if base["parseError"] or staged["parseError"]:
            print(f"{path}: cannot parse the baseline or staged article for style audit", file=sys.stderr)
            failed = True
            continue
        for row in new_findings(base, staged):
            first_line = next((line.strip() for line in row["text"].splitlines() if line.strip()), "")
            print(f'{path}:{row["line"]}: {row["kind"]}: {first_line[:130]}', file=sys.stderr)
            failed = True
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
