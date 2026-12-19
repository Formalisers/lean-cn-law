#!/usr/bin/env python3
"""Audited auto-merge engine for converged Ready PRs in lean-cn-law.

Solves the structural 'reviewed-but-unmerged' bottleneck without relaxing any
constitutional quality bar. Enforces all Step-6 merge preconditions from
`.agents/skills/lean-cn-law-pr-review/SKILL.md` fail-closed before invoking
`gh pr merge --squash --match-head-commit <40-char-sha>`:

1. Open, non-Draft PR targeting `main`.
2. Zero blocking labels (`needs-legal-review`, `needs-owner-decision`, `do-not-merge`).
3. Zero unresolved review threads (fail-closed if paginated/incomplete).
4. Mergeable (`MERGEABLE` and `CLEAN`/`HAS_HOOKS`), re-verified right before merge.
5. Both required checks (`verify` and `verify-national`) `COMPLETED`/`SUCCESS` on
   the exact 40-char `headRefOid`.
6. Complete review history (`hasPreviousPage == false`) with at least one trusted
   non-author human reviewer (`OWNER`, `MEMBER`, or `COLLABORATOR`) giving formal
   `APPROVED` or `VERDICT: CONVERGED` on the exact `headRefOid`, and zero active
   objections (`CHANGES_REQUESTED` / `VERDICT: CHANGES_REQUIRED`) on `headRefOid`.
7. High-Impact PRs (per `repo_rsi_digest.is_high_impact_infra_path`) require an
   explicit V2 `High-Impact` verified `CONVERGED` audit on `headRefOid` and are
   prioritized ahead of ordinary PRs (fast-track lane).
8. Stale `CHANGES_REQUESTED` on older commits is cleared only when the SAME
   reviewer subsequently approved/converged on `headRefOid`; a stale objection
   from a *different* trusted reviewer holds the PR for human verification.
9. Stacked-PR safety: never merges a PR if another open PR targets its head branch.
10. Atomic race-free merge with `--squash --match-head-commit <sha>` (never
    `--delete-branch`), bounded by `--max-merges` per run.
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Sequence

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import repo_rsi_digest as rsi  # noqa: E402

DEFAULT_REPO = "lean-cn-law/lean-cn-law"
BLOCKING_LABELS: frozenset[str] = frozenset(
    {
        "needs-legal-review",
        "needs-owner-decision",
        "do-not-merge",
    }
)
TRUSTED_ASSOCIATIONS: frozenset[str] = frozenset({"OWNER", "MEMBER", "COLLABORATOR"})
REQUIRED_CHECKS: tuple[str, ...] = ("verify", "verify-national")
MERGEABLE_STATES: frozenset[str] = frozenset({"CLEAN", "HAS_HOOKS"})
READY_LABEL = "ready-to-merge"

_PR_FIELDS = """
number title url state isDraft baseRefName headRefName headRefOid
mergeable mergeStateStatus createdAt updatedAt
author { login }
headRepositoryOwner { login }
labels(first: 25) {
  pageInfo { hasNextPage }
  nodes { name }
}
files(first: 100) {
  pageInfo { hasNextPage }
  nodes { path }
}
reviewThreads(first: 50) {
  pageInfo { hasNextPage }
  nodes { isResolved }
}
reviews(last: 100) {
  pageInfo { hasPreviousPage }
  nodes {
    author { login __typename }
    authorAssociation
    state
    body
    submittedAt
    commit { oid }
  }
}
commits(last: 1) {
  nodes {
    commit {
      oid
      statusCheckRollup {
        contexts(first: 30) {
          pageInfo { hasNextPage }
          nodes {
            ... on CheckRun { name status conclusion }
            ... on StatusContext { context state }
          }
        }
      }
    }
  }
}
"""

_LIGHTWEIGHT_PR_FIELDS = """
number title url state isDraft baseRefName headRefName headRefOid updatedAt
author { login }
headRepositoryOwner { login }
labels(first: 25) {
  pageInfo { hasNextPage }
  nodes { name }
}
reviews(last: 30) {
  pageInfo { hasPreviousPage }
  nodes {
    author { login __typename }
    authorAssociation
    state
    body
    commit { oid }
  }
}
"""

LIST_OPEN_PRS_QUERY = f"""
query($owner: String!, $name: String!, $cursor: String) {{
  repository(owner: $owner, name: $name) {{
    pullRequests(states: OPEN, first: 100, after: $cursor, orderBy: {{field: UPDATED_AT, direction: DESC}}) {{
      pageInfo {{ hasNextPage endCursor }}
      nodes {{ {_LIGHTWEIGHT_PR_FIELDS} }}
    }}
  }}
}}
"""

SINGLE_PR_QUERY = f"""
query($owner: String!, $name: String!, $number: Int!) {{
  repository(owner: $owner, name: $name) {{
    pullRequest(number: $number) {{ {_PR_FIELDS} }}
  }}
}}
"""


@dataclasses.dataclass(frozen=True)
class MergeDecision:
    number: int
    title: str
    url: str
    author: str
    head_sha: str
    updated_at: str
    eligible: bool
    high_impact: bool
    action: str  # MERGE | HOLD_CI | HOLD_STALE_CROSS_CR | HOLD_STACKED | HOLD_HIGH_IMPACT | SKIP
    reasons: tuple[str, ...]
    converged_by: tuple[str, ...]
    stale_cross_reviewers: tuple[str, ...]
    needs_mergeability_refresh: bool = False


def _extract_checks(pr: dict[str, Any], head_sha: str) -> tuple[dict[str, tuple[str, str]], bool]:
    """Return ({check_name: (status, conclusion)}, complete_flag) for the exact HEAD commit."""
    commits = (pr.get("commits") or {}).get("nodes") or []
    if not commits:
        return {}, False
    commit_obj = commits[0].get("commit") or {}
    if commit_obj.get("oid") and commit_obj.get("oid") != head_sha:
        return {}, False
    rollup = commit_obj.get("statusCheckRollup")
    if not rollup:
        return {}, False
    ctx_conn = rollup.get("contexts") or {}
    complete = (ctx_conn.get("pageInfo") or {}).get("hasNextPage") is False
    checks: dict[str, tuple[str, str]] = {}
    for ctx in ctx_conn.get("nodes") or []:
        if not isinstance(ctx, dict):
            continue
        if "name" in ctx and ctx["name"]:
            checks[ctx["name"]] = (str(ctx.get("status") or ""), str(ctx.get("conclusion") or ""))
        elif "context" in ctx and ctx["context"]:
            st = str(ctx.get("state") or "")
            checks[ctx["context"]] = ("COMPLETED" if st in {"SUCCESS", "FAILURE", "ERROR"} else "IN_PROGRESS", st)
    return checks, complete


def _filter_trusted_reviews(reviews_nodes: Sequence[dict[str, Any]], author: str) -> list[dict[str, Any]]:
    """Keep only human, non-author, non-bot reviews from trusted repository members."""
    out: list[dict[str, Any]] = []
    author_cf = author.casefold()
    for review in reviews_nodes:
        if not isinstance(review, dict):
            continue
        reviewer = review.get("author") or {}
        login = reviewer.get("login")
        if (
            reviewer.get("__typename") != "User"
            or not login
            or login.casefold() == author_cf
            or rsi._is_ignored_bot_login(login)
            or review.get("state") in {"PENDING", "DISMISSED"}
        ):
            continue
        assoc = str(review.get("authorAssociation") or "").upper()
        if assoc not in TRUSTED_ASSOCIATIONS:
            continue
        out.append(review)
    return out


def _collect_open_same_repo_bases(prs: Sequence[dict[str, Any]], repo_owner: str) -> set[str]:
    """Return branch names currently targeted as baseRefName by any open PR (excluding main)."""
    bases: set[str] = set()
    for pr in prs:
        base = str(pr.get("baseRefName") or "")
        if base and base != "main":
            bases.add(base)
    return bases


def evaluate_pr(
    pr: dict[str, Any],
    *,
    open_non_main_bases: set[str] | frozenset[str] = frozenset(),
    repo_owner: str = "lean-cn-law",
    required_checks: Sequence[str] = REQUIRED_CHECKS,
    allow_high_impact: bool = True,
    all_file_paths: Sequence[str] | None = None,
) -> MergeDecision:
    """Deterministically evaluate whether a PR satisfies every constitutional merge gate."""
    number = int(pr.get("number") or 0)
    title = str(pr.get("title") or "")
    url = str(pr.get("url") or "")
    author = str((pr.get("author") or {}).get("login") or "")
    head_sha = str(pr.get("headRefOid") or "")
    updated_at = str(pr.get("updatedAt") or "")
    reasons: list[str] = []

    def decide(
        *,
        eligible: bool,
        high_impact: bool,
        action: str,
        converged_by: Sequence[str] = (),
        stale_cross: Sequence[str] = (),
        needs_refresh: bool = False,
    ) -> MergeDecision:
        return MergeDecision(
            number=number,
            title=title,
            url=url,
            author=author,
            head_sha=head_sha,
            updated_at=updated_at,
            eligible=eligible,
            high_impact=high_impact,
            action=action,
            reasons=tuple(reasons),
            converged_by=tuple(sorted(set(converged_by))),
            stale_cross_reviewers=tuple(sorted(set(stale_cross))),
            needs_mergeability_refresh=needs_refresh,
        )

    # Gate 1: Open, non-Draft, targeting main, valid 40-char SHA.
    if pr.get("state") != "OPEN":
        reasons.append(f"state={pr.get('state')}")
        return decide(eligible=False, high_impact=False, action="SKIP")
    if pr.get("isDraft"):
        reasons.append("draft PR")
        return decide(eligible=False, high_impact=False, action="SKIP")
    if pr.get("baseRefName") != "main":
        reasons.append(f"baseRefName={pr.get('baseRefName')} != main")
        return decide(eligible=False, high_impact=False, action="SKIP")
    if not author or not rsi._AUDIT_HEAD_SHA.fullmatch(head_sha):
        reasons.append("missing author or invalid 40-char headRefOid")
        return decide(eligible=False, high_impact=False, action="SKIP")

    # Gate 2: Labels complete & no blocking labels.
    labels_conn = pr.get("labels") or {}
    if (labels_conn.get("pageInfo") or {}).get("hasNextPage") is not False:
        reasons.append("truncated labels list")
        return decide(eligible=False, high_impact=False, action="SKIP")
    labels = {str(item.get("name") or "") for item in labels_conn.get("nodes") or []}
    blocked_labels = sorted(labels & BLOCKING_LABELS)
    if blocked_labels:
        reasons.append(f"blocking labels: {', '.join(blocked_labels)}")
        return decide(eligible=False, high_impact=False, action="SKIP")

    # Gate 6a: Determine High-Impact file scope (fail-closed if files truncated without override).
    if all_file_paths is not None:
        paths = list(all_file_paths)
        files_complete = True
    else:
        files_conn = pr.get("files") or {}
        files_complete = (files_conn.get("pageInfo") or {}).get("hasNextPage") is False
        paths = [str(item.get("path") or "") for item in files_conn.get("nodes") or []]
    if not files_complete or not paths:
        reasons.append("incomplete or empty changed files list")
        return decide(eligible=False, high_impact=True, action="SKIP")
    high_impact = any(rsi.is_high_impact_infra_path(p) for p in paths)

    # Gate 7: Trusted non-author reviews (complete history required).
    reviews_conn = pr.get("reviews") or {}
    if (reviews_conn.get("pageInfo") or {}).get("hasPreviousPage") is not False:
        reasons.append("truncated reviews history")
        return decide(eligible=False, high_impact=high_impact, action="SKIP")
    raw_reviews = reviews_conn.get("nodes") or []
    trusted_reviews = _filter_trusted_reviews(raw_reviews, author)

    # Track per-reviewer latest review on exact HEAD and on older commits.
    head_approved_by: set[str] = set()
    head_converged_by: set[str] = set()
    head_blocked_by: set[str] = set()
    older_latest_state: dict[str, str] = {}

    for rev in trusted_reviews:
        login = str((rev.get("author") or {}).get("login") or "")
        key = login.casefold()
        state = str(rev.get("state") or "")
        oid = str((rev.get("commit") or {}).get("oid") or "")
        body = str(rev.get("body") or "")
        if oid == head_sha:
            if state == "APPROVED":
                head_approved_by.add(login)
                head_blocked_by.discard(key)
            elif state == "CHANGES_REQUESTED":
                head_blocked_by.add(key)
                head_approved_by.discard(login)
                head_converged_by.discard(login)
            elif state == "COMMENTED":
                verdict, _, _ = rsi._audit_details(body, head_sha)
                if verdict == "CONVERGED":
                    head_converged_by.add(login)
                    head_blocked_by.discard(key)
                elif verdict == "CHANGES_REQUIRED" or verdict is None:
                    head_blocked_by.add(key)
                    head_converged_by.discard(login)
        else:
            if state in {"APPROVED", "CHANGES_REQUESTED"}:
                older_latest_state[key] = state
            elif state == "COMMENTED":
                verdict, _, _ = rsi._audit_details(body, oid)
                if verdict == "CHANGES_REQUIRED":
                    older_latest_state[key] = "CHANGES_REQUESTED"
                elif verdict == "CONVERGED":
                    older_latest_state[key] = "APPROVED"

    # Also cross-check against repo_rsi_digest._evaluate_head_reviews on the trusted review subset.
    trusted_node = {
        "headRefOid": head_sha,
        "reviews": {"pageInfo": {"hasPreviousPage": False}, "nodes": trusted_reviews},
    }
    rsi_converged, _, _, hi_verified, hi_status, has_objection = rsi._evaluate_head_reviews(
        trusted_node,
        author,
        high_impact_needed=high_impact,
    )

    if head_blocked_by or has_objection:
        reasons.append("active non-author objection or CHANGES_REQUESTED on HEAD")
        return decide(eligible=False, high_impact=high_impact, action="SKIP")

    all_positive = sorted(head_approved_by | head_converged_by)
    if not all_positive:
        reasons.append("no trusted non-author APPROVED or VERDICT: CONVERGED on HEAD")
        return decide(eligible=False, high_impact=high_impact, action="SKIP")

    # High-Impact PRs strictly require explicit V2 High-Impact verification (not a bare APPROVED).
    if high_impact:
        if not allow_high_impact:
            reasons.append("high-impact auto-merge disabled by flag")
            return decide(eligible=False, high_impact=True, action="HOLD_HIGH_IMPACT", converged_by=all_positive)
        if not (rsi_converged and hi_verified and hi_status == "VERIFIED"):
            reasons.append(f"high-impact PR requires explicit V2 High-Impact VERIFIED audit (got {hi_status})")
            return decide(eligible=False, high_impact=True, action="HOLD_HIGH_IMPACT", converged_by=all_positive)

    # Gate 8: Cross-reviewer stale CHANGES_REQUESTED safety.
    positive_keys = {u.casefold() for u in all_positive}
    stale_cross = sorted(k for k, st in older_latest_state.items() if st == "CHANGES_REQUESTED" and k not in positive_keys)
    if stale_cross:
        reasons.append(f"uncleared stale CHANGES_REQUESTED by other reviewer(s): {', '.join(stale_cross)}")
        return decide(
            eligible=False,
            high_impact=high_impact,
            action="HOLD_STALE_CROSS_CR",
            converged_by=all_positive,
            stale_cross=stale_cross,
        )

    # Gate 9: Stacked-PR safety (same-repo branch targeted by another open PR).
    head_owner = str((pr.get("headRepositoryOwner") or {}).get("login") or "")
    head_ref = str(pr.get("headRefName") or "")
    if head_owner.casefold() == repo_owner.casefold() and head_ref in open_non_main_bases:
        reasons.append(f"stacked child PR targets branch `{head_ref}`")
        return decide(eligible=False, high_impact=high_impact, action="HOLD_STACKED", converged_by=all_positive)

    # Gate 3: Zero unresolved review threads.
    threads_conn = pr.get("reviewThreads") or {}
    if (threads_conn.get("pageInfo") or {}).get("hasNextPage") is not False:
        reasons.append("truncated reviewThreads list")
        return decide(eligible=False, high_impact=high_impact, action="SKIP", converged_by=all_positive)
    unresolved_count = sum(1 for t in threads_conn.get("nodes") or [] if not t.get("isResolved"))
    if unresolved_count > 0:
        reasons.append(f"{unresolved_count} unresolved review thread(s)")
        return decide(eligible=False, high_impact=high_impact, action="SKIP", converged_by=all_positive)

    # Gate 5: Required CI checks green on exact HEAD.
    checks, checks_complete = _extract_checks(pr, head_sha)
    missing_or_unready: list[str] = []
    for req in required_checks:
        st_concl = checks.get(req)
        if st_concl != ("COMPLETED", "SUCCESS"):
            missing_or_unready.append(f"{req}={st_concl}")
    if missing_or_unready or (not checks_complete and any(req not in checks for req in required_checks)):
        reasons.append("required checks not all SUCCESS: " + ", ".join(missing_or_unready or ["incomplete"]))
        return decide(eligible=False, high_impact=high_impact, action="HOLD_CI", converged_by=all_positive)

    # Gate 4: Mergeability.
    mergeable = str(pr.get("mergeable") or "UNKNOWN")
    merge_state = str(pr.get("mergeStateStatus") or "UNKNOWN")
    if mergeable == "CONFLICTING" or merge_state == "DIRTY":
        reasons.append(f"merge conflict ({mergeable}/{merge_state})")
        return decide(eligible=False, high_impact=high_impact, action="SKIP", converged_by=all_positive)
    if mergeable == "UNKNOWN" or merge_state == "UNKNOWN":
        reasons.append(f"mergeability pending recalculation ({mergeable}/{merge_state})")
        return decide(
            eligible=True,
            high_impact=high_impact,
            action="MERGE",
            converged_by=all_positive,
            needs_refresh=True,
        )
    if mergeable != "MERGEABLE" or merge_state not in MERGEABLE_STATES:
        reasons.append(f"not cleanly mergeable ({mergeable}/{merge_state})")
        return decide(eligible=False, high_impact=high_impact, action="SKIP", converged_by=all_positive)

    return decide(eligible=True, high_impact=high_impact, action="MERGE", converged_by=all_positive)


def rank_candidates(decisions: Sequence[MergeDecision]) -> list[MergeDecision]:
    """Fast-track High-Impact converged PRs first, then oldest-updated FIFO."""
    eligible = [d for d in decisions if d.eligible]
    return sorted(eligible, key=lambda d: (0 if d.high_impact else 1, d.updated_at, d.number))


def _is_pre_screen_candidate(pr: dict[str, Any]) -> bool:
    """Fast Stage-1 pre-filter before fetching full files/threads/checks for a PR."""
    if pr.get("state") != "OPEN" or pr.get("isDraft") or pr.get("baseRefName") != "main":
        return False
    author = str((pr.get("author") or {}).get("login") or "")
    head_sha = str(pr.get("headRefOid") or "")
    if not author or not rsi._AUDIT_HEAD_SHA.fullmatch(head_sha):
        return False
    labels_conn = pr.get("labels") or {}
    if (labels_conn.get("pageInfo") or {}).get("hasNextPage") is not False:
        return False
    labels = {str(item.get("name") or "") for item in labels_conn.get("nodes") or []}
    if labels & BLOCKING_LABELS:
        return False
    reviews_conn = pr.get("reviews") or {}
    trusted = _filter_trusted_reviews(reviews_conn.get("nodes") or [], author)
    if (reviews_conn.get("pageInfo") or {}).get("hasPreviousPage") is True:
        # Needs full 100-review deep fetch to be sure; keep as candidate if any trusted review exists.
        return bool(trusted)
    for rev in trusted:
        if (rev.get("commit") or {}).get("oid") != head_sha:
            continue
        st = str(rev.get("state") or "")
        if st == "APPROVED":
            return True
        if st == "COMMENTED":
            verdict, _, _ = rsi._audit_details(str(rev.get("body") or ""), head_sha)
            if verdict == "CONVERGED":
                return True
    return False


def _gh_graphql(query: str, variables: dict[str, Any], *, retries: int = 3) -> dict[str, Any]:
    cmd = ["gh", "api", "graphql", "-f", f"query={query}"]
    for k, v in variables.items():
        if v is None:
            continue
        if isinstance(v, int):
            cmd += ["-F", f"{k}={v}"]
        else:
            cmd += ["-f", f"{k}={v}"]
    last_exc: Exception | None = None
    for attempt in range(retries):
        try:
            raw = subprocess.check_output(cmd, text=True, encoding="utf-8", stderr=subprocess.PIPE)
            payload = json.loads(raw)
            if payload.get("errors"):
                raise RuntimeError(f"GraphQL error: {payload['errors']}")
            return payload
        except (subprocess.CalledProcessError, json.JSONDecodeError, RuntimeError) as exc:
            last_exc = exc
            if attempt + 1 < retries:
                time.sleep(1.5 * (attempt + 1))
    assert last_exc is not None
    raise last_exc


def fetch_open_prs(repo: str, max_pages: int = 20) -> list[dict[str, Any]]:
    owner, name = repo.split("/", 1)
    prs: list[dict[str, Any]] = []
    cursor: str | None = None
    for _ in range(max_pages):
        data = _gh_graphql(LIST_OPEN_PRS_QUERY, {"owner": owner, "name": name, "cursor": cursor})
        conn = data["data"]["repository"]["pullRequests"]
        prs.extend(conn["nodes"])
        if not conn["pageInfo"]["hasNextPage"]:
            break
        cursor = conn["pageInfo"]["endCursor"]
    return prs


def fetch_single_pr(repo: str, number: int) -> dict[str, Any]:
    owner, name = repo.split("/", 1)
    data = _gh_graphql(SINGLE_PR_QUERY, {"owner": owner, "name": name, "number": number})
    pr = data["data"]["repository"]["pullRequest"]
    if not pr:
        raise ValueError(f"PR #{number} not found in {repo}")
    return pr


def fetch_all_pr_file_paths(repo: str, number: int) -> list[str]:
    raw = subprocess.check_output(
        ["gh", "api", "--paginate", f"repos/{repo}/pulls/{number}/files", "--jq", ".[].filename"],
        text=True,
        encoding="utf-8",
    )
    return [line.strip() for line in raw.splitlines() if line.strip()]


TRANSIENT_MERGE_ERRORS: tuple[str, ...] = (
    "base branch was modified",
    "mergeability is still being calculated",
    "try again",
)


def _refresh_fresh_decision(
    repo: str,
    number: int,
    *,
    open_non_main_bases: set[str] | frozenset[str],
    repo_owner: str,
    allow_high_impact: bool,
    attempts: int = 4,
    sleep_fn: Any = None,
) -> MergeDecision:
    """Re-fetch a single PR live, waiting briefly if GitHub is recomputing mergeability."""
    decision: MergeDecision | None = None
    sleeper = sleep_fn or time.sleep
    for attempt in range(attempts):
        fresh_pr = fetch_single_pr(repo, number)
        fresh_files = fresh_pr.get("files") or {}
        fresh_paths = (
            fetch_all_pr_file_paths(repo, number)
            if (fresh_files.get("pageInfo") or {}).get("hasNextPage")
            else None
        )
        decision = evaluate_pr(
            fresh_pr,
            open_non_main_bases=open_non_main_bases,
            repo_owner=repo_owner,
            allow_high_impact=allow_high_impact,
            all_file_paths=fresh_paths,
        )
        if not (decision.eligible and decision.needs_mergeability_refresh):
            return decision
        if attempt + 1 < attempts:
            sleeper(1.5 + attempt)
    assert decision is not None
    return decision


def _is_transient_merge_error(msg: str) -> bool:
    low = msg.casefold()
    return any(tok in low for tok in TRANSIENT_MERGE_ERRORS)


def execute_squash_merge(repo: str, number: int, head_sha: str) -> tuple[bool, str]:
    proc = subprocess.run(
        [
            "gh",
            "pr",
            "merge",
            str(number),
            "-R",
            repo,
            "--squash",
            "--match-head-commit",
            head_sha,
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    msg = (proc.stdout + "\n" + proc.stderr).strip()
    return proc.returncode == 0, msg


def render_markdown_summary(
    *,
    repo: str,
    dry_run: bool,
    scanned: int,
    decisions: Sequence[MergeDecision],
    merged: Sequence[tuple[int, str]],
    failed: Sequence[tuple[int, str]],
) -> str:
    ranked = rank_candidates(decisions)
    held_cross = [d for d in decisions if d.action == "HOLD_STALE_CROSS_CR"]
    held_ci = [d for d in decisions if d.action == "HOLD_CI"]
    held_hi = [d for d in decisions if d.action == "HOLD_HIGH_IMPACT"]
    held_stack = [d for d in decisions if d.action == "HOLD_STACKED"]

    lines = [
        f"## Converged PR Auto-Merge Summary ({repo})",
        "",
        f"- Mode: **{'DRY-RUN' if dry_run else 'APPLY'}**",
        f"- Open PRs scanned: **{scanned}**",
        f"- Eligible converged PRs (fast-track first): **{len(ranked)}**",
        f"- Merged this run: **{len(merged)}** (failed: {len(failed)})",
        f"- Held — CI pending: {len(held_ci)} | cross-reviewer stale CR: {len(held_cross)} | high-impact audit missing: {len(held_hi)} | stacked child PR: {len(held_stack)}",
        "",
    ]
    if merged:
        lines.append("### Merged PRs")
        for num, sha in merged:
            lines.append(f"- #{num} (`{sha[:10]}`)")
        lines.append("")
    if failed:
        lines.append("### Merge Failures / Re-check Needed")
        for num, err in failed:
            lines.append(f"- #{num}: {err[:200]}")
        lines.append("")
    if ranked and dry_run:
        lines.append("### Eligible Queue (Top 25)")
        for d in ranked[:25]:
            tag = "[FAST-TRACK HIGH-IMPACT]" if d.high_impact else "[STANDARD]"
            lines.append(
                f"- {tag} #{d.number} (`{d.head_sha[:8]}`) by `@{d.author}`, converged by {', '.join(d.converged_by)} — {d.title}"
            )
        lines.append("")
    if held_cross:
        lines.append("### Held for Cross-Reviewer Stale CR Verification")
        for d in held_cross[:20]:
            lines.append(
                f"- #{d.number} (`{d.head_sha[:8]}`): approved by {', '.join(d.converged_by)}; stale CR by {', '.join(d.stale_cross_reviewers)}"
            )
        lines.append("")
    return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", default=DEFAULT_REPO, help=f"Target owner/repo (default: {DEFAULT_REPO})")
    parser.add_argument("--pr", type=int, default=None, help="Inspect or merge one specific PR number")
    parser.add_argument("--apply", action="store_true", help="Actually execute squash merges (default is read-only dry-run)")
    parser.add_argument("--max-merges", type=int, default=10, help="Maximum PRs to merge per run (default: 10)")
    parser.add_argument("--no-high-impact", action="store_true", help="Hold High-Impact PRs instead of auto-merging them")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON report path")
    parser.add_argument("--summary-md", type=Path, default=None, help="Optional Markdown summary path")
    args = parser.parse_args(argv)

    repo_owner = args.repo.split("/", 1)[0]
    all_open = fetch_open_prs(args.repo)
    open_non_main_bases = _collect_open_same_repo_bases(all_open, repo_owner)

    if args.pr is not None:
        candidate_nums = [args.pr]
        scanned_count = 1
    else:
        candidate_nums = [int(pr["number"]) for pr in all_open if _is_pre_screen_candidate(pr)]
        scanned_count = len(all_open)

    decisions: list[MergeDecision] = []
    for num in candidate_nums:
        pr = fetch_single_pr(args.repo, num)
        files_conn = pr.get("files") or {}
        extra_paths: list[str] | None = None
        if (files_conn.get("pageInfo") or {}).get("hasNextPage"):
            extra_paths = fetch_all_pr_file_paths(args.repo, num)
        decisions.append(
            evaluate_pr(
                pr,
                open_non_main_bases=open_non_main_bases,
                repo_owner=repo_owner,
                allow_high_impact=not args.no_high_impact,
                all_file_paths=extra_paths,
            )
        )

    ranked = rank_candidates(decisions)
    merged: list[tuple[int, str]] = []
    failed: list[tuple[int, str]] = []

    if args.apply:
        for cand in ranked:
            if len(merged) >= args.max_merges:
                break
            # Re-fetch fresh single-PR snapshot right before merging (retrying briefly if GitHub
            # is still recomputing mergeability after an earlier merge in the same batch).
            fresh_dec = _refresh_fresh_decision(
                args.repo,
                cand.number,
                open_non_main_bases=open_non_main_bases,
                repo_owner=repo_owner,
                allow_high_impact=not args.no_high_impact,
            )
            if not fresh_dec.eligible or fresh_dec.needs_mergeability_refresh:
                failed.append((cand.number, f"skipped on live re-check: {', '.join(fresh_dec.reasons)}"))
                continue
            ok, msg = execute_squash_merge(args.repo, fresh_dec.number, fresh_dec.head_sha)
            if not ok and _is_transient_merge_error(msg):
                time.sleep(2.0)
                fresh_dec = _refresh_fresh_decision(
                    args.repo,
                    cand.number,
                    open_non_main_bases=open_non_main_bases,
                    repo_owner=repo_owner,
                    allow_high_impact=not args.no_high_impact,
                )
                if fresh_dec.eligible and not fresh_dec.needs_mergeability_refresh:
                    ok, msg = execute_squash_merge(args.repo, fresh_dec.number, fresh_dec.head_sha)
            if ok:
                merged.append((fresh_dec.number, fresh_dec.head_sha))
            else:
                failed.append((fresh_dec.number, msg))

    md = render_markdown_summary(
        repo=args.repo,
        dry_run=not args.apply,
        scanned=scanned_count,
        decisions=decisions,
        merged=merged,
        failed=failed,
    )
    print(md)
    if args.summary_md:
        args.summary_md.parent.mkdir(parents=True, exist_ok=True)
        args.summary_md.write_text(md + "\n", encoding="utf-8", newline="\n")
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "repo": args.repo,
            "dry_run": not args.apply,
            "scanned": scanned_count,
            "prescreened": len(candidate_nums),
            "merged": [{"number": n, "head_sha": s} for n, s in merged],
            "failed": [{"number": n, "error": e} for n, e in failed],
            "eligible": [dataclasses.asdict(d) for d in ranked],
            "held": [dataclasses.asdict(d) for d in decisions if d.action.startswith("HOLD_")],
        }
        args.json_out.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
