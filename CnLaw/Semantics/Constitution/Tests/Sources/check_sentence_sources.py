"""Check formal Constitution sentence addresses against the pinned archive."""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

LAW_ROOT = Path(__file__).resolve().parents[2]
ROOT = LAW_ROOT.parents[2]
HISTORY = ROOT / "corpus/constitution-history"
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(HISTORY))

from lean_module_path import module_name_for_path
from archive_addresses import addressable_editions, plain_sentences
from verification.embedded_article_inventory import ARTICLE_TESTS
from verification.verify import lean_cmd


SEMANTICS = LAW_ROOT.relative_to(ROOT)
FORMALIZED = re.compile(r"(?m)^formalized_article\s+([^\s]+)")
NAMESPACE = re.compile(r"(?m)^namespace\s+(CnLaw[^\s]+)")


def registered_sources() -> dict[int, tuple[str, str]]:
    result = {}
    for relative in ARTICLE_TESTS:
        path = SEMANTICS / relative
        source = (ROOT / path).read_text(encoding="utf-8")
        declarations = list(FORMALIZED.finditer(source))
        if len(declarations) != 1:
            raise ValueError(f"{path}: expected one registered formalized article")
        declaration = declarations[0]
        namespaces = NAMESPACE.findall(source[: declaration.start()])
        if not namespaces:
            raise ValueError(f"{path}: formalized article must be in its legal namespace")
        number = int(path.name.split("-", 1)[0])
        if number in result:
            raise ValueError(f"More than one file registers Constitution Article {number}")
        projection = f"{namespaces[-1]}.{declaration[1]}.reviewProjection"
        result[number] = module_name_for_path(path), projection
    return result


def formal_rows(projects: dict[int, tuple[str, str]]) -> list[dict]:
    imports = "\n".join(f"import {module}" for module, _ in projects.values())
    entries = ",\n    ".join(f"({number}, {projection})"
                             for number, (_, projection) in projects.items())
    driver = f"""import CnLaw.Syntax.SentenceSource
{imports}
open CnLaw CnLaw.Syntax Lean
set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
#eval show IO Unit from do
  let articles : List (Nat × ArticleProjection) := [
    {entries}]
  let mut rows : Array Json := #[]
  for (number, article) in articles do
    let some sources := article.sentenceSources?
      | throw (IO.userError s!"Article {{number}} has invalid or duplicate sentence sources")
    if sources.isEmpty then
      throw (IO.userError s!"Article {{number}} has no formal sentence source")
    let some located := article.locatedSources?
      | throw (IO.userError s!"Article {{number}} has a missing, foreign or repeated node address")
    for (sentence, projected) in sources.zip article.sentences do
      let provision := sentence.source.provision
      let position := sentence.address
      unless provision.law == .registered "cn_01_001" &&
          provision.article == .ordinary number do
        throw (IO.userError s!"Article {{number}} has a foreign sentence source at {{position}}")
      let printedGroups := projected.tree.subtrees.map fun node =>
        node.children.map (String.join ∘ Tree.tokens)
      let items := located.filterMap fun row => do
        let .sentence paragraph ordinal [number] := row.position | none
        guard (row.source.provision.edition == provision.edition &&
          paragraph == provision.paragraph && ordinal == sentence.ordinal)
        return (number, row.source.quotation)
      rows := rows.push (Json.mkObj [
        ("article", toJson number), ("edition", toJson provision.edition),
        ("paragraph", toJson provision.paragraph), ("ordinal", toJson sentence.ordinal),
        ("quotation", toJson sentence.source.quotation), ("item_groups", toJson printedGroups),
        ("item_sources", toJson items)])
  IO.println (toJson rows).compress
"""
    command = ["lake", "env", "lean", "--stdin"]
    if not shutil.which("lake"):
        command = lean_cmd("lake env lean --stdin")
    completed = subprocess.run(
        command, cwd=ROOT, input=driver, stdout=subprocess.PIPE,
        text=True, encoding="utf-8", check=False,
    )
    if completed.returncode:
        raise ValueError(f"Cannot export declared sources ({completed.returncode}): {completed.stdout.strip()}")
    return json.loads(completed.stdout)


def verify_positions(rows, projects) -> tuple[int, int]:
    formal = defaultdict(dict)
    formal_items = {}
    formal_item_sources = {}
    for row in rows:
        key = row["article"], row["edition"], row["paragraph"]
        ordinal = row["ordinal"]
        if ordinal in formal[key]:
            raise ValueError(f"Duplicate declared sentence address {key}[{ordinal}]")
        formal[key][ordinal] = row["quotation"]
        if "item_groups" in row:
            formal_items[key, ordinal] = row["item_groups"]
        if row.get("item_sources"):
            formal_item_sources[key, ordinal] = row["item_sources"]

    expected = set()
    for article in projects:
        for edition in addressable_editions(article):
            for paragraph, text in enumerate(edition["paragraphs"], 1):
                key = article, edition["edition"], str(paragraph)
                expected.add(key)
                sentences = plain_sentences(text)
                if not sentences:
                    raise ValueError(f"No independent sentence boundaries registered for {key}")
                wanted = dict(enumerate(sentences, start=1))
                actual = formal.get(key, {})
                if actual != wanted:
                    positions = sorted(set(actual) | set(wanted))
                    mismatches = [number for number in positions if actual.get(number) != wanted.get(number)]
                    raise ValueError(f"Source mismatch at {key}, sentence positions {mismatches}")
            if items := edition.get("printed_items"):
                key = (article, edition["edition"], "1")
                groups = formal_items.get((key, 1), [])
                if groups.count(items) != 1:
                    raise ValueError(f"Numbered items at {key}[1] do not match a unique formal child group")
                actual_items = formal_item_sources.pop((key, 1), [])
                expected_items = [[number, text] for number, text in enumerate(items, 1)]
                if actual_items != expected_items:
                    raise ValueError(f"Declared item addresses at {key}[1] do not match the archive")
    if formal_item_sources:
        raise ValueError(f"Unexpected declared items at {sorted(formal_item_sources)}")
    if extra := set(formal) - expected:
        raise ValueError(f"Unexpected formal sentence parents: {sorted(extra)}")
    return len(formal), len(rows)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--article", type=int, action="append",
                        help="check a registered article individually; repeat to check several")
    args = parser.parse_args(argv)
    projects = registered_sources()
    if args.article:
        selected = set(args.article)
        if missing := selected - projects.keys():
            parser.error(f"unregistered article: {', '.join(map(str, sorted(missing)))}")
        projects = {number: project for number, project in projects.items() if number in selected}
    paragraphs, sentences = verify_positions(formal_rows(projects), projects)
    print(f"Constitution sentence sources: {len(projects)} articles, {paragraphs} edition-local "
          f"paragraphs, {sentences} sentences; exact archive concordance and unique addresses.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
