"""Reject new paths from tree-authored models to pre-tree implementation modules."""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from check_term_import_cycles import header_imports
from lean_module_path import module_name_for_path
from semantic_mutation_check import mask_lean_source
from sync_registry import is_semantics_test

FROZEN = "scripts/verification/architecture_import_legacy.json"
GENERIC_LEAN_ROOTS = ("tests", "scripts/verification")
OTHER_LIBRARIES = ("CnLawNational", "CnLawNational.lean", "CnLawNorm", "CnLawNorm.lean",
                   "CnLawNormVerify", "CnLawNormVerify.lean")
ARTICLE = re.compile(r"(?m)^[ \t]*formalized_article(?=\s)")
LEGACY = re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)?"
                    r"(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
                    r"(?:def|abbrev|opaque|instance|axiom)\b|"
                    r"@\[[^\]]*\b(?:legal_model|legal_auxiliary|norm_projection)\b")
ARCHIVE = re.compile(r"(?m)^-- @legacy-architecture(?:\s|$)")


def module_roles(path: Path, contents: str) -> tuple[bool, bool]:
    source = mask_lean_source(contents)
    in_semantics = path.parts[:2] == ("CnLaw", "Semantics")
    if in_semantics and ARTICLE.search(source):
        return True, False
    return False, bool(ARCHIVE.search(contents) or (in_semantics and LEGACY.search(source)))


def paths_to_legacy(graph: dict[str, set[str]], modern: set[str], legacy: set[str]):
    """Return actual shortest paths and direct edges leading to legacy modules."""
    reachable, direct = {}, set()
    for author in sorted(modern):
        pending = deque([author])
        previous = {author: None}
        while pending:
            module = pending.popleft()
            if module in legacy:
                path = [module]
                while parent := previous[path[-1]]:
                    path.append(parent)
                reachable[author, module] = path[::-1]
            for dependency in sorted(graph.get(module, ())):
                if dependency in legacy:
                    direct.add((module, dependency))
                if (dependency in graph or dependency in legacy) and dependency not in previous:
                    previous[dependency] = module
                    pending.append(dependency)
    return reachable, direct


def edges(grouped):
    return {(source, target) for source, targets in grouped.items() for target in targets}


def check_imports(graph, modern, legacy, frozen) -> tuple[int, int]:
    reachable, direct = paths_to_legacy(graph, modern, legacy)
    old_reachable = edges(frozen["reachable"])
    old_direct = edges(frozen["direct"])
    errors = [
        "Legacy dependency: " + " → ".join(reachable[pair])
        for pair in sorted(reachable.keys() - old_reachable)
    ]
    errors.extend("New legacy import: " + " → ".join(pair) for pair in sorted(direct - old_direct))
    errors.extend(f"Formalized module has lost its authored tree: {name}"
                  for name in sorted(set(frozen["modern"]) & graph.keys() - modern))
    if errors:
        raise ValueError("\n".join(errors))
    return len(modern), len(reachable)


def read_graph(tree: Path, files: list[Path], registered_legacy: set[str]):
    paths = [path for path in sorted(files) if not is_semantics_test(tree / path, tree)]
    names = [module_name_for_path(path) for path in paths]
    resolved = [str((tree / path).resolve()) for path in paths]
    graph = dict(zip(names, header_imports(ROOT, resolved, native=True), strict=True))
    modern, legacy = set(), registered_legacy & set(names)
    for name, path in zip(names, paths, strict=True):
        is_modern, is_legacy = module_roles(path, (tree / path).read_text(encoding="utf-8"))
        if is_modern:
            modern.add(name)
        if is_legacy:
            legacy.add(name)
    return graph, modern, legacy


def revision_graph(ref: str, registered_legacy: set[str]):
    with tempfile.TemporaryDirectory(prefix="cnlaw-architecture-base-") as directory:
        tree = Path(directory)
        task = subprocess.Popen(
            ["git", "archive", "--format=tar", ref, "--", "CnLaw", "CnLaw.lean"],
            cwd=ROOT, stdout=subprocess.PIPE,
        )
        files = []
        with tarfile.open(fileobj=task.stdout, mode="r|") as archive:
            for member in archive:
                path = Path(member.name)
                if not member.isfile() or path.suffix != ".lean":
                    continue
                target = (tree / path).resolve()
                if not target.is_relative_to(tree.resolve()):
                    raise ValueError(f"Invalid architecture snapshot path: {path}")
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(archive.extractfile(member).read())
                files.append(path)
        task.stdout.close()
        if task.wait():
            raise ValueError(f"Cannot read architecture baseline at {ref}")
        return read_graph(tree, files, registered_legacy)


def require_production_test_boundary(graph: dict[str, set[str]], articles: set[str]) -> None:
    tests = {module for imports in graph.values() for module in imports
             if module.startswith(("test.", "Test.", "tests.", "Tests.")) or
             (module.startswith("CnLaw.Semantics.") and
              {"Test", "Tests"}.intersection(module.split(".")[2:-1]))}
    reachable, _ = paths_to_legacy(graph, articles, tests)
    if reachable:
        details = "\n".join(" → ".join(path) for _, path in sorted(reachable.items()))
        raise ValueError("Formalized articles may not import tests:\n" + details)


def require_generic_imports(graph: dict[str, set[str]], generic: set[str]) -> None:
    semantics = {dependency for imports in graph.values() for dependency in imports
                 if dependency == "CnLaw.Semantics" or dependency.startswith("CnLaw.Semantics.")}
    reachable, _ = paths_to_legacy(graph, generic, semantics)
    if reachable:
        details = "\n".join(" → ".join(path) for _, path in sorted(reachable.items()))
        raise ValueError("Shared test or tool imports legal semantics:\n" + details)


def require_repository_test_imports(graph: dict[str, set[str]], tests: set[str],
                                    test_modules: set[str], modern: set[str]) -> None:
    """Follow test-only chains. The dependencies of legacy production stay outside this gate."""
    test_graph = {module: graph.get(module, set()) for module in test_modules}
    reachable, _ = paths_to_legacy(test_graph, tests, modern)
    if reachable:
        details = "\n".join(" → ".join(path) for _, path in sorted(reachable.items()))
        raise ValueError("Repository tests import formalized Semantics modules:\n" + details)


def require_lean_semantics_sources(root: Path = ROOT) -> None:
    files = subprocess.check_output(
        ["git", "ls-files", "-z", "-co", "--exclude-standard", "--", "CnLaw/Semantics"],
        cwd=root, text=True, encoding="utf-8",
    )
    python_sources = sorted({path for path in files.split("\0")
                             if path.endswith(".py") and (root / path).is_file()})
    if python_sources:
        raise ValueError("Python verifiers belong outside CnLaw/Semantics:\n" + "\n".join(python_sources))


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--base", help="prevent adding exceptions to an existing baseline")
    cli.add_argument("--record", metavar="REVISION", help="print legacy edges from a Git revision")
    cli.add_argument("--legacy-artifact", action="append", default=[], help="record a pre-tree generated module")
    args = cli.parse_args()
    if args.record:
        graph, modern, legacy = revision_graph(args.record, set(args.legacy_artifact))
        reachable, direct = paths_to_legacy(graph, modern, legacy)
        groups = {}
        for label, pairs in (("reachable", reachable), ("direct", direct)):
            grouped = defaultdict(list)
            for source, target in sorted(pairs):
                grouped[source].append(target)
            groups[label] = grouped
        print(json.dumps({"artifacts": sorted(set(args.legacy_artifact)), "modern": sorted(modern),
                          **groups}, ensure_ascii=False))
        return

    require_lean_semantics_sources()
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "-co", "--exclude-standard", "--", "CnLaw", "CnLaw.lean",
         *GENERIC_LEAN_ROOTS, *OTHER_LIBRARIES],
        cwd=ROOT, text=True, encoding="utf-8",
    )
    files = [Path(path) for path in set(tracked.split("\0"))
             if path.endswith(".lean") and (ROOT / path).is_file()]
    frozen = json.loads((ROOT / FROZEN).read_text(encoding="utf-8"))
    if args.base:
        existing = subprocess.run(["git", "show", f"{args.base}:{FROZEN}"], cwd=ROOT,
                                  capture_output=True, text=True, encoding="utf-8")
        if existing.returncode == 0:
            old = json.loads(existing.stdout)
            for field in ("direct", "reachable"):
                if edges(frozen[field]) - edges(old[field]):
                    raise ValueError("Architecture migrations may remove legacy exceptions only")
            if any(set(old[field]) - set(frozen[field]) for field in ("artifacts", "modern")):
                raise ValueError("Keep the recorded classifications of legacy artifacts and formalized modules")
    production = [path for path in files if path.parts[0] in {"CnLaw", "CnLaw.lean"}]
    graph, modern, legacy = read_graph(ROOT, production, set(frozen["artifacts"]))
    law_test_paths = {path for path in production if is_semantics_test(ROOT / path, ROOT)}
    additional = sorted((set(files) - set(production)) | law_test_paths)
    names = {
        path: ".".join(part if part.isidentifier() else f"«{part}»"
                       for part in path.with_suffix("").parts)
        if path.parts[0] == "tests" else module_name_for_path(path)
        for path in additional
    }
    extra_imports = header_imports(ROOT, [str((ROOT / path).resolve()) for path in additional], native=True)
    generic = {name for path, name in names.items() if path.is_relative_to("scripts/verification")}
    repository_tests = {name for path, name in names.items() if path.is_relative_to("tests")}
    full_graph = graph | dict(zip(names.values(), extra_imports, strict=True))
    require_generic_imports(full_graph, generic)
    law_tests = {names[path] for path in law_test_paths}
    require_repository_test_imports(full_graph, repository_tests, repository_tests | law_tests, modern)
    require_production_test_boundary(full_graph, modern)
    count, remaining = check_imports(graph, modern, legacy, frozen)
    print(f"Checked architecture imports for {count} formalized modules; {remaining} frozen paths remain.")


if __name__ == "__main__":
    main()
