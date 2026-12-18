"""Check proposed use_term dependencies before Lean starts compiling modules."""
from __future__ import annotations

import argparse
from collections import deque
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile

from lean_module_path import module_name_for_path, source_path_for_module, valid_module_name
from semantic_mutation_check import mask_lean_source

_TERM_REF = re.compile(r"(?<![\w.])use_term[ \t\r\n]+([\w'.]+)")
_SHA = re.compile(r"[0-9a-f]{40}")


def pinned_owners(index: dict, revision: str) -> dict[str, str]:
    """A discovered owner is usable only from the exact clean, full index."""
    if (not _SHA.fullmatch(revision) or index.get("commit") != revision
            or index.get("dirty") is not False or index.get("modules") != ["CnLaw"]):
        raise ValueError("Use a clean full terminology index locked to the exact requested SHA.")
    out: dict[str, str] = {}
    for entry in index["entries"]:
        name = entry["id"]
        label = entry.get("reuse", {}).get("import")
        if label is None:
            continue  # Discoverable explanation does not imply a reusable declaration.
        owner = label.removeprefix("import ")
        if not label.startswith("import ") or not valid_module_name(owner) or name in out:
            raise ValueError(f"Invalid or duplicate indexed owner for {name}")
        out[name] = owner
    return out


def term_references(source: str) -> set[str]:
    return {m[1] for m in _TERM_REF.finditer(mask_lean_source(source))}


def proposed_imports(source: str, owners: dict[str, str]) -> set[str]:
    result = set()
    for key in sorted(term_references(source)):
        if key in owners:
            result.add(owners[key])
            continue
        candidates = sorted(name for name in owners if name.endswith("." + key))
        if len(candidates) != 1:
            listed = ", ".join(candidates) or "no reusable indexed declaration"
            raise ValueError(f"use_term {key}: {listed}; qualify the reference or refresh the index")
        result.add(owners[candidates[0]])
    return result


def path_between(graph: dict[str, set[str]], start: str, goal: str) -> list[str] | None:
    queue = deque([[start]])
    seen = {start}
    while queue:
        path = queue.popleft()
        if path[-1] == goal:
            return path
        for child in sorted(graph.get(path[-1], ())):
            if child not in seen:
                seen.add(child)
                queue.append(path + [child])
    return None


def check_edges(existing: dict[str, set[str]], proposed: dict[str, set[str]]) -> dict[str, list[str]]:
    """Check all requests together; checking each against the old graph misses mutual uses."""
    graph = {name: set(deps) for name, deps in existing.items()}
    added: dict[str, list[str]] = {}
    for consumer, owners in sorted(proposed.items()):
        if consumer not in graph:
            raise ValueError(f"Source module is missing: {consumer}")
        for owner in sorted(owners - {consumer}):
            if owner not in graph:
                raise ValueError(f"Indexed module no longer exists in checkout: {owner}")
            if not path_between(existing, consumer, owner):
                added.setdefault(consumer, []).append(owner)
            graph[consumer].add(owner)
    for consumer, owners in sorted(proposed.items()):
        for owner in sorted(owners - {consumer}):
            back = path_between(graph, owner, consumer)
            if back:
                raise ValueError("Term import cycle: " + " → ".join([consumer] + back))
    return added


def check_worktree(root: Path, files: set[str], index_path: Path, revision: str) -> dict[str, list[str]]:
    owners = pinned_owners(json.loads(index_path.read_text(encoding="utf-8")), revision)
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "-co", "--exclude-standard", "--", "CnLaw", "CnLaw.lean"],
        cwd=root, text=True, encoding="utf-8",
    )
    paths = sorted({p for p in tracked.split("\0") if p.endswith(".lean") and (root / p).is_file()})
    mods = {p: module_name_for_path(PurePosixPath(p)) for p in paths}
    source_paths = [p for p in sorted(files) if p in mods]
    proposed = {mods[p]: proposed_imports((root / p).read_text(encoding="utf-8"), owners)
                for p in source_paths}
    external = {owner for module, deps in proposed.items() for owner in deps if owner != module}
    if not external:
        return {}
    # The base may predate edited consumers but it cannot certify a changed or
    # moved owner. Refuse rather than importing something from a stale location.
    present = set(mods.values())
    for owner in sorted(external):
        if owner not in present:
            raise ValueError(f"Indexed module no longer exists in checkout: {owner}")
        rel = source_path_for_module(owner).as_posix()
        previous = subprocess.run(
            ["git", "show", f"{revision}:{rel}"], cwd=root, capture_output=True,
        )
        if previous.returncode or previous.stdout.replace(b"\r\n", b"\n") != (
                root / rel).read_bytes().replace(b"\r\n", b"\n"):
            raise ValueError(f"Indexed term source changed: {rel}; refresh the locked index")
    deps = header_imports(root, paths)
    graph = {mods[p]: imports for p, imports in zip(paths, deps, strict=True)}
    return check_edges(graph, proposed)


def header_imports(root: Path, paths: list[str]) -> list[set[str]]:
    """Read real Lean module headers without compiling a module."""
    data = json.loads(subprocess.check_output(
        ["lake", "env", "lean", "--deps-json", "--stdin"], cwd=root,
        input="\n".join(paths) + "\n", text=True, encoding="utf-8",
    ))["imports"]
    if len(paths) != len(data):
        raise ValueError("Incomplete Lean dependency scan")
    out = []
    for path, entry in zip(paths, data, strict=True):
        if entry["errors"]:
            raise ValueError(f"Cannot parse imports in {path}: {entry['errors']}")
        out.append({item["module"] for item in entry["result"]["imports"]})
    return out


def insert_imports(source: str, modules: list[str]) -> str:
    """Insert before imports or the first command after module/prelude."""
    if not modules:
        return source
    if not all(valid_module_name(module) for module in modules):
        raise ValueError("Invalid generated module name")
    masked = mask_lean_source(source)
    first = re.search(r"(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+", masked)
    newline = "\r\n" if "\r\n" in source else "\n"
    imports = "".join(f"import {module}{newline}" for module in sorted(set(modules)))
    if first is not None:
        at = first.start()
    else:
        at = 0
        for line in masked.splitlines(keepends=True):
            command = line.strip()
            if not command or command in {"module", "prelude"}:
                at += len(line)
            else:
                break
        if at and source[at - 1] not in "\r\n":
            imports = newline + imports
    return source[:at] + imports + source[at:]


def apply_term_imports(root: Path, missing: dict[str, list[str]]) -> None:
    """Validate every proposed header before touching any original file."""
    if not missing:
        return
    rows: list[tuple[Path, bytes, bytes, set[str]]] = []
    for module, owners in sorted(missing.items()):
        path = root / source_path_for_module(module)
        if path.resolve() != root.resolve() / source_path_for_module(module):
            raise ValueError(f"Refusing to edit a symlinked source path: {path}")
        old = path.read_bytes()
        updated = insert_imports(old.decode("utf-8"), owners).encode("utf-8")
        rows.append((path, old, updated, set(owners)))
    with tempfile.TemporaryDirectory(prefix="cnlaw-term-headers-") as temp:
        paths = [str(path) for path, _, _, _ in rows]
        candidates = []
        for i, (_, _, updated, _) in enumerate(rows):
            candidate = Path(temp) / f"Module{i}.lean"
            candidate.write_bytes(updated)
            candidates.append(str(candidate))
        before = header_imports(root, paths)
        after = header_imports(root, candidates)
        for (path, old, _, additions), previous, revised in zip(rows, before, after, strict=True):
            if revised != previous | additions or path.read_bytes() != old:
                raise ValueError(f"Header validation failed; no term imports were written: {path}")
    for path, _, updated, _ in rows:
        path.write_bytes(updated)



def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", required=True, type=Path)
    parser.add_argument("--commit", required=True)
    args = parser.parse_args(argv)
    root = Path(__file__).resolve().parents[1]
    try:
        paths = subprocess.check_output(
            ["git", "ls-files", "-z", "--", "CnLaw/Semantics"],
            cwd=root, text=True, encoding="utf-8",
        )
        sources = {p for p in paths.split("\0") if p.endswith(".lean") and (root / p).is_file()}
        if not sources:
            raise ValueError("No semantics modules were found for term dependency verification.")
        missing = check_worktree(root, sources, args.index, args.commit)
        if missing:
            details = "; ".join(f"{source}: {', '.join(owners)}"
                                for source, owners in sorted(missing.items()))
            raise ValueError("Missing term imports: " + details)
        print(f"Term references and import dependencies passed for {len(sources)} semantics modules.")
        return 0
    except (OSError, KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Term references and import dependencies failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
