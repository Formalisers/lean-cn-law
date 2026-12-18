"""Read a compact, revision-pinned term-to-module lookup without loading explanations."""

from __future__ import annotations

import argparse
from contextlib import closing, contextmanager
import json
from pathlib import Path
import re
import sqlite3
import sys
import tempfile

from lean_module_path import valid_module_name

_SHA = re.compile(r"[0-9a-f]{40}")
_SCHEMA_VERSION = "1"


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


class BindingReader:
    def __init__(self, connection: sqlite3.Connection, revision: str):
        self.connection = connection
        metadata = dict(connection.execute("SELECT key, value FROM metadata"))
        if (not _SHA.fullmatch(revision) or metadata != {
                "schema": _SCHEMA_VERSION, "commit": revision, "scope": "clean-full-CnLaw"}):
            raise ValueError("Use a clean full term-binding index locked to the expected SHA.")

    def resolve(self, key: str) -> str:
        exact = self.connection.execute(
            "SELECT owner FROM binding WHERE name = ?", (key,)).fetchmany(2)
        if len(exact) > 1:
            raise ValueError(f"Duplicate exact term binding for {key}")
        if exact:
            owner = exact[0][0]
        else:
            candidates = self.connection.execute(
                """SELECT binding.name, binding.owner FROM suffix JOIN binding USING (name)
                   WHERE suffix.key = ? ORDER BY binding.name LIMIT 6""", (key,),
            ).fetchall()
            if len(candidates) != 1:
                listed = ", ".join(name for name, _ in candidates[:5])
                if len(candidates) > 5:
                    listed += ", …"
                raise ValueError(f"use_term {key}: {listed or 'no reusable indexed declaration'}; "
                                 "qualify the reference or refresh the index")
            owner = candidates[0][1]
        if not valid_module_name(owner):
            raise ValueError(f"Invalid indexed owner for {key}")
        return owner


@contextmanager
def binding_reader(path: Path, revision: str):
    if path.suffix != ".sqlite":
        yield pinned_owners(json.loads(path.read_text(encoding="utf-8")), revision)
        return
    with path.open("rb") as f:
        if f.read(16) != b"SQLite format 3\x00":
            raise ValueError("Invalid term-binding SQLite header")
    try:
        connection = sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True)
    except sqlite3.Error as exc:
        raise ValueError(f"Cannot open the locked term-binding index: {exc}") from exc
    try:
        connection.execute("PRAGMA query_only = ON")
        connection.execute("PRAGMA trusted_schema = OFF")
        yield BindingReader(connection, revision)
    except sqlite3.Error as exc:
        raise ValueError(f"Cannot read the locked term-binding index: {exc}") from exc
    finally:
        connection.close()


def build(index: Path, output: Path, revision: str) -> None:
    if output.resolve() == index.resolve() or output.suffix != ".sqlite":
        raise ValueError("Choose a separate .sqlite output for term bindings")
    owners = pinned_owners(json.loads(index.read_text(encoding="utf-8")), revision)
    with tempfile.TemporaryDirectory(prefix=".term-binding-", dir=output.parent) as scratch:
        candidate = Path(scratch) / "bindings.sqlite"
        with closing(sqlite3.connect(candidate)) as db, db:
            db.executescript("""
                CREATE TABLE metadata (key TEXT PRIMARY KEY, value TEXT NOT NULL) WITHOUT ROWID;
                CREATE TABLE binding (name TEXT PRIMARY KEY, owner TEXT NOT NULL) WITHOUT ROWID;
                CREATE TABLE suffix (
                    key TEXT NOT NULL, name TEXT NOT NULL,
                    PRIMARY KEY (key, name)
                ) WITHOUT ROWID;
            """)
            db.executemany("INSERT INTO metadata VALUES (?, ?)", (
                ("schema", _SCHEMA_VERSION), ("commit", revision), ("scope", "clean-full-CnLaw"),
            ))
            db.executemany("INSERT INTO binding VALUES (?, ?)", owners.items())
            db.executemany("INSERT INTO suffix VALUES (?, ?)", (
                (".".join(parts[i:]), name) for name in owners
                for parts in (name.split("."),) for i in range(1, len(parts))
            ))
        candidate.replace(output)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--commit", required=True)
    args = parser.parse_args()
    try:
        build(args.index, args.output, args.commit)
    except (ValueError, OSError, sqlite3.Error) as exc:
        print(f"Term binding index: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
