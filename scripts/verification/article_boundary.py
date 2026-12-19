"""Check original formalized_article commands, independently of generated declarations."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
FROZEN = Path(__file__).with_name("article_boundary_legacy.json")


def outside_commands(paths, root=ROOT):
    candidates = sorted({Path(p).as_posix() for p in paths
                         if Path(p).as_posix().startswith("CnLaw/Semantics/")
                         and Path(p).suffix == ".lean"
                         and "formalized_article" in (root / p).read_text(encoding="utf-8")})
    if not candidates:
        return []
    subprocess.run(["lake", "build", "CnLawNormVerify.ArticleBoundary"], cwd=root, check=True)
    driver = f"""import CnLawNormVerify.ArticleBoundary
#eval show Lean.CoreM Unit from do
  for path in {json.dumps(candidates, ensure_ascii=False)} do
    CnLawNormVerify.ArticleBoundary.inspect path (← IO.FS.readFile path)
"""
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, check=True,
                            input=driver, stdout=subprocess.PIPE, encoding="utf-8")
    return [json.loads(line) for line in result.stdout.splitlines()]


def fingerprint(row):
    return sha256(row["command"].replace("\r\n", "\n").encode()).hexdigest()


def violations(rows, legacy):
    # A frozen command is usable once, only in its original module. Moving,
    # editing or duplicating a legacy adapter cannot grant a new exemption.
    allowed = Counter((path, digest) for path, entries in legacy.items() for digest in entries)
    for row in rows:
        key = row["path"], fingerprint(row)
        if allowed[key]:
            allowed[key] -= 1
            continue
        yield f'{row["path"]}:{row["line"]}: command outside formalized_article: {row["command"][:90]}'


def check_article_boundary(paths, root=ROOT):
    rows = outside_commands(paths, root)
    errors = list(violations(rows, json.loads(FROZEN.read_text(encoding="utf-8"))))
    if errors:
        raise ValueError("Put legal relationships inside formalized_article and tests in the "
                         "embedded test block. NormVerify discovers compiled mappings.\n" + "\n".join(errors))
