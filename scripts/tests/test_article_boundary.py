"""Author and CI boundary for production article commands."""
import sys
import json
import subprocess
import tempfile
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verification.article_boundary import ROOT, fingerprint, violations, outside_commands, CHAPTERS


class ArticleBoundary(unittest.TestCase):
    def test_legacy_is_exact_and_single_use(self):
        row = dict(path="A.lean", line=12, command="def old := 1")
        legacy = {row["path"]: [fingerprint(row)]}
        self.assertEqual(list(violations([row], legacy)), [])
        for extra in [row, dict(row, path="B.lean"), dict(row, command="def old := 2"),
                      dict(row, command="attribute [legal_model] a")]:
            with self.subTest(extra=extra):
                self.assertEqual(len(list(violations([row, extra], legacy))), 1)

    def test_real_commands_and_embedded_comments(self):
        subprocess.run(["lake", "build", "CnLawNormVerify.ArticleBoundary"], cwd=ROOT, check=True)
        driver = r'''import CnLawNormVerify.ArticleBoundary
#eval show Lean.CoreM Unit from do
  let source ← IO.FS.readFile "CnLaw/Semantics/Constitution/1-GeneralPrinciples/001-StateNature.lean"
  for (name, preText, postText) in [("valid", "", "\n/- def fake := 1 -/"),
      ("model", "private def stray := 1\n", ""),
      ("annotation", "", "\nattribute [legal_model] stateNature"),
      ("wrapper", "", "\nopen Lean in\ndef stray := 1")] do
    CnLawNormVerify.ArticleBoundary.inspect name (source.replace "formalized_article article1" (preText ++ "formalized_article article1") ++ postText)
'''
        result = subprocess.run(["lake", "env", "lean", "--stdin"], input=driver, cwd=ROOT,
                                stdout=subprocess.PIPE, encoding="utf-8", check=True)
        self.assertEqual([json.loads(line)["path"] for line in result.stdout.splitlines()],
                         ["model", "annotation", "wrapper"])

    def test_adjacent_query_cannot_hide_in_an_unmarked_file(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            paths = []
            for directory in (*CHAPTERS, "CnLaw/Semantics/Shared/"):
                for name, body in [("002-Query", "def querySocial := publicManagement.managementInputsFor"),
                                   ("Imports", "-- no commands")]:
                    path = directory + name + ".lean"
                    paths.append(path)
                    (root / path).parent.mkdir(exist_ok=True, parents=True)
                    (root / path).write_text("import Init\nnamespace Fixture\n" + body + "\nend Fixture\n")
            rows = outside_commands(paths, root)
            self.assertEqual([(r["path"], r["line"]) for r in rows],
                             [(directory + "002-Query.lean", 3) for directory in CHAPTERS])
