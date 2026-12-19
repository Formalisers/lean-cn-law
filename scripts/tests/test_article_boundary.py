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

    def test_production_requires_indented_subtrees(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            path = CHAPTERS[0] + "Fixture.lean"
            (root / path).parent.mkdir(parents=True)
            lines = [
                "| ([node_version retained_from .amended2004 => hidden])",
                "| ((| NOUN\n        | ADJ \"平等\"))",
                "| (hidden)",
            ]
            (root / path).write_text(
                "import CnLaw.Syntax.Article\nformalized_article demo retained_from .amended2004 where\n"
                "  | S sample source archive\n    | NOUN .adjunction through .amended2004\n"
                '      | ADJ "平等"\n    | NOUN .adjunction retained_from .amended2018\n'
                '      | ADJ "平等"\n    ' + "\n    ".join(lines) + "\n"
                "/- CNLAW-EMBEDDED-TESTS\n    | (hidden)\nCNLAW-END-TESTS -/\n")
            rows = outside_commands([path], root)
            self.assertEqual([row["command"] for row in rows], lines)
            self.assertEqual(len(list(violations(rows, {}))), 3)

    def test_reject_manual_word_and_relation_anchors(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            path = CHAPTERS[0] + "ManualSlots.lean"
            (root / path).parent.mkdir(parents=True)
            (root / path).write_text(
                "import CnLaw.Syntax.Article\nformalized_article demo retained_from .amended2004 where\n"
                '  | S sample source archive\n    | NOUN\n'
                '      | ADP "以" [] at_slot intro\n'
                '      | VERB "为" [relation] at_slot link , { explanation := "test" }\n'
                '      | NOUN "基础" => model_word basis : Nat := 1 at_slot ⟨`basis, .nominal⟩ => exampleNode\n'
                '      | NOUN "at_slot" -- at_slot inside comments is inert\n')
            rows = outside_commands([path], root)
            self.assertEqual([row["line"] for row in rows], [5, 6, 7])
            errors = list(violations(rows, {}))
            self.assertEqual(len(errors), 3)
            self.assertTrue(all("owning phrase" in msg for msg in errors))
            self.assertTrue(all("[]" in msg for msg in errors[:2]))
            self.assertIn("inline source", errors[2])
            self.assertIn("extend kernel inference", errors[2])

    def test_phrase_windows_against_independent_printings(self):
        subprocess.run(["lake", "build", "CnLaw.Syntax.Article",
                        "CnLaw.Generated.Constitution.RetainedParagraphs",
                        "CnLaw.Semantics.Constitution.StateInstitutions.Organizations"], cwd=ROOT, check=True)
        src = (ROOT / "Tests/RetainedTree.lean").read_text()
        body = src.split("namespace ReorderedModifiers\n", 1)[1].split("end ReorderedModifiers", 1)[0]
        declaration = body.split("#guard", 1)[0]
        header = src.split("private def fixed", 1)[0]
        first = "retained_from .amended2004 through .amended2004"
        second = "retained_from .amended2018"
        cases = {
            "Correct": body,
            "ShortEnd": body.replace(first, "through .amended2004"),
            "Coexist": body.replace('      | NOUN "关系"', '      | NOUN through .amended2018\n        | NOUN "关系"'),
            "Overlap": declaration.replace(first, "retained_from .amended2004"),
            "Gap": declaration.replace("reordered retained_from .amended2004",
                                       "reordered retained_from .amended1993"),
            "WrongEdition": declaration.replace(first, "LATER").replace(second, first).replace("LATER", second),
            "BadAttachment": declaration.replace(".adjunction " + second, ".projection " + second),
        }
        # Compile each namespace in one Lean process. Every error must be the
        # coverage proof in that namespace, never a parsing or import error.
        driver, expected = header, []
        for name, text in cases.items():
            driver += f"\nnamespace {name}\n"
            if name not in ("Correct", "ShortEnd", "Coexist"):
                expected.append(driver.count("\n") + text.split("formalized_article", 1)[0].count("\n") + 1)
            driver += text + f"\nend {name}\n"
        result = subprocess.run(["lake", "env", "lean", "--stdin"], input=driver, cwd=ROOT,
                                text=True, capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        messages = [line for line in result.stdout.splitlines() if ": error" in line]
        self.assertEqual([int(line.split(":")[1]) for line in messages], expected, result.stdout)
        self.assertTrue(all("Tactic `decide` proved" in line for line in messages), result.stdout)
