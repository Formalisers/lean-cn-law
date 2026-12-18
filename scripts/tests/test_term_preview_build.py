"""Exercise read-only batch term checking with a genuine Lake package."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
from check_term_preview_build import ordered_modules


class PreviewBuildTests(unittest.TestCase):
    def test_build_order_and_cycle(self):
        self.assertEqual(ordered_modules({"Use": {"Provider", "AlreadyBuilt"}, "Provider": set()}),
                         ["Provider", "Use"])
        with self.assertRaisesRegex(ValueError, "Cyclic staged"):
            ordered_modules({"A": {"B"}, "B": {"A"}})

    @unittest.skipUnless(os.environ.get("CNLAW_TEST_REAL_LAKE"), "Requires native Lean 4.36")
    def test_builds_inferred_import_in_numbered_module_without_writing_source(self):
        with tempfile.TemporaryDirectory(prefix="cnlaw-term-build-fixture-") as temp:
            root = Path(temp)
            (root / "lean-toolchain").write_text(
                (SCRIPTS.parent / "lean-toolchain").read_text(encoding="utf-8"), encoding="utf-8")
            (root / "lakefile.toml").write_text(
                'name = "TermBatchFixture"\n[[lean_lib]]\nname = "CnLaw"\n', encoding="utf-8")
            article = root / "CnLaw" / "1-Chapter"
            article.mkdir(parents=True)
            provider = article / "001-Provider.lean"
            provider.write_text("namespace Fixture\ndef number : Nat := 42\nend Fixture\n",
                                encoding="utf-8")
            consumer = article / "002-Consumer.lean"
            plain = ('macro "use_term " n:ident " => " body:term : term => pure body\n'
                     'def result : Nat := use_term Fixture.number => Fixture.number\n'
                     '#guard result == 42\n')
            consumer.write_text(plain, encoding="utf-8")
            def run(*args, **kwargs):
                return subprocess.run(args, cwd=root, text=True, capture_output=True,
                                      check=True, **kwargs)
            run("git", "init", "-q")
            run("git", "add", "CnLaw", "lean-toolchain", "lakefile.toml")
            run("git", "-c", "user.name=Test", "-c", "user.email=preview@example.invalid",
                "-c", "commit.gpgsign=false", "commit", "-qm", "fixture")
            revision = run("git", "rev-parse", "HEAD").stdout.strip()
            index = root / "fixture-index.json"
            index.write_text(json.dumps({"commit": revision, "dirty": False, "modules": ["CnLaw"],
                "entries": [{"id": "Fixture.number", "reuse": {
                    "import": "import CnLaw.«1-Chapter».«001-Provider»",
                }}]}), encoding="utf-8")
            result = run(sys.executable, str(SCRIPTS / "check_term_preview_build.py"),
                         "--index", str(index), "--revision", revision,
                         str(consumer.relative_to(root)), str(provider.relative_to(root)))
            self.assertIn("001-Provider.lean: 0 generated", result.stdout)
            self.assertIn("002-Consumer.lean: 1 generated", result.stdout)
            self.assertEqual(consumer.read_text(encoding="utf-8"), plain)
            self.assertEqual(list(root.rglob("*.olean")), [])
