"""Regression for numbered chapter/article modules in generators and audits."""
from pathlib import Path, PurePosixPath
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))

from author_preflight import check_scope
from lean_module_path import module_name_for_path, source_path_for_module, valid_module_name
from sync_registry import render_cnlaw_root
from verification import verify
from verification.norm_verify_scope import LeanObject


class NumberedModuleTests(unittest.TestCase):
    def test_numbered_modules_round_trip_in_a_synthetic_law(self):
        chapter = Path("CnLaw/Semantics/ExampleLaw/1-Intro")
        names = ["001-Identity", "002-Authority", "003-Scope"]
        files = [chapter / (name + ".lean") for name in names]
        wanted = [f"CnLaw.Semantics.ExampleLaw.«1-Intro».«{name}»" for name in names]
        self.assertEqual(check_scope({f.as_posix() for f in files}), (wanted, []))
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / chapter).mkdir(parents=True)
            for path in files:
                (root / path).write_text("import Init\n", encoding="utf8")
            registry = render_cnlaw_root(root)
            (root / "CnLaw.lean").write_text(registry, encoding="utf8")
            (root / "Main.lean").write_text("import CnLaw\n", encoding="utf8")
            imports = registry.splitlines()
            with patch.object(verify, "ROOT", root):
                modules = verify.project_lean_modules()
        for path, module in zip(files, wanted):
            self.assertEqual(module_name_for_path(PurePosixPath(path.as_posix())), module)
            self.assertEqual(source_path_for_module(module), PurePosixPath(path.as_posix()))
            self.assertEqual(LeanObject(path.as_posix(), "cnlaw", False).module, module)
            self.assertIn(f"import {module}", imports)
            self.assertIn(module, modules)

    def test_noncanonical_and_instruction_like_paths_remain_rejected(self):
        for module in (
            "CnLaw.1-Intro.001-Identity",
            "CnLaw.«../Foo»",
            "CnLaw.«001-Test»\n#eval true",
            "CnLaw.«001.A»",
            "CnLaw.«Foo»",
        ):
            with self.subTest(module=module):
                self.assertFalse(valid_module_name(module))
                with self.assertRaises(ValueError):
                    source_path_for_module(module)
        with self.assertRaises(ValueError):
            module_name_for_path(PurePosixPath("CnLaw/bad-name.lean"))
        self.assertEqual(source_path_for_module("CnLaw.Plain"), PurePosixPath("CnLaw/Plain.lean"))


if __name__ == "__main__":
    unittest.main()
