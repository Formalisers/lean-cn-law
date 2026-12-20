from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verification.check_architecture_imports import (
    check_imports, module_roles, require_frozen_semantics_test_paths, require_generic_imports,
    require_lean_semantics_sources, require_production_test_boundary,
)


class ArchitectureImports(unittest.TestCase):
    def test_model_comments_and_type_only_dependencies(self):
        law = Path("CnLaw/Semantics/Example/Article.lean")
        self.assertEqual(module_roles(law, "-- formalized_article example\n@[simp] def outside := 1"),
                         (False, True))
        self.assertEqual(module_roles(law, "formalized_article example where"), (True, False))
        self.assertEqual(module_roles(law, 'structure Evidence where\n  key : Nat'),
                         (False, False))

    def test_semantics_rejects_python_verifiers(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            moved = root / "CnLaw/Semantics/Example/Tests/Sources/check.py"
            moved.parent.mkdir(parents=True)
            moved.write_text("print('test')", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, r"Example/Tests/Sources/check\.py"):
                require_lean_semantics_sources(root)
            shared = root / "scripts/verification/check.py"
            shared.parent.mkdir(parents=True)
            moved.rename(shared)
            require_lean_semantics_sources(root)

    def test_semantics_test_directory_rejects_additions_and_renames_into_it(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=root, text=True, encoding="utf-8").strip()
            git("init", "-q")
            old = root / "tests/semantics/Existing.lean"
            old.parent.mkdir(parents=True)
            old.touch()
            (root / "Standalone.lean").touch()
            git("add", "Standalone.lean", "tests/semantics/Existing.lean")
            git("-c", "user.name=Test", "-c", "user.email=test@example.com", "commit", "-qm", "Fixture")
            base = git("rev-parse", "HEAD")
            require_frozen_semantics_test_paths(base, root)
            old.unlink()
            (root / "tests/semantics/New.lean").touch()
            with self.assertRaisesRegex(ValueError, "tests/semantics/New.lean"):
                require_frozen_semantics_test_paths(base, root)
            (root / "tests/semantics/New.lean").unlink()
            git("mv", "Standalone.lean", "tests/semantics/Moved.lean")
            with self.assertRaisesRegex(ValueError, "tests/semantics/Moved.lean"):
                require_frozen_semantics_test_paths(base, root)

    def test_generic_lean_tools_and_tests_cannot_import_any_law_module(self):
        fixtures = "tests.semantics.ExactText"
        syntax = "CnLaw.Syntax.Article"
        law = "CnLaw.Semantics.FutureLaw.Article"
        graph = {fixtures: {syntax}, syntax: set()}
        require_generic_imports(graph, {fixtures})
        graph[syntax].add(law)
        with self.assertRaisesRegex(ValueError, f"{fixtures}.*{syntax}.*{law}"):
            require_generic_imports(graph, {fixtures})

    def test_even_an_unregistered_formalized_article_cannot_reach_test_code(self):
        article = "CnLaw.Semantics.Example.Article"
        shared = "CnLaw.Kernel.Shared"
        law_test = "CnLaw.Semantics.Example.Tests.Syntax.Scope"
        generic_test = "tests.semantics.Example"
        graph = {"CnLaw": set(), article: {shared}, shared: set()}
        require_production_test_boundary(graph, {article})
        for imported in (law_test, law_test.replace(".Tests.", ".Test."), generic_test):
            with self.subTest(imported=imported):
                graph[shared] = {imported}
                with self.assertRaisesRegex(ValueError, f"{article}.*{shared}.*{imported}"):
                    require_production_test_boundary(graph, {article})

    def test_legacy_import_cannot_be_hidden_in_a_shared_module(self):
        graph = {"Article": {"Shared", "Types"}, "Shared": {"Older"}, "Types": set(), "Older": set()}
        fixture = {"modern": ["Article"], "reachable": {}, "direct": {}}
        with self.assertRaisesRegex(ValueError, r"Legacy dependency: Article.*Shared.*Older"):
            check_imports(graph, {"Article"}, {"Older"}, fixture)

        graph["Shared"] = set()
        self.assertEqual(check_imports(graph, {"Article"}, {"Older"}, fixture), (1, 0))

    def test_existing_indirect_import_does_not_allow_a_new_direct_import(self):
        graph = {"Article": {"Shared"}, "Shared": {"Older"}, "Older": set()}
        frozen = {"modern": ["Article"], "reachable": {"Article": ["Older"]},
                  "direct": {"Shared": ["Older"]}}
        self.assertEqual(check_imports(graph, {"Article"}, {"Older"}, frozen), (1, 1))
        graph["Article"].add("Older")
        with self.assertRaisesRegex(ValueError, r"New legacy import: Article.*Older"):
            check_imports(graph, {"Article"}, {"Older"}, frozen)

    def test_formalized_module_cannot_lose_its_tree(self):
        graph = {"Article": set()}
        frozen = {"modern": ["Article"], "reachable": {}, "direct": {}}
        with self.assertRaisesRegex(ValueError, "has lost its authored tree"):
            check_imports(graph, set(), {"Article"}, frozen)
