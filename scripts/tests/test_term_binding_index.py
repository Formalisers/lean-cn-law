from contextlib import closing
import json
from pathlib import Path
import sqlite3
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_term_import_cycles import proposed_imports
from term_binding_index import binding_reader, build


class TermBindingIndexTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source = self.root / "full.json"
        self.index = self.root / "bindings.sqlite"
        self.revision = "d" * 40
        self.payload = {"commit": self.revision, "dirty": False, "modules": ["CnLaw"], "entries": [
            {"id": owner, "reuse": {"import": "import " + module},
             "interpretations": ["rich information the editor does not need"]}
            for owner, module in (("Cn.First.current", "CnLaw.«1-Title».«001-First»"),
                                  ("Cn.Second.other", "CnLaw.Second"),
                                  ("Cn.Third.current", "CnLaw.Third"),
                                  ("current", "CnLaw.Exact"))
        ]}
        self.payload["entries"].append({"id": "discoveryOnly", "interpretations": [1, 2]})
        self.source.write_text(json.dumps(self.payload))

    def test_sqlite_matches_full_catalogue_without_needing_the_json_after_projection(self):
        build(self.source, self.index, self.revision)
        self.source.unlink()
        with binding_reader(self.index, self.revision) as reader:
            self.assertEqual(proposed_imports("use_term First.current => dummy", reader),
                             {"CnLaw.«1-Title».«001-First»"})
            self.assertEqual(reader.resolve("current"), "CnLaw.Exact")
            self.assertEqual(reader.resolve("other"), "CnLaw.Second")
            with self.assertRaisesRegex(ValueError, "no reusable indexed declaration"):
                reader.resolve("discoveryOnly")

    def test_stale_and_ambiguous_fail_closed_and_failed_rebuild_preserves_index(self):
        self.payload["entries"].pop(3)
        self.source.write_text(json.dumps(self.payload))
        build(self.source, self.index, self.revision)
        old = self.index.read_bytes()
        with binding_reader(self.index, self.revision) as reader:
            with self.assertRaisesRegex(ValueError, "Cn.First.current, Cn.Third.current"):
                reader.resolve("current")
        with self.assertRaisesRegex(ValueError, "expected SHA"):
            with binding_reader(self.index, "e" * 40):
                pass
        self.payload["dirty"] = True
        self.source.write_text(json.dumps(self.payload))
        with self.assertRaisesRegex(ValueError, "clean full"):
            build(self.source, self.index, self.revision)
        self.assertEqual(self.index.read_bytes(), old)

    def test_btree_queries_use_exact_and_suffix_indexes(self):
        build(self.source, self.index, self.revision)
        with closing(sqlite3.connect(self.index)) as db:
            for sql in ("SELECT owner FROM binding WHERE name = 'test'",
                        "SELECT name FROM suffix WHERE key = 'test'"):
                plan = db.execute("EXPLAIN QUERY PLAN " + sql).fetchone()[3]
                self.assertIn("SEARCH", plan)
                self.assertNotIn("SCAN", plan)
