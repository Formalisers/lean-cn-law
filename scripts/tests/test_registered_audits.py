from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verification.run_registered_audits import check_audit_dependency_boundary


class AuditDependencyBoundary(unittest.TestCase):
    def test_transitive_audit_import_is_rejected(self):
        files = [
            "CnLaw.lean",
            "CnLaw/Semantics/Example/Query.lean",
            "CnLaw/Semantics/Example/Tests/Fixture.lean",
            "CnLawNormVerify.lean",
        ]
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for name in files:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            audit = "CnLaw.Semantics.Example.Tests.Fixture"
            query = "CnLaw.Semantics.Example.Query"
            with patch("verification.run_registered_audits.subprocess.check_output",
                       return_value="\0".join(files) + "\0"), \
                    patch("verification.run_registered_audits.header_imports",
                          return_value=[{query}, {audit}, set(), set()]):
                with self.assertRaisesRegex(ValueError, "Production imports an audit module"):
                    check_audit_dependency_boundary(root)

            with patch("verification.run_registered_audits.subprocess.check_output",
                       return_value="\0".join(files) + "\0"), \
                    patch("verification.run_registered_audits.header_imports",
                          return_value=[{query}, set(), {query}, set()]):
                check_audit_dependency_boundary(root)


if __name__ == "__main__":
    unittest.main()
