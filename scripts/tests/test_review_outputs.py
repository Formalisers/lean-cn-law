"""Compile the public result contracts against their law-owned modules."""

import subprocess
import sys
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]


class ReviewOutputTests(unittest.TestCase):
    def test_public_result_contracts(self):
        subprocess.run(
            [sys.executable, "scripts/verification/run_registered_audits.py", "--tag", "review-outputs"],
            cwd=ROOT, check=True,
        )
