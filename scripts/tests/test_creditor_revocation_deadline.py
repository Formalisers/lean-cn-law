"""Run the Article 541 boundary examples against the production bridge."""

import subprocess
import sys
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]


class CreditorRevocationDeadlineTests(unittest.TestCase):
    def test_one_year_deadline_and_following_day(self):
        subprocess.run(
            [sys.executable, "scripts/verification/run_registered_audits.py", "--tag", "creditor-revocation"],
            cwd=ROOT, check=True,
        )
