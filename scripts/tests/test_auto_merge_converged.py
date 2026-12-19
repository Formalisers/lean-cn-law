#!/usr/bin/env python3
"""Offline unit tests for scripts/auto_merge_converged.py and its workflow contract."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import auto_merge_converged as amc  # noqa: E402

HEAD_SHA = "a" * 40
OLD_SHA = "b" * 40


def _v2_converged_body(head: str = HEAD_SHA, *, high_impact: bool = False) -> str:
    hi_lines = "\n**High-Impact**: REQUIRED\n- **High-Impact**: PASS — verified.\n" if high_impact else "\n"
    return (
        f"### Independent PR Audit (`{head}`)\n\n"
        f"**Scope**: K{hi_lines}"
        "- **Intent**: PASS — ok\n"
        "- **System**: PASS — ok\n"
        "- **Safety**: PASS — ok\n"
        "- **K**: PASS — ok\n\n"
        "**VERDICT: CONVERGED**\n"
    )


def _make_pr(
    *,
    number: int = 100,
    author: str = "contrib1",
    state: str = "OPEN",
    is_draft: bool = False,
    base_ref: str = "main",
    head_ref: str = "feat/demo",
    head_owner: str = "contrib1",
    head_sha: str = HEAD_SHA,
    mergeable: str = "MERGEABLE",
    merge_state: str = "CLEAN",
    labels: list[str] | None = None,
    files: list[str] | None = None,
    files_truncated: bool = False,
    unresolved_threads: int = 0,
    threads_truncated: bool = False,
    reviews: list[dict] | None = None,
    reviews_truncated: bool = False,
    verify_conclusion: str = "SUCCESS",
    national_conclusion: str = "SUCCESS",
    updated_at: str = "2026-12-19T08:00:00Z",
) -> dict:
    if labels is None:
        labels = ["dept:economic", "track:cross-disciplinary"]
    if files is None:
        files = ["CnLaw/Semantics/Economic/Demo/Rule.lean"]
    if reviews is None:
        reviews = [
            {
                "author": {"login": "zaenzhang", "__typename": "User"},
                "authorAssociation": "MEMBER",
                "state": "APPROVED",
                "body": "LGTM",
                "submittedAt": "2026-12-19T08:00:00Z",
                "commit": {"oid": head_sha},
            }
        ]
    return {
        "number": number,
        "title": f"PR #{number}",
        "url": f"https://github.com/lean-cn-law/lean-cn-law/pull/{number}",
        "state": state,
        "isDraft": is_draft,
        "baseRefName": base_ref,
        "headRefName": head_ref,
        "headRefOid": head_sha,
        "mergeable": mergeable,
        "mergeStateStatus": merge_state,
        "createdAt": "2026-12-19T07:00:00Z",
        "updatedAt": updated_at,
        "author": {"login": author},
        "headRepositoryOwner": {"login": head_owner},
        "labels": {"pageInfo": {"hasNextPage": False}, "nodes": [{"name": l} for l in labels]},
        "files": {"pageInfo": {"hasNextPage": files_truncated}, "nodes": [{"path": f} for f in files]},
        "reviewThreads": {
            "pageInfo": {"hasNextPage": threads_truncated},
            "nodes": [{"isResolved": False} for _ in range(unresolved_threads)],
        },
        "reviews": {"pageInfo": {"hasPreviousPage": reviews_truncated}, "nodes": reviews},
        "commits": {
            "nodes": [
                {
                    "commit": {
                        "oid": head_sha,
                        "statusCheckRollup": {
                            "contexts": {
                                "pageInfo": {"hasNextPage": False},
                                "nodes": [
                                    {"name": "verify", "status": "COMPLETED", "conclusion": verify_conclusion},
                                    {"name": "verify-national", "status": "COMPLETED", "conclusion": national_conclusion},
                                ],
                            }
                        },
                    }
                }
            ]
        },
    }


class AutoMergeGateTests(unittest.TestCase):
    def test_ordinary_approved_green_pr_is_eligible(self) -> None:
        dec = amc.evaluate_pr(_make_pr())
        self.assertTrue(dec.eligible, dec)
        self.assertEqual(dec.action, "MERGE")
        self.assertFalse(dec.high_impact)
        self.assertEqual(dec.converged_by, ("zaenzhang",))

    def test_blocks_draft_non_main_blocking_labels_and_unresolved_threads(self) -> None:
        self.assertFalse(amc.evaluate_pr(_make_pr(is_draft=True)).eligible)
        self.assertFalse(amc.evaluate_pr(_make_pr(base_ref="feat/parent")).eligible)
        for lbl in ("needs-legal-review", "needs-owner-decision", "do-not-merge"):
            dec = amc.evaluate_pr(_make_pr(labels=[lbl]))
            self.assertFalse(dec.eligible, lbl)
        self.assertFalse(amc.evaluate_pr(_make_pr(unresolved_threads=1)).eligible)
        self.assertFalse(amc.evaluate_pr(_make_pr(threads_truncated=True)).eligible)
        self.assertFalse(amc.evaluate_pr(_make_pr(reviews_truncated=True)).eligible)
        self.assertFalse(amc.evaluate_pr(_make_pr(files_truncated=True)).eligible)

    def test_rejects_untrusted_external_and_author_self_approval(self) -> None:
        untrusted = _make_pr(
            reviews=[
                {
                    "author": {"login": "random_stranger", "__typename": "User"},
                    "authorAssociation": "NONE",
                    "state": "APPROVED",
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T08:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                }
            ]
        )
        self.assertFalse(amc.evaluate_pr(untrusted).eligible)

        self_rev = _make_pr(
            author="zaenzhang",
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "APPROVED",
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T08:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                }
            ],
        )
        self.assertFalse(amc.evaluate_pr(self_rev).eligible)

    def test_same_reviewer_stale_cr_is_cleared_but_cross_reviewer_stale_cr_holds(self) -> None:
        same_rev = _make_pr(
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "CHANGES_REQUESTED",
                    "body": "Fix proof",
                    "submittedAt": "2026-12-19T07:00:00Z",
                    "commit": {"oid": OLD_SHA},
                },
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "APPROVED",
                    "body": "Fixed",
                    "submittedAt": "2026-12-19T08:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
            ]
        )
        self.assertTrue(amc.evaluate_pr(same_rev).eligible)

        cross_rev = _make_pr(
            reviews=[
                {
                    "author": {"login": "laazy", "__typename": "User"},
                    "authorAssociation": "OWNER",
                    "state": "CHANGES_REQUESTED",
                    "body": "Check edge case",
                    "submittedAt": "2026-12-19T07:00:00Z",
                    "commit": {"oid": OLD_SHA},
                },
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "APPROVED",
                    "body": "Looks good",
                    "submittedAt": "2026-12-19T08:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
            ]
        )
        dec = amc.evaluate_pr(cross_rev)
        self.assertFalse(dec.eligible)
        self.assertEqual(dec.action, "HOLD_STALE_CROSS_CR")
        self.assertEqual(dec.stale_cross_reviewers, ("laazy",))

    def test_high_impact_requires_explicit_v2_high_impact_verified_audit_and_fast_tracks(self) -> None:
        # Bare APPROVED without V2 High-Impact audit is held on Kernel/Skills paths.
        bare_hi = _make_pr(number=201, files=["CnLaw/Kernel/Organization.lean"])
        dec_bare = amc.evaluate_pr(bare_hi)
        self.assertFalse(dec_bare.eligible)
        self.assertTrue(dec_bare.high_impact)
        self.assertEqual(dec_bare.action, "HOLD_HIGH_IMPACT")

        # Full V2 High-Impact verified CONVERGED audit passes and ranks ahead of older ordinary PRs.
        verified_hi = _make_pr(
            number=202,
            files=["CnLaw/Kernel/Organization.lean"],
            updated_at="2026-12-19T09:00:00Z",
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "COMMENTED",
                    "body": _v2_converged_body(high_impact=True),
                    "submittedAt": "2026-12-19T09:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                }
            ],
        )
        dec_hi = amc.evaluate_pr(verified_hi)
        self.assertTrue(dec_hi.eligible, dec_hi)
        self.assertTrue(dec_hi.high_impact)

        older_ord = amc.evaluate_pr(_make_pr(number=101, updated_at="2026-12-19T06:00:00Z"))
        ranked = amc.rank_candidates([older_ord, dec_hi])
        self.assertEqual([d.number for d in ranked], [202, 101])

    def test_blocks_stacked_parent_and_pending_ci(self) -> None:
        stacked = _make_pr(head_owner="lean-cn-law", head_ref="feat/parent-branch")
        dec_stack = amc.evaluate_pr(stacked, open_non_main_bases={"feat/parent-branch"})
        self.assertFalse(dec_stack.eligible)
        self.assertEqual(dec_stack.action, "HOLD_STACKED")

        pending_ci = _make_pr(verify_conclusion="")
        dec_ci = amc.evaluate_pr(pending_ci)
        self.assertFalse(dec_ci.eligible)
        self.assertEqual(dec_ci.action, "HOLD_CI")

    def test_workflow_security_contract(self) -> None:
        wf = (ROOT / ".github/workflows/converged-pr-automerge.yml").read_text(encoding="utf-8")
        self.assertNotIn("pull_request_target", wf)
        self.assertNotIn("pull_request:", wf)
        self.assertIn("schedule:", wf)
        self.assertIn("workflow_dispatch:", wf)
        self.assertIn("ref: main", wf)
        self.assertIn("persist-credentials: false", wf)
        self.assertIn("sparse-checkout:", wf)
        self.assertIn("scripts/auto_merge_converged.py", wf)
        self.assertNotIn("--delete-branch", wf)
        self.assertIn("dry_run", wf)

    def test_apply_mode_refreshes_single_pr_before_squash_merge(self) -> None:
        list_pr = _make_pr(number=301, mergeable="UNKNOWN", merge_state="UNKNOWN")
        unknown_pr = _make_pr(number=301, mergeable="UNKNOWN", merge_state="UNKNOWN")
        fresh_pr = _make_pr(number=301, mergeable="MERGEABLE", merge_state="CLEAN")
        merged_calls: list[tuple[str, int, str]] = []

        def fake_merge(repo: str, number: int, sha: str) -> tuple[bool, str]:
            merged_calls.append((repo, number, sha))
            if len(merged_calls) == 1:
                return False, "GraphQL: Base branch was modified. Review and try the merge again."
            return True, "merged"

        with (
            patch.object(amc, "fetch_open_prs", return_value=[list_pr]),
            patch.object(amc, "fetch_single_pr", side_effect=[list_pr, unknown_pr, fresh_pr, fresh_pr]),
            patch.object(amc, "execute_squash_merge", side_effect=fake_merge),
            patch.object(amc.time, "sleep", return_value=None),
        ):
            rc = amc.main(["--apply", "--max-merges", "5"])
        self.assertEqual(rc, 0)
        self.assertEqual(
            merged_calls,
            [(amc.DEFAULT_REPO, 301, HEAD_SHA), (amc.DEFAULT_REPO, 301, HEAD_SHA)],
        )

    def test_pre_screen_skips_unreviewed_and_keeps_converged_candidates(self) -> None:
        self.assertTrue(amc._is_pre_screen_candidate(_make_pr()))
        self.assertFalse(amc._is_pre_screen_candidate(_make_pr(reviews=[])))
        self.assertFalse(amc._is_pre_screen_candidate(_make_pr(is_draft=True)))
        self.assertFalse(amc._is_pre_screen_candidate(_make_pr(labels=["do-not-merge"])))
        conv_comment = _make_pr(
            reviews=[
                {
                    "author": {"login": "Acfufu", "__typename": "User"},
                    "authorAssociation": "OWNER",
                    "state": "COMMENTED",
                    "body": _v2_converged_body(),
                    "commit": {"oid": HEAD_SHA},
                }
            ]
        )
        self.assertTrue(amc._is_pre_screen_candidate(conv_comment))


if __name__ == "__main__":
    unittest.main()
