#!/usr/bin/env python3
"""Offline unit tests for scripts/auto_merge_converged.py and its read-only workflow contract."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import auto_merge_converged as amc  # noqa: E402
import repo_rsi_digest as rsi  # noqa: E402

HEAD_SHA = "a" * 40
OLD_SHA = "b" * 40
BASE_SHA = "c" * 40
WORKFLOW_ID = 446055260
ZERO_DRIFT: dict = {"complete": True, "commits": [], "files": []}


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


def _make_run_meta(
    *,
    pr_number: int = 100,
    run_id: int = 50001,
    workflow_id: int = WORKFLOW_ID,
    event: str = "pull_request",
    path: str = amc.CANONICAL_CI_WORKFLOW_PATH,
    head_sha: str = HEAD_SHA,
    base_sha: str = BASE_SHA,
    pull_requests: list[dict] | None = None,
) -> dict:
    if pull_requests is None:
        pull_requests = [
            {
                "number": pr_number,
                "head": {"sha": head_sha},
                "base": {"sha": base_sha},
            }
        ]
    return {
        "id": run_id,
        "workflow_id": workflow_id,
        "event": event,
        "path": path,
        "head_sha": head_sha,
        "pull_requests": pull_requests,
    }


def _make_check_run(
    name: str,
    *,
    status: str = "COMPLETED",
    conclusion: str = "SUCCESS",
    run_id: int = 50001,
    run_attempt: int = 1,
    created_at: str = "2026-12-19T08:00:00Z",
    workflow_name: str | None = amc.CANONICAL_CI_WORKFLOW,
    workflow_id: int | None = WORKFLOW_ID,
    event: str = "pull_request",
    include_run_meta: bool = True,
    annotations: list[dict] | None = None,
    annotations_truncated: bool = False,
) -> dict:
    ctx: dict = {
        "__typename": "CheckRun",
        "name": name,
        "status": status,
        "conclusion": conclusion,
        "startedAt": created_at,
        "completedAt": created_at,
        "databaseId": run_id * 10 + run_attempt,
        "annotations": {
            "pageInfo": {"hasNextPage": annotations_truncated},
            "nodes": list(annotations or ()),
        },
    }
    if include_run_meta:
        wf_obj: dict = {}
        if workflow_name is not None:
            wf_obj["name"] = workflow_name
        if workflow_id is not None:
            wf_obj["databaseId"] = workflow_id
        ctx["checkSuite"] = {
            "workflowRun": {
                "databaseId": run_id,
                "runNumber": 100,
                "runAttempt": run_attempt,
                "event": event,
                "createdAt": created_at,
                "workflow": wf_obj,
            }
        }
    return ctx


def _make_commit(
    oid: str = HEAD_SHA,
    *,
    author_login: str | None = "contrib1",
    author_email: str = "contrib1@users.noreply.github.com",
    committer_login: str | None = "contrib1",
    committer_name: str = "Contributor",
    committer_email: str = "contrib1@users.noreply.github.com",
    message: str = "feat(demo): add model",
) -> dict:
    return {
        "commit": {
            "oid": oid,
            "author": {
                "user": {"login": author_login} if author_login is not None else None,
                "name": author_login or "Unknown",
                "email": author_email,
            },
            "committer": {
                "user": {"login": committer_login} if committer_login is not None else None,
                "name": committer_name,
                "email": committer_email,
            },
            "message": message,
        }
    }


def _make_pr(
    *,
    number: int = 100,
    author: str = "contrib1",
    state: str = "OPEN",
    is_draft: bool = False,
    base_ref: str = "main",
    base_sha: str = BASE_SHA,
    head_ref: str = "feat/demo",
    head_owner: str = "contrib1",
    head_sha: str = HEAD_SHA,
    mergeable: str = "MERGEABLE",
    merge_state: str = "CLEAN",
    labels: list[str] | None = None,
    files: list[str] | list[dict] | None = None,
    changed_files: int | None = None,
    files_truncated: bool = False,
    unresolved_threads: int = 0,
    threads_truncated: bool = False,
    reviews: list[dict] | None = None,
    reviews_truncated: bool = False,
    commits: list[dict] | None = None,
    commits_truncated: bool = False,
    check_contexts: list[dict] | None = None,
    checks_truncated: bool = False,
    updated_at: str = "2026-12-19T08:00:00Z",
) -> dict:
    if labels is None:
        labels = ["dept:economic", "track:cross-disciplinary"]
    if files is None:
        file_nodes = [{"path": "CnLaw/Semantics/Economic/Demo/Rule.lean", "changeType": "MODIFIED"}]
    else:
        file_nodes = [
            f if isinstance(f, dict) else {"path": f, "changeType": "MODIFIED"}
            for f in files
        ]
    if changed_files is None:
        changed_files = len(file_nodes)
    if reviews is None:
        reviews = [
            {
                "author": {"login": "zaenzhang", "__typename": "User"},
                "authorAssociation": "MEMBER",
                "state": "APPROVED",
                "body": _v2_converged_body(head_sha),
                "submittedAt": "2026-12-19T08:05:00Z",
                "commit": {"oid": head_sha},
            }
        ]
    if commits is None:
        commits = [_make_commit(head_sha, author_login=author, committer_login=author)]
    if check_contexts is None:
        check_contexts = [
            _make_check_run("verify"),
            _make_check_run("verify-national"),
        ]
    return {
        "number": number,
        "title": f"PR #{number}",
        "url": f"https://github.com/lean-cn-law/lean-cn-law/pull/{number}",
        "state": state,
        "isDraft": is_draft,
        "baseRefName": base_ref,
        "baseRefOid": base_sha,
        "headRefName": head_ref,
        "headRefOid": head_sha,
        "changedFiles": changed_files,
        "mergeable": mergeable,
        "mergeStateStatus": merge_state,
        "createdAt": "2026-12-19T07:00:00Z",
        "updatedAt": updated_at,
        "author": {"login": author},
        "headRepositoryOwner": {"login": head_owner},
        "labels": {"pageInfo": {"hasNextPage": False}, "nodes": [{"name": l} for l in labels]},
        "files": {"pageInfo": {"hasNextPage": files_truncated}, "nodes": file_nodes},
        "reviewThreads": {
            "pageInfo": {"hasNextPage": threads_truncated},
            "nodes": [{"isResolved": False} for _ in range(unresolved_threads)],
        },
        "reviews": {"pageInfo": {"hasPreviousPage": reviews_truncated}, "nodes": reviews},
        "commits": {"pageInfo": {"hasNextPage": commits_truncated}, "nodes": commits},
        "headCommit": {
            "nodes": [
                {
                    "commit": {
                        "oid": head_sha,
                        "statusCheckRollup": {
                            "contexts": {
                                "pageInfo": {"hasNextPage": checks_truncated, "endCursor": None},
                                "nodes": check_contexts,
                            }
                        },
                    }
                }
            ]
        },
    }


def _eval(pr: dict, **kwargs) -> amc.MergeDecision:
    """Helper supplying matching workflow_run_meta and ZERO_DRIFT by default."""
    kwargs.setdefault("workflow_run_meta", _make_run_meta(pr_number=pr["number"], head_sha=pr["headRefOid"]))
    kwargs.setdefault("main_drift", ZERO_DRIFT)
    return amc.evaluate_pr(pr, **kwargs)


class AutoMergeGateTests(unittest.TestCase):
    def test_ordinary_pr_requires_parsed_independent_audit_not_bare_lgtm_approval(self) -> None:
        dec_approved = _eval(_make_pr())
        self.assertTrue(dec_approved.eligible, dec_approved)
        self.assertEqual(dec_approved.action, "MERGE")
        self.assertEqual(dec_approved.converged_by, ("zaenzhang",))

        commented_pr = _make_pr(
            reviews=[
                {
                    "author": {"login": "Acfufu", "__typename": "User"},
                    "authorAssociation": "OWNER",
                    "state": "COMMENTED",
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T08:05:00Z",
                    "commit": {"oid": HEAD_SHA},
                }
            ]
        )
        dec_commented = _eval(commented_pr)
        self.assertTrue(dec_commented.eligible, dec_commented)
        self.assertEqual(dec_commented.converged_by, ("Acfufu",))

        bare_lgtm = _make_pr(
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "APPROVED",
                    "body": "LGTM",
                    "submittedAt": "2026-12-19T08:05:00Z",
                    "commit": {"oid": HEAD_SHA},
                }
            ]
        )
        dec_bare = _eval(bare_lgtm)
        self.assertFalse(dec_bare.eligible)
        self.assertEqual(dec_bare.action, "HOLD_NEEDS_AUDIT")

        superseded = _make_pr(
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "COMMENTED",
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T08:05:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "COMMENTED",
                    "body": "Hold on, checking one more edge case",
                    "submittedAt": "2026-12-19T08:06:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
            ]
        )
        self.assertFalse(_eval(superseded).eligible)

    def test_participants_exclude_positive_votes_but_preserve_unresolved_historical_cr(self) -> None:
        # P1-1 regression: reviewer `laazy` filed CR on OLD_SHA, then pushed a follow-up commit
        # (becoming a participant), while `zaenzhang` gave CONVERGED on HEAD_SHA.
        # `laazy`'s historical CR MUST NOT disappear with participant filtering!
        former_cr_became_participant = _make_pr(
            commits=[
                _make_commit(OLD_SHA, author_login="contrib1", committer_login="contrib1"),
                _make_commit(HEAD_SHA, author_login="laazy", committer_login="laazy"),
            ],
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
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T08:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
            ],
        )
        dec = _eval(former_cr_became_participant)
        self.assertFalse(dec.eligible)
        self.assertEqual(dec.action, "HOLD_STALE_CROSS_CR")
        self.assertEqual(dec.stale_cross_reviewers, ("laazy",))

        # Even if `laazy` tries to self-approve on HEAD after pushing a commit, they are no longer
        # independent so their earlier CR still requires human resolution.
        self_clear_attempt = _make_pr(
            commits=[
                _make_commit(OLD_SHA, author_login="contrib1", committer_login="contrib1"),
                _make_commit(HEAD_SHA, author_login="laazy", committer_login="laazy"),
            ],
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
                    "author": {"login": "laazy", "__typename": "User"},
                    "authorAssociation": "OWNER",
                    "state": "APPROVED",
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T07:30:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "APPROVED",
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T08:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
            ],
        )
        dec_self = _eval(self_clear_attempt)
        self.assertFalse(dec_self.eligible)
        self.assertEqual(dec_self.action, "HOLD_STALE_CROSS_CR")
        self.assertEqual(dec_self.stale_cross_reviewers, ("laazy",))

        # Maintainer who pushed a fix commit cannot supply the sole positive audit.
        pushed_by_reviewer = _make_pr(
            commits=[
                _make_commit(OLD_SHA, author_login="contrib1", committer_login="contrib1"),
                _make_commit(HEAD_SHA, author_login="zaenzhang", committer_login="zaenzhang"),
            ]
        )
        self.assertEqual(_eval(pushed_by_reviewer).action, "SKIP")

        # Co-authored-by via GitHub noreply excludes reviewer.
        coauthored_by_reviewer = _make_pr(
            commits=[
                _make_commit(
                    HEAD_SHA,
                    message="fix: polish\n\nCo-authored-by: zaenzhang <23573175+zaenzhang@users.noreply.github.com>",
                )
            ]
        )
        self.assertFalse(_eval(coauthored_by_reviewer).eligible)

        # Unlinked commit author / unresolved human co-author / truncated commits hold.
        self.assertEqual(
            _eval(_make_pr(commits=[_make_commit(HEAD_SHA, author_login=None, author_email="m@example.com")])).action,
            "HOLD_PARTICIPANT_UNKNOWN",
        )
        self.assertEqual(
            _eval(_make_pr(commits=[_make_commit(HEAD_SHA, message="feat\n\nCo-authored-by: X <x@example.com>")])).action,
            "HOLD_PARTICIPANT_UNKNOWN",
        )
        self.assertEqual(_eval(_make_pr(commits_truncated=True)).action, "HOLD_PARTICIPANT_UNKNOWN")

        # Known AI co-author + GitHub web-flow committer remain eligible.
        ai_and_webflow = _make_pr(
            commits=[
                _make_commit(
                    HEAD_SHA,
                    author_login="contrib1",
                    committer_login=None,
                    committer_name="GitHub",
                    committer_email="noreply@github.com",
                    message="feat: model\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
                )
            ]
        )
        self.assertTrue(_eval(ai_and_webflow).eligible)

    def test_checks_pr_scope_binding_annotations_and_order_independence(self) -> None:
        # 1. Truncated check contexts -> HOLD_CI.
        self.assertEqual(_eval(_make_pr(checks_truncated=True)).action, "HOLD_CI")

        # 2. P1-3: workflow_dispatch event (even when both checks succeed) -> HOLD_CI.
        dispatch_checks = [
            _make_check_run("verify", event="workflow_dispatch"),
            _make_check_run("verify-national", event="workflow_dispatch"),
        ]
        self.assertEqual(
            _eval(
                _make_pr(check_contexts=dispatch_checks),
                workflow_run_meta=_make_run_meta(event="workflow_dispatch"),
            ).action,
            "HOLD_CI",
        )

        # 3. P1-3: missing workflow name or missing workflow.databaseId -> HOLD_CI.
        missing_wf_name = [
            _make_check_run("verify", workflow_name=None),
            _make_check_run("verify-national", workflow_name=None),
        ]
        self.assertEqual(_eval(_make_pr(check_contexts=missing_wf_name)).action, "HOLD_CI")
        missing_wf_id = [
            _make_check_run("verify", workflow_id=None),
            _make_check_run("verify-national", workflow_id=None),
        ]
        self.assertEqual(_eval(_make_pr(check_contexts=missing_wf_id)).action, "HOLD_CI")

        # 4. P1-3: missing or mismatched REST workflow_run_meta (wrong PR, wrong workflow_id, wrong base/head, wrong path).
        self.assertEqual(_eval(_make_pr(), workflow_run_meta=None).action, "HOLD_CI")
        self.assertEqual(_eval(_make_pr(), workflow_run_meta=_make_run_meta(pr_number=999)).action, "HOLD_CI")
        self.assertEqual(_eval(_make_pr(), workflow_run_meta=_make_run_meta(workflow_id=12345)).action, "HOLD_CI")
        self.assertEqual(_eval(_make_pr(), workflow_run_meta=_make_run_meta(path=".github/workflows/other.yml")).action, "HOLD_CI")
        self.assertEqual(_eval(_make_pr(), workflow_run_meta=_make_run_meta(head_sha=OLD_SHA)).action, "HOLD_CI")
        self.assertEqual(_eval(_make_pr(), workflow_run_meta=_make_run_meta(base_sha="short")).action, "HOLD_CI")

        # 5. P1-3: Norm-Semantics independent review warning -> HOLD_MANUAL_REVIEW.
        norm_warn_checks = [
            _make_check_run(
                "verify",
                annotations=[
                    {
                        "annotationLevel": "WARNING",
                        "message": "Norm\u2013Semantics verification failed; independent review required.",
                    }
                ],
            ),
            _make_check_run("verify-national"),
        ]
        dec_warn = _eval(_make_pr(check_contexts=norm_warn_checks))
        self.assertFalse(dec_warn.eligible)
        self.assertEqual(dec_warn.action, "HOLD_MANUAL_REVIEW")

        # Truncated annotations also fail closed to HOLD_MANUAL_REVIEW.
        trunc_ann = [
            _make_check_run("verify", annotations_truncated=True),
            _make_check_run("verify-national"),
        ]
        self.assertEqual(_eval(_make_pr(check_contexts=trunc_ann)).action, "HOLD_MANUAL_REVIEW")

        # Ordinary transition-window advisory warnings MUST NOT be treated as failures.
        advisory_checks = [
            _make_check_run("verify"),
            _make_check_run(
                "verify-national",
                annotations=[
                    {
                        "annotationLevel": "WARNING",
                        "message": "PR #123: #2074 new gates are advisory until 2026-12-28; existing gates remain required.",
                    },
                    {
                        "annotationLevel": "WARNING",
                        "message": "#2348 anti-bypass architecture gates advisory until 2026-12-28; existing diagnostics remain strict.",
                    },
                ],
            ),
        ]
        dec_adv = _eval(_make_pr(check_contexts=advisory_checks))
        self.assertTrue(dec_adv.eligible, dec_adv)
        self.assertEqual(dec_adv.action, "MERGE")

        # 6. Same workflowRun re-run order independence (attempt 1 FAIL + attempt 2 PASS -> MERGE in both orders).
        a1_fail = _make_check_run("verify", conclusion="FAILURE", run_id=600, run_attempt=1)
        a2_pass = _make_check_run("verify", conclusion="SUCCESS", run_id=600, run_attempt=2)
        nat_pass = _make_check_run("verify-national", conclusion="SUCCESS", run_id=600, run_attempt=1)
        meta_600 = _make_run_meta(run_id=600)
        for order in ([a1_fail, a2_pass, nat_pass], [a2_pass, a1_fail, nat_pass]):
            dec = _eval(_make_pr(check_contexts=order), workflow_run_meta=meta_600)
            self.assertTrue(dec.eligible, dec)

        # Attempt 1 PASS + attempt 2 FAIL -> HOLD_CI in both orders.
        a1_pass = _make_check_run("verify", conclusion="SUCCESS", run_id=600, run_attempt=1)
        a2_fail = _make_check_run("verify", conclusion="FAILURE", run_id=600, run_attempt=2)
        for order in ([a1_pass, a2_fail, nat_pass], [a2_fail, a1_pass, nat_pass]):
            self.assertEqual(_eval(_make_pr(check_contexts=order), workflow_run_meta=meta_600).action, "HOLD_CI")

        # StatusContext spoofing, split runs, in-progress run, duplicate ties -> HOLD_CI.
        spoofed = [{"__typename": "StatusContext", "context": "verify", "state": "SUCCESS"}, _make_check_run("verify-national")]
        self.assertEqual(_eval(_make_pr(check_contexts=spoofed)).action, "HOLD_CI")
        in_prog = [_make_check_run("verify", status="IN_PROGRESS", conclusion=""), _make_check_run("verify-national")]
        self.assertEqual(_eval(_make_pr(check_contexts=in_prog)).action, "HOLD_CI")

    def test_main_drift_catches_cross_directory_imports_and_same_law_id_on_real_files(self) -> None:
        # P1-2 regression using real repo files:
        # PromotionBenefits.lean (DiplomaticService) directly imports RankAuthority.lean (DiplomaticPersonnel),
        # and both model cn_04_054!
        promo_path = "CnLaw/Semantics/Administrative/DiplomaticService/PromotionBenefits.lean"
        rank_path = "CnLaw/Semantics/Administrative/DiplomaticPersonnel/RankAuthority.lean"
        cand_pr = _make_pr(files=[promo_path])

        # Case A: Without dependency_proof, cross-directory drift on another .lean file MUST fail closed.
        drift_no_proof = {
            "complete": True,
            "commits": [{"oid": "d" * 40, "committedDate": "2026-12-19T08:10:00Z"}],
            "files": [rank_path],
        }
        dec_no_proof = _eval(cand_pr, main_drift=drift_no_proof)
        self.assertFalse(dec_no_proof.eligible)
        self.assertEqual(dec_no_proof.action, "HOLD_MAIN_DRIFT")

        # Case B: With live dependency proof computed from the real repository files, BOTH direct import
        # AND shared law_id (cn_04_054) are detected -> HOLD_MAIN_DRIFT.
        real_proof = amc.build_dependency_proof(
            candidate_paths=[promo_path],
            drift_files=[rank_path],
            repo_root=ROOT,
        )
        self.assertTrue(real_proof["verified"], real_proof)
        self.assertIn("CnLaw.Semantics.Administrative.DiplomaticPersonnel.RankAuthority", real_proof["candidate_imports"])
        self.assertIn("cn_04_054", real_proof["candidate_law_ids"])
        self.assertIn("cn_04_054", real_proof["drift_law_ids"])
        drift_with_real_proof = {**drift_no_proof, "dependency_proof": real_proof}
        dec_real = _eval(cand_pr, main_drift=drift_with_real_proof)
        self.assertFalse(dec_real.eligible)
        self.assertEqual(dec_real.action, "HOLD_MAIN_DRIFT")

        # Case C: Shared law_id across different directories even without direct import -> HOLD_MAIN_DRIFT.
        same_law_proof = amc.build_dependency_proof(
            candidate_paths=["CnLaw/Semantics/Administrative/DirA/Part1.lean"],
            drift_files=["CnLaw/Semantics/Administrative/DirB/Part2.lean"],
            candidate_texts={"CnLaw/Semantics/Administrative/DirA/Part1.lean": 'import CnLaw.Kernel.Basic\ndef id1 := "cn_04_054"\n'},
            drift_texts={"CnLaw/Semantics/Administrative/DirB/Part2.lean": 'import CnLaw.Kernel.Basic\ndef id2 := "cn_04_054"\n'},
        )
        dec_same_law = _eval(
            _make_pr(files=["CnLaw/Semantics/Administrative/DirA/Part1.lean"]),
            main_drift={
                "complete": True,
                "commits": [{"oid": "e" * 40, "committedDate": "2026-12-19T08:10:00Z"}],
                "files": ["CnLaw/Semantics/Administrative/DirB/Part2.lean"],
                "dependency_proof": same_law_proof,
            },
        )
        self.assertEqual(dec_same_law.action, "HOLD_MAIN_DRIFT")

        # Case D: Verified disjoint statute (no shared imports, no shared law_id, no infra drift) -> MERGE.
        disjoint_proof = amc.build_dependency_proof(
            candidate_paths=["CnLaw/Semantics/Economic/Demo/Rule.lean"],
            drift_files=["CnLaw/Semantics/Administrative/InfectiousDisease/Response.lean"],
            candidate_texts={"CnLaw/Semantics/Economic/Demo/Rule.lean": 'import CnLaw.Kernel.Basic\ndef id1 := "cn_05_099"\n'},
            drift_texts={"CnLaw/Semantics/Administrative/InfectiousDisease/Response.lean": 'import CnLaw.Kernel.Basic\ndef id2 := "cn_04_017"\n'},
        )
        drift_disjoint = {
            "complete": True,
            "commits": [{"oid": "f" * 40, "committedDate": "2026-12-19T08:10:00Z"}],
            "files": [
                "CnLaw/Semantics/Administrative/InfectiousDisease/Response.lean",
                "README.md",
                "site/index.html",
            ],
            "dependency_proof": disjoint_proof,
        }
        self.assertTrue(_eval(_make_pr(), main_drift=drift_disjoint).eligible)

        # Case E: High-Impact PR + ANY newer main commit (#2053) -> HOLD_MAIN_DRIFT.
        hi_pr = _make_pr(
            files=["scripts/verification/verify_coverage.py"],
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "COMMENTED",
                    "body": _v2_converged_body(high_impact=True),
                    "submittedAt": "2026-12-19T08:05:00Z",
                    "commit": {"oid": HEAD_SHA},
                }
            ],
        )
        self.assertEqual(
            _eval(
                hi_pr,
                allow_high_impact=True,
                main_drift={
                    "complete": True,
                    "commits": [{"oid": "c" * 40, "committedDate": "2026-12-19T08:10:00Z"}],
                    "files": ["tests/semantics/ReviewOutputs.lean"],
                },
            ).action,
            "HOLD_MAIN_DRIFT",
        )

    def test_rename_preserves_previous_filename_and_verifies_complete_file_count(self) -> None:
        # P1-4 regression: renaming `scripts/check_foo.py` (high-impact) -> `scripts/tool.py` (ordinary)
        # MUST keep High-Impact classification!
        renamed_out = _make_pr(
            files=[{"path": "scripts/tool.py", "changeType": "RENAMED"}],
            changed_files=1,
        )
        # GraphQL alone lacks previous_filename -> fail-closed HOLD_FILES_INCOMPLETE.
        dec_gql_only = _eval(renamed_out, allow_high_impact=False)
        self.assertFalse(dec_gql_only.eligible)
        self.assertEqual(dec_gql_only.action, "HOLD_FILES_INCOMPLETE")

        # With REST entries including previous_filename -> high_impact=True -> HOLD_HIGH_IMPACT!
        dec_rest = _eval(
            renamed_out,
            allow_high_impact=False,
            all_file_entries=[
                {"path": "scripts/tool.py", "previous_filename": "scripts/check_foo.py", "status": "renamed"}
            ],
        )
        self.assertFalse(dec_rest.eligible)
        self.assertTrue(dec_rest.high_impact)
        self.assertEqual(dec_rest.action, "HOLD_HIGH_IMPACT")

        # File count mismatch (changedFiles=2 but only 1 entry) -> HOLD_FILES_INCOMPLETE.
        count_mismatch = _make_pr(files=["scripts/tool.py"], changed_files=2)
        self.assertEqual(
            _eval(count_mismatch, all_file_entries=[{"path": "scripts/tool.py", "status": "modified"}]).action,
            "HOLD_FILES_INCOMPLETE",
        )

        # Positive control: ordinary non-renamed `scripts/tool.py` with exact count -> eligible.
        ordinary_tool = _make_pr(files=["scripts/tool.py"], changed_files=1)
        dec_ok = _eval(ordinary_tool, allow_high_impact=False)
        self.assertTrue(dec_ok.eligible, dec_ok)
        self.assertFalse(dec_ok.high_impact)

    def test_same_reviewer_stale_cr_cleared_and_cross_reviewer_holds(self) -> None:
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
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T08:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
            ]
        )
        self.assertTrue(_eval(same_rev).eligible)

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
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T08:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
            ]
        )
        dec = _eval(cross_rev)
        self.assertEqual(dec.action, "HOLD_STALE_CROSS_CR")
        self.assertEqual(dec.stale_cross_reviewers, ("laazy",))

    def test_blocks_draft_non_main_blocking_labels_and_unresolved_threads(self) -> None:
        self.assertFalse(_eval(_make_pr(is_draft=True)).eligible)
        self.assertFalse(_eval(_make_pr(base_ref="feat/parent")).eligible)
        for lbl in ("needs-legal-review", "needs-owner-decision", "do-not-merge"):
            self.assertFalse(_eval(_make_pr(labels=[lbl])).eligible, lbl)
        self.assertFalse(_eval(_make_pr(unresolved_threads=1)).eligible)
        self.assertFalse(_eval(_make_pr(threads_truncated=True)).eligible)
        self.assertFalse(_eval(_make_pr(reviews_truncated=True)).eligible)
        self.assertEqual(_eval(_make_pr(files_truncated=True)).action, "HOLD_FILES_INCOMPLETE")

    def test_high_impact_gate_and_dynamic_delegation_for_3040_and_3246(self) -> None:
        bare_hi = _make_pr(number=201, files=["CnLaw/Kernel/Organization.lean"])
        dec_bare = _eval(bare_hi)
        self.assertFalse(dec_bare.eligible)
        self.assertTrue(dec_bare.high_impact)
        self.assertEqual(dec_bare.action, "HOLD_HIGH_IMPACT")

        # Main already contains #3246 (`scripts/audit_high_impact_merges.py` is high-impact).
        audit_script_pr = _make_pr(number=203, files=["scripts/audit_high_impact_merges.py"])
        dec_3246 = _eval(audit_script_pr, allow_high_impact=False)
        self.assertTrue(dec_3246.high_impact)
        self.assertEqual(dec_3246.action, "HOLD_HIGH_IMPACT")

        # Main already contains #3040 (Chinese V2 audit heading).
        bilingual_pr = _make_pr(
            number=204,
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "COMMENTED",
                    "body": (
                        f"### 独立 PR 审查（`{HEAD_SHA}`）\n\n"
                        "**审查范围**：Lean 内核\n"
                        "- **意图对齐**：通过 — 已核。\n"
                        "- **全系统对齐**：通过 — 已核。\n"
                        "- **安全底线**：通过 — 已核。\n"
                        "- **Lean 内核**：通过 — 已核。\n\n"
                        "**VERDICT: CONVERGED**\n"
                    ),
                    "submittedAt": "2026-12-19T09:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                }
            ],
        )
        self.assertTrue(_eval(bilingual_pr).eligible)

    def test_apply_mode_flushes_merged_count_on_mid_batch_exception_and_live_rechecks(self) -> None:
        # P2-5 regression: 2 eligible candidates; #1 merges cleanly, #2 raises during live re-check.
        # Exception MUST propagate (keep failed exit status), while `--github-output` MUST record `merged_count=1`!
        pr1 = _make_pr(
            number=401,
            updated_at="2026-12-19T08:00:00Z",
            check_contexts=[_make_check_run("verify", run_id=50401), _make_check_run("verify-national", run_id=50401)],
        )
        pr2 = _make_pr(
            number=402,
            updated_at="2026-12-19T08:01:00Z",
            check_contexts=[_make_check_run("verify", run_id=50402), _make_check_run("verify-national", run_id=50402)],
        )
        merged_calls: list[int] = []
        run_meta_by_id = {
            50401: _make_run_meta(pr_number=401, run_id=50401),
            50402: _make_run_meta(pr_number=402, run_id=50402),
        }

        def fetch_single_side_effect(repo: str, number: int) -> dict:
            fetch_single_side_effect.calls.append(number)
            # Initial scan: 401, 402; live pre-merge: 401 succeeds, 402 raises!
            if len(fetch_single_side_effect.calls) == 4 and number == 402:
                raise RuntimeError("simulated GitHub API outage mid-batch")
            return pr1 if number == 401 else pr2

        fetch_single_side_effect.calls = []  # type: ignore[attr-defined]

        with tempfile.TemporaryDirectory() as tmp:
            gh_out = Path(tmp) / "github_output.txt"
            with (
                patch.object(amc, "fetch_open_prs", return_value=[pr1, pr2]),
                patch.object(amc, "fetch_single_pr", side_effect=fetch_single_side_effect),
                patch.object(amc, "fetch_workflow_run_meta", side_effect=lambda r, rid: run_meta_by_id[rid]),
                patch.object(amc, "fetch_stacked_child_prs", return_value=[]),
                patch.object(amc, "fetch_main_drift", return_value=ZERO_DRIFT),
                patch.object(amc, "execute_squash_merge", side_effect=lambda r, n, s: (merged_calls.append(n) or True, "ok")),
            ):
                with self.assertRaises(RuntimeError):
                    amc.main(["--apply", "--no-high-impact", "--max-merges", "5", "--github-output", str(gh_out)])
            self.assertEqual(merged_calls, [401])
            self.assertTrue(gh_out.is_file(), "GITHUB_OUTPUT must be written even when batch aborts mid-way")
            self.assertEqual(gh_out.read_text(encoding="utf-8").splitlines(), ["merged_count=1"])

        # Hydrate regression: GraphQL RENAMED node triggers REST fetch_all_pr_file_entries to recover previous_filename.
        renamed_pr = _make_pr(
            number=403,
            files=[{"path": "scripts/tool.py", "changeType": "RENAMED"}],
            changed_files=1,
        )
        with (
            patch.object(
                amc,
                "fetch_all_pr_file_entries",
                return_value=[{"path": "scripts/tool.py", "previous_filename": "scripts/check_foo.py", "status": "renamed"}],
            ) as mock_rest_files,
            patch.object(amc, "fetch_workflow_run_meta", return_value=_make_run_meta(pr_number=403)),
            patch.object(amc, "fetch_main_drift", return_value=ZERO_DRIFT),
        ):
            dec_hydrated = amc._hydrate_and_evaluate(
                amc.DEFAULT_REPO,
                renamed_pr,
                open_non_main_bases=frozenset(),
                repo_owner="lean-cn-law",
                allow_high_impact=False,
            )
        mock_rest_files.assert_called_once_with(amc.DEFAULT_REPO, 403)
        self.assertTrue(dec_hydrated.high_impact)
        self.assertEqual(dec_hydrated.action, "HOLD_HIGH_IMPACT")

        # Live stacked child PR opened before merge -> aborts merge.
        pr_parent = _make_pr(number=301, head_owner="lean-cn-law", head_ref="feat/parent-live")
        stack_calls: list[int] = []
        with (
            patch.object(amc, "fetch_open_prs", return_value=[pr_parent]),
            patch.object(amc, "fetch_single_pr", return_value=pr_parent),
            patch.object(amc, "fetch_workflow_run_meta", return_value=_make_run_meta(pr_number=301)),
            patch.object(amc, "fetch_stacked_child_prs", return_value=[999]),
            patch.object(amc, "fetch_main_drift", return_value=ZERO_DRIFT),
            patch.object(amc, "execute_squash_merge", side_effect=lambda r, n, s: (stack_calls.append(n) or True, "ok")),
        ):
            rc = amc.main(["--apply", "--no-high-impact", "--max-merges", "5"])
        self.assertEqual(rc, 0)
        self.assertEqual(stack_calls, [])

        # Happy transient retry -> succeeds and writes merged_count=1 once.
        pr_ok = _make_pr(number=303, mergeable="MERGEABLE", merge_state="CLEAN")
        pr_unk = _make_pr(number=303, mergeable="UNKNOWN", merge_state="UNKNOWN")
        attempts: list[int] = []

        def flake_once(repo: str, number: int, sha: str) -> tuple[bool, str]:
            attempts.append(number)
            if len(attempts) == 1:
                return False, "GraphQL: Base branch was modified. Review and try the merge again."
            return True, "merged"

        with tempfile.TemporaryDirectory() as tmp:
            gh_out = Path(tmp) / "github_output.txt"
            with (
                patch.object(amc, "fetch_open_prs", return_value=[pr_unk]),
                patch.object(amc, "fetch_single_pr", side_effect=[pr_unk, pr_unk, pr_ok, pr_ok]),
                patch.object(amc, "fetch_workflow_run_meta", return_value=_make_run_meta(pr_number=303)),
                patch.object(amc, "fetch_stacked_child_prs", return_value=[]),
                patch.object(amc, "fetch_main_drift", return_value=ZERO_DRIFT),
                patch.object(amc, "execute_squash_merge", side_effect=flake_once),
                patch.object(amc.time, "sleep", return_value=None),
            ):
                rc = amc.main(["--apply", "--no-high-impact", "--max-merges", "5", "--github-output", str(gh_out)])
            self.assertEqual(rc, 0)
            self.assertEqual(attempts, [303, 303])
            self.assertEqual(gh_out.read_text(encoding="utf-8").splitlines(), ["merged_count=1"])

    def test_workflow_is_strictly_read_only_candidate_reporter(self) -> None:
        wf = (ROOT / ".github/workflows/converged-pr-automerge.yml").read_text(encoding="utf-8")
        self.assertNotIn("pull_request_target", wf)
        self.assertNotIn("pull_request:", wf)
        self.assertIn("schedule:", wf)
        self.assertIn("workflow_dispatch:", wf)
        self.assertIn("ref: main", wf)
        self.assertIn("persist-credentials: false", wf)
        self.assertIn("scripts/auto_merge_converged.py", wf)
        self.assertIn("--no-high-impact", wf)
        # Strictly read-only workflow: no write scopes, no --apply, no gh workflow run, no --delete-branch.
        self.assertNotIn(": write", wf)
        self.assertNotIn("--apply", wf)
        self.assertNotIn("gh workflow run", wf)
        self.assertNotIn("--delete-branch", wf)


if __name__ == "__main__":
    unittest.main()
