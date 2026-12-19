"""Tests for `scripts/onboard_national_source.py` and live `corpus/national/` integrity."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
import urllib.parse

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import norm_verify_registrations as nvr
import onboard_national_source as ons
import statute_catalog


def _make_synthetic_repo(
    tmp_root: Path,
    *,
    numbered_articles: dict[str, bytes],
    readme_bytes: bytes = b"# \xe4\xb8\xad\xe5\x8d\x8e\xe4\xba\xba\xe6\xb0\x91\xe5\x85\xb1\xe5\x92\x8c\xe5\x9b\xbd\xe6\xb5\x8b\xe8\xaf\x95\xe6\xb3\x95\n",
    decision_body: bytes | None = None,
) -> tuple[str, str]:
    """Create a hermetic synthetic repository root with numbered & unnumbered national skeletons."""
    law_id = "cn_05_099"
    dec_id = "cn_02_099"

    pins = {name: hashlib.sha256(data).hexdigest() for name, data in sorted(numbered_articles.items())}
    body_sha = statute_catalog.instrument_body_digest(sorted(pins.items()))
    assert body_sha is not None

    s_dir = tmp_root / "CnLawNational/S/Economic"
    n_dir = tmp_root / "CnLawNational/N/Economic"
    s_dir.mkdir(parents=True)
    n_dir.mkdir(parents=True)
    (n_dir / "S099.lean").write_text("-- stub N module\n", encoding="utf-8")

    # Art 1 has 1 para, no items; Art 2 has 1 para with 2 items [[1, 1], [1, 2]]
    (s_dir / "S099.lean").write_text(
        "\n".join([
            "namespace CnLawNational.S.Economic.S099",
            'def s_1 : Sec := ⟨"cn_05_099#art1", "cn_05_099", 1, .inForce, [("1", .inForce)], [], "法律/测试法/第001条.md", 1, 0, []⟩',
            'def s_2 : Sec := ⟨"cn_05_099#art2", "cn_05_099", 2, .inForce, [("1", .inForce)], [], "法律/测试法/第002条.md", 1, 0, [[1, 1], [1, 2]]⟩',
            "end CnLawNational.S.Economic.S099",
            "",
        ]),
        encoding="utf-8",
    )

    statutes = [
        {
            "law_id": law_id,
            "module": "CnLawNational.S.Economic.S099",
            "department": "经济法",
            "department_en": "Economic",
            "serial": 99,
            "title_zh": "中华人民共和国测试法",
            "short_title": "测试法",
            "mirror_path": "法律/测试法",
            "sha256": body_sha,
            "effective_date": "2024-01-01",
            "article_count": 2,
            "paragraph_count": 2,
            "sharded_parts": 0,
            "is_unnumbered_body": False,
        }
    ]
    instruments = [
        {
            "path": "法律/测试法",
            "title": "中华人民共和国测试法",
            "effective": "2024-01-01",
            "articles": 2,
            "state": "text",
            "sha256": body_sha,
        }
    ]

    if decision_body is not None:
        dec_sha = hashlib.sha256(decision_body).hexdigest()
        cs_dir = tmp_root / "CnLawNational/S/Constitutional"
        cn_dir = tmp_root / "CnLawNational/N/Constitutional"
        cs_dir.mkdir(parents=True)
        cn_dir.mkdir(parents=True)
        (cn_dir / "S099.lean").write_text("-- stub N module\n", encoding="utf-8")
        (cs_dir / "S099.lean").write_text(
            "\n".join([
                "namespace CnLawNational.S.Constitutional.S099",
                'def s_body : Sec := ⟨"cn_02_099#body", "cn_02_099", 0, .inForce, [("1", .inForce), ("2", .inForce)], [], "决定/2024/测试决定.md", 1, 0, []⟩',
                "end CnLawNational.S.Constitutional.S099",
                "",
            ]),
            encoding="utf-8",
        )
        statutes.append({
            "law_id": dec_id,
            "module": "CnLawNational.S.Constitutional.S099",
            "department": "宪法相关法",
            "department_en": "Constitutional",
            "serial": 99,
            "title_zh": "关于测试事项的决定",
            "short_title": "测试决定",
            "mirror_path": "决定/2024/测试决定.md",
            "sha256": dec_sha,
            "effective_date": "2024-05-01",
            "article_count": 1,
            "paragraph_count": 2,
            "sharded_parts": 0,
            "is_unnumbered_body": True,
        })
        instruments.append({
            "path": "决定/2024/测试决定.md",
            "title": "关于测试事项的决定",
            "effective": "2024-05-01",
            "articles": 0,
            "state": "text",
            "sha256": dec_sha,
        })

    (tmp_root / "reports").mkdir(parents=True)
    (tmp_root / "reports/national_300_skeleton_index.json").write_text(
        json.dumps(
            {
                "pinned_mirror_commit": ons.COMMIT,
                "totals": {"live_statutes": len(statutes)},
                "statutes": statutes,
            },
            ensure_ascii=False,
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    (tmp_root / "corpus/catalog").mkdir(parents=True)
    mirror_bytes = (
        json.dumps({"commit": ons.COMMIT, "instruments": instruments}, ensure_ascii=False, indent=2) + "\n"
    ).encode("utf-8")
    (tmp_root / "corpus/catalog/mirror_8cfb75c.json").write_bytes(mirror_bytes)
    (tmp_root / "corpus/catalog/sources.json").write_text(
        json.dumps(
            {"sha256": {"mirror_8cfb75c.json": hashlib.sha256(mirror_bytes).hexdigest()}},
            ensure_ascii=False,
            indent=2,
        ) + "\n",
        encoding="utf-8",
    )

    (tmp_root / "scripts").mkdir(parents=True)
    (tmp_root / "scripts/norm_verify_registrations.json").write_text(
        '{"sources": [], "groups": []}\n',
        encoding="utf-8",
    )
    return law_id, dec_id


class OnboardNationalSourceTests(unittest.TestCase):
    def test_live_repo_corpus_national_integrity(self) -> None:
        """Scan `ROOT / 'corpus/national'` (when present) for full SHA-256 & structural parity (#23 Item 5)."""
        checked = ons.verify_corpus_national_tree(ROOT)
        self.assertGreaterEqual(checked, 0)
        self.assertEqual(ons.main(["--verify-existing", "--root", str(ROOT)]), 0)
        self.assertEqual(ons.main(["--check", "--root", str(ROOT)]), 0)

    def test_onboard_numbered_and_unnumbered_via_input_and_fetch_pinned(self) -> None:
        art1 = "# 第一条\n\n为了测试规范核验，制定本法。\n".encode("utf-8")
        art2 = (
            "# 第二条\n\n适用范围包括：\n"
            "（一）第一项情形；\n"
            "（二）第二项情形。\n"
        ).encode("utf-8")
        readme = "# 中华人民共和国测试法\n\n- 2024-01-01 施行\n".encode("utf-8")
        dec_body = "一、决定第一段内容。\n\n二、决定第二段内容。\n".encode("utf-8")
        dec_yaml = (
            '---\ntitle: "关于测试事项的决定"\nin_force: "2024-05-01"\nstatus: "现行有效"\n---\n'.encode("utf-8")
            + dec_body
        )

        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp) / "repo"
            law_id, dec_id = _make_synthetic_repo(
                tmp_root,
                numbered_articles={"第001条.md": art1, "第002条.md": art2},
                readme_bytes=readme,
                decision_body=dec_body,
            )

            # 1. Mocked offline `--fetch-pinned` with local cache directory
            remote_blobs = {
                f"{ons.RAW_BASE_URL}/" + "/".join(urllib.parse.quote(p, safe="") for p in rel.split("/")): data
                for rel, data in {
                    "法律/测试法/README.md": readme,
                    "法律/测试法/第001条.md": art1,
                    "法律/测试法/第002条.md": art2,
                    "决定/2024/测试决定.md": dec_yaml,
                }.items()
            }

            def mock_fetcher(url: str) -> bytes:
                if url not in remote_blobs:
                    raise FileNotFoundError(url)
                return remote_blobs[url]

            cache_dir = Path(tmp) / "cache"
            res_law = ons.onboard_statute(
                law_id,
                root=tmp_root,
                fetch_pinned=True,
                fetcher=mock_fetcher,
                cache_dir=cache_dir,
                edition="2023-12-29",
                source_url="https://flk.npc.gov.cn/detail?id=test",
            )
            self.assertEqual(res_law["status"], "onboarded")
            self.assertEqual(res_law["articles"], 2)

            # Omitted `--edition` without pinned edition anchor must fail closed (never infer from effective_date! #62 Item 6)
            with self.assertRaisesRegex(ValueError, "edition is never inferred from effective_date"):
                ons.onboard_statute(
                    dec_id,
                    root=tmp_root,
                    fetch_pinned=True,
                    fetcher=mock_fetcher,
                    cache_dir=cache_dir,
                )

            res_dec = ons.onboard_statute(
                dec_id,
                root=tmp_root,
                fetch_pinned=True,
                fetcher=mock_fetcher,
                cache_dir=cache_dir,
                edition="2024-04-26",
            )
            self.assertEqual(res_dec["status"], "onboarded")
            self.assertEqual(res_dec["articles"], 1)

            # Verify tree integrity check passes on both onboarded laws
            self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 2)

            # Updating a mutable manifest must not re-pin an unnumbered decision.
            dec_dir = tmp_root / "corpus/national" / dec_id
            decision = dec_dir / f"{dec_id}.md"
            manifest = dec_dir / "source.json"
            original, original_manifest = decision.read_bytes(), manifest.read_bytes()
            changed = original.replace("第一段".encode(), "改写段".encode())
            self.assertNotEqual(original, changed)
            decision.write_bytes(changed)
            rows = json.loads(original_manifest)
            rows[0]["body_sha256"] = hashlib.sha256(changed).hexdigest()
            manifest.write_text(json.dumps(rows), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "decision body SHA-256"):
                ons.verify_corpus_national_tree(tmp_root)
            decision.write_bytes(original)
            manifest.write_bytes(original_manifest)
            self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 2)

            # Verify UTF-8 without BOM & LF line endings on written artifacts
            for written in (
                tmp_root / f"corpus/national/{law_id}/source.json",
                tmp_root / f"scripts/norm_verify_registrations/{law_id}.json",
                tmp_root / f"corpus/national/{dec_id}/source.json",
                tmp_root / f"corpus/national/{dec_id}/{dec_id}.md",
            ):
                raw = written.read_bytes()
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
                self.assertNotIn(b"\r", raw)

            # Re-running without `--force` skips already-complete statutes
            skipped = ons.onboard_statute(law_id, root=tmp_root, fetch_pinned=True, fetcher=mock_fetcher)
            self.assertEqual(skipped["status"], "skipped_already_complete")

            # Stray unpinned file in `corpus/national/<law_id>/articles/` must fail closed
            stray = tmp_root / f"corpus/national/{law_id}/articles/第999条.md"
            stray.write_text("# 第九百九十九条\n\n伪造条文。\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Unexpected corpus file"):
                ons.verify_corpus_national_tree(tmp_root)
            stray.unlink()

            # 1-byte tampering in an onboarded article file must fail closed
            art1_file = tmp_root / f"corpus/national/{law_id}/articles/第001条.md"
            orig_bytes = art1_file.read_bytes()
            art1_file.write_bytes(orig_bytes.replace("本法".encode("utf-8"), "本条".encode("utf-8")))
            with self.assertRaisesRegex(ValueError, "Checksum mismatch"):
                ons.verify_corpus_national_tree(tmp_root)
            art1_file.write_bytes(orig_bytes)
            self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 2)

    def test_fail_closed_digest_mismatch_git_commit_and_bad_url(self) -> None:
        art1 = "# 第一条\n\n正文。\n".encode("utf-8")
        art2 = "# 第二条\n\n范围：\n（一）甲；\n（二）乙。\n".encode("utf-8")

        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp) / "repo"
            law_id, _ = _make_synthetic_repo(
                tmp_root,
                numbered_articles={"第001条.md": art1, "第002条.md": art2},
            )

            # 1. Non-https `--source-url` must fail closed
            input_dir = Path(tmp) / "input"
            input_dir.mkdir()
            (input_dir / "第001条.md").write_bytes(art1)
            (input_dir / "第002条.md").write_bytes(art2)
            with self.assertRaisesRegex(ValueError, "https://"):
                ons.onboard_statute(
                    law_id,
                    root=tmp_root,
                    input_path=input_dir,
                    edition="2023-12-29",
                    source_url="http://insecure.example.com",
                )

            # 2. Tampered input bytes must fail `instrument_body_digest` before writing anything
            tampered_dir = Path(tmp) / "tampered"
            tampered_dir.mkdir()
            (tampered_dir / "第001条.md").write_bytes("# 第一条\n\n篡改。\n".encode("utf-8"))
            (tampered_dir / "第002条.md").write_bytes(art2)
            with self.assertRaisesRegex(ValueError, "instrument_body_digest mismatch"):
                ons.onboard_statute(law_id, root=tmp_root, input_path=tampered_dir, edition="2023-12-29")
            self.assertFalse((tmp_root / f"corpus/national/{law_id}/source.json").exists())

            # 3. Unpinned Git mirror commit must fail closed
            fake_mirror = Path(tmp) / "git_mirror"
            fake_mirror.mkdir()
            subprocess.run(["git", "-C", str(fake_mirror), "init"], check=True, capture_output=True)
            (fake_mirror / "README.md").write_text("stub\n", encoding="utf-8")
            subprocess.run(["git", "-C", str(fake_mirror), "add", "README.md"], check=True, capture_output=True)
            subprocess.run(
                [
                    "git",
                    "-C",
                    str(fake_mirror),
                    "-c",
                    "user.name=Test",
                    "-c",
                    "user.email=test@example.com",
                    "commit",
                    "-m",
                    "unpinned",
                ],
                check=True,
                capture_output=True,
            )
            with self.assertRaisesRegex(ValueError, f"Expected china-law commit {ons.COMMIT}"):
                ons.onboard_statute(law_id, root=tmp_root, mirror=fake_mirror, edition="2023-12-29")

            # 4. Official errata override requires --input, official PRC *.gov.cn https URL, --edition,
            # and strict paragraph_count + child_paths parity (#62 Item 7)
            with self.assertRaisesRegex(ValueError, "official PRC https://\\*\\.gov\\.cn"):
                ons.onboard_statute(
                    law_id,
                    root=tmp_root,
                    input_path=tampered_dir,
                    edition="2023-12-29",
                    source_url="https://example.com/fake-official",
                    official_override=True,
                )
            extra_para_dir = Path(tmp) / "extra_para"
            extra_para_dir.mkdir()
            (extra_para_dir / "第001条.md").write_bytes("# 第一条\n\n第一款。\n\n新增第二款破坏结构。\n".encode("utf-8"))
            (extra_para_dir / "第002条.md").write_bytes(art2)
            with self.assertRaisesRegex(ValueError, "paragraph count mismatch"):
                ons.onboard_statute(
                    law_id,
                    root=tmp_root,
                    input_path=extra_para_dir,
                    edition="2023-12-29",
                    source_url="https://flk.npc.gov.cn/detail?id=official-errata",
                    official_override=True,
                )
            override_res = ons.onboard_statute(
                law_id,
                root=tmp_root,
                input_path=tampered_dir,
                edition="2023-12-29",
                source_url="https://flk.npc.gov.cn/detail?id=official-errata",
                official_override=True,
            )
            self.assertEqual(override_res["status"], "onboarded")
            self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 1)

            manifest = tmp_root / "corpus/national" / law_id / "source.json"
            original = manifest.read_bytes()
            for invalid in ("false", "true", 1, None):
                with self.subTest(override=invalid):
                    rows = json.loads(original)
                    rows[0]["official_override"] = invalid
                    manifest.write_text(json.dumps(rows), encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, "official_override"):
                        ons.verify_corpus_national_tree(tmp_root)
            manifest.write_bytes(original)
            self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 1)

            # 5. Valid `--input --force` onboarding succeeds cleanly
            rc = ons.main(["--law", law_id, "--input", str(input_dir), "--edition", "2023-12-29", "--force", "--root", str(tmp_root)])
            self.assertEqual(rc, 0)
            self.assertTrue((tmp_root / f"corpus/national/{law_id}/source.json").is_file())
            self.assertTrue((tmp_root / f"scripts/norm_verify_registrations/{law_id}.json").is_file())

    def test_empty_target_dir_and_idempotent_reonboarding_preserve_shard_fields(self) -> None:
        art1 = "# 第一条\n\n为了测试空目录与幂等重入，制定本法。\n".encode("utf-8")
        art2 = "# 第二条\n\n适用情形：\n（一）情形甲；\n（二）情形乙。\n".encode("utf-8")
        readme = "# 中华人民共和国测试法\n".encode("utf-8")

        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp) / "repo"
            law_id, _ = _make_synthetic_repo(
                tmp_root,
                numbered_articles={"第001条.md": art1, "第002条.md": art2},
                readme_bytes=readme,
            )
            input_dir = Path(tmp) / "input"
            input_dir.mkdir()
            (input_dir / "README.md").write_bytes(readme)
            (input_dir / "第001条.md").write_bytes(art1)
            (input_dir / "第002条.md").write_bytes(art2)

            # Pre-existing empty `corpus/national/<law_id>/articles` directory must succeed cleanly.
            empty_articles_dir = tmp_root / f"corpus/national/{law_id}/articles"
            empty_articles_dir.mkdir(parents=True)

            dry_res = ons.onboard_statute(
                law_id,
                root=tmp_root,
                input_path=input_dir,
                edition="2023-12-29",
                dry_run=True,
            )
            self.assertEqual(dry_res["status"], "verified_dry_run")
            self.assertEqual(list(empty_articles_dir.iterdir()), [])
            self.assertFalse((tmp_root / f"corpus/national/{law_id}/source.json").exists())
            self.assertFalse((tmp_root / f"scripts/norm_verify_registrations/{law_id}.json").exists())

            first_res = ons.onboard_statute(
                law_id,
                root=tmp_root,
                input_path=input_dir,
                edition="2023-12-29",
            )
            self.assertEqual(first_res["status"], "onboarded")
            self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 1)

            # Attach extra valid shard metadata and verify idempotent `--force` re-onboarding preserves it.
            shard_path = tmp_root / f"scripts/norm_verify_registrations/{law_id}.json"
            enriched_shard = json.loads(shard_path.read_text(encoding="utf-8"))
            enriched_shard["declaration"] = f"NormSemanticsPilot.custom_{law_id}"
            shard_path.write_bytes(ons._json_bytes(enriched_shard))

            tracked = [
                tmp_root / f"corpus/national/{law_id}/articles/README.md",
                tmp_root / f"corpus/national/{law_id}/articles/第001条.md",
                tmp_root / f"corpus/national/{law_id}/articles/第002条.md",
                tmp_root / f"corpus/national/{law_id}/source.json",
                shard_path,
            ]
            before_digests = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in tracked}

            second_res = ons.onboard_statute(
                law_id,
                root=tmp_root,
                input_path=input_dir,
                edition="2023-12-29",
                force=True,
            )
            self.assertEqual(second_res["status"], "onboarded")
            after_digests = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in tracked}
            self.assertEqual(before_digests, after_digests)
            self.assertEqual(
                json.loads(shard_path.read_text(encoding="utf-8"))["declaration"],
                f"NormSemanticsPilot.custom_{law_id}",
            )
            self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 1)

    def test_unregistered_notes_txt_rejected_before_write_on_initial_and_force_reonboard(self) -> None:
        art1 = "# 第一条\n\n未登记文件保护测试。\n".encode("utf-8")
        art2 = "# 第二条\n\n条款：\n（一）甲；\n（二）乙。\n".encode("utf-8")
        notes_bytes = "local working note that must never be unlinked\n".encode("utf-8")
        notes_sha = hashlib.sha256(notes_bytes).hexdigest()

        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp) / "repo"
            law_id, _ = _make_synthetic_repo(
                tmp_root,
                numbered_articles={"第001条.md": art1, "第002条.md": art2},
            )
            input_dir = Path(tmp) / "input"
            input_dir.mkdir()
            (input_dir / "第001条.md").write_bytes(art1)
            (input_dir / "第002条.md").write_bytes(art2)

            # 1. Initial onboarding with unregistered `notes.txt` inside target `articles/` must refuse before writing.
            articles_dir = tmp_root / f"corpus/national/{law_id}/articles"
            articles_dir.mkdir(parents=True)
            notes_path = articles_dir / "notes.txt"
            notes_path.write_bytes(notes_bytes)

            for dry in (True, False):
                with self.subTest(phase="initial", dry_run=dry):
                    with self.assertRaisesRegex(ValueError, r"unregistered file .*notes\.txt"):
                        ons.onboard_statute(
                            law_id,
                            root=tmp_root,
                            input_path=input_dir,
                            edition="2023-12-29",
                            dry_run=dry,
                        )
                    self.assertTrue(notes_path.is_file())
                    self.assertEqual(hashlib.sha256(notes_path.read_bytes()).hexdigest(), notes_sha)
                    self.assertEqual([p.name for p in articles_dir.iterdir()], ["notes.txt"])
                    self.assertFalse((tmp_root / f"corpus/national/{law_id}/source.json").exists())
                    self.assertFalse((tmp_root / f"scripts/norm_verify_registrations/{law_id}.json").exists())

            # Remove stray `notes.txt`; normal onboarding now succeeds.
            notes_path.unlink()
            res = ons.onboard_statute(law_id, root=tmp_root, input_path=input_dir, edition="2023-12-29")
            self.assertEqual(res["status"], "onboarded")

            # 2. `--force` re-onboarding/upgrade with unregistered `notes.txt` in `articles/` (or statute dir)
            # must also refuse before touching any existing file.
            amended_dir = Path(tmp) / "amended"
            amended_dir.mkdir()
            (amended_dir / "第001条.md").write_bytes("# 第一条\n\n官方勘误正文。\n".encode("utf-8"))
            (amended_dir / "第002条.md").write_bytes(art2)

            existing_files = [
                articles_dir / "第001条.md",
                articles_dir / "第002条.md",
                tmp_root / f"corpus/national/{law_id}/source.json",
                tmp_root / f"scripts/norm_verify_registrations/{law_id}.json",
            ]
            baseline_digests = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in existing_files}

            for stray_rel in ("articles/notes.txt", "notes.txt"):
                stray_path = tmp_root / f"corpus/national/{law_id}" / stray_rel
                stray_path.write_bytes(notes_bytes)
                try:
                    for dry in (True, False):
                        with self.subTest(phase="force_reonboard", stray=stray_rel, dry_run=dry):
                            with self.assertRaisesRegex(ValueError, r"unregistered file .*notes\.txt"):
                                ons.onboard_statute(
                                    law_id,
                                    root=tmp_root,
                                    input_path=amended_dir,
                                    edition="2024-06-01",
                                    source_url="https://flk.npc.gov.cn/detail?id=errata",
                                    official_override=True,
                                    dry_run=dry,
                                    force=True,
                                )
                            self.assertTrue(stray_path.is_file())
                            self.assertEqual(hashlib.sha256(stray_path.read_bytes()).hexdigest(), notes_sha)
                            self.assertEqual(
                                {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in existing_files},
                                baseline_digests,
                            )
                finally:
                    stray_path.unlink()

            self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 1)

    def test_version_replacement_removes_only_manifest_owned_obsolete_articles(self) -> None:
        art1_v1 = "# 第一条\n\n旧版第一条。\n".encode("utf-8")
        art2_v1 = "# 第二条\n\n范围：\n（一）甲；\n（二）乙。\n".encode("utf-8")
        art3_v1 = "# 第三条\n\n旧版第三条（新版合并删除）。\n".encode("utf-8")
        readme_v1 = "# 中华人民共和国测试法（2020版）\n".encode("utf-8")

        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp) / "repo"
            law_id, _ = _make_synthetic_repo(
                tmp_root,
                numbered_articles={"第001条.md": art1_v1, "第002条.md": art2_v1},
            )
            # Upgrade synthetic skeleton & catalog to 3 articles for v1 first.
            pins_v1 = {
                name: hashlib.sha256(data).hexdigest()
                for name, data in sorted(
                    {"第001条.md": art1_v1, "第002条.md": art2_v1, "第003条.md": art3_v1}.items()
                )
            }
            body_sha_v1 = statute_catalog.instrument_body_digest(sorted(pins_v1.items()))
            assert body_sha_v1 is not None
            s_file = tmp_root / "CnLawNational/S/Economic/S099.lean"
            s_v2_text = s_file.read_text(encoding="utf-8")
            s_v1_text = s_v2_text.replace(
                "end CnLawNational.S.Economic.S099",
                'def s_3 : Sec := ⟨"cn_05_099#art3", "cn_05_099", 3, .inForce, [("1", .inForce)], [], "法律/测试法/第003条.md", 1, 0, []⟩\nend CnLawNational.S.Economic.S099',
            )
            s_file.write_text(s_v1_text, encoding="utf-8")

            def _set_catalog(body_sha: str, art_count: int, effective: str) -> None:
                idx_path = tmp_root / "reports/national_300_skeleton_index.json"
                idx = json.loads(idx_path.read_text(encoding="utf-8"))
                idx["statutes"][0]["sha256"] = body_sha
                idx["statutes"][0]["article_count"] = art_count
                idx["statutes"][0]["paragraph_count"] = art_count
                idx["statutes"][0]["effective_date"] = effective
                idx_path.write_bytes(ons._json_bytes(idx))

                mirror_bytes = ons._json_bytes({
                    "commit": ons.COMMIT,
                    "instruments": [{
                        "path": "法律/测试法",
                        "title": "中华人民共和国测试法",
                        "effective": effective,
                        "articles": art_count,
                        "state": "text",
                        "sha256": body_sha,
                    }],
                })
                (tmp_root / "corpus/catalog/mirror_8cfb75c.json").write_bytes(mirror_bytes)
                (tmp_root / "corpus/catalog/sources.json").write_bytes(
                    ons._json_bytes({"sha256": {"mirror_8cfb75c.json": hashlib.sha256(mirror_bytes).hexdigest()}})
                )

            _set_catalog(body_sha_v1, 3, "2020-05-01")
            v1_dir = Path(tmp) / "v1_input"
            v1_dir.mkdir()
            (v1_dir / "README.md").write_bytes(readme_v1)
            (v1_dir / "第001条.md").write_bytes(art1_v1)
            (v1_dir / "第002条.md").write_bytes(art2_v1)
            (v1_dir / "第003条.md").write_bytes(art3_v1)

            res_v1 = ons.onboard_statute(law_id, root=tmp_root, input_path=v1_dir, edition="2020-01-01")
            self.assertEqual(res_v1["status"], "onboarded")
            self.assertEqual(res_v1["articles"], 3)
            articles_dir = tmp_root / f"corpus/national/{law_id}/articles"
            self.assertTrue((articles_dir / "第003条.md").is_file())
            self.assertTrue((articles_dir / "README.md").is_file())

            # Now move catalog & skeleton to v2 (2 articles, amended Art. 1, no Art. 3, no README.md).
            art1_v2 = "# 第一条\n\n新版修订第一条。\n".encode("utf-8")
            pins_v2 = {
                name: hashlib.sha256(data).hexdigest()
                for name, data in sorted({"第001条.md": art1_v2, "第002条.md": art2_v1}.items())
            }
            body_sha_v2 = statute_catalog.instrument_body_digest(sorted(pins_v2.items()))
            assert body_sha_v2 is not None
            s_file.write_text(s_v2_text, encoding="utf-8")
            _set_catalog(body_sha_v2, 2, "2024-05-01")

            v2_dir = Path(tmp) / "v2_input"
            v2_dir.mkdir()
            (v2_dir / "第001条.md").write_bytes(art1_v2)
            (v2_dir / "第002条.md").write_bytes(art2_v1)

            res_v2 = ons.onboard_statute(
                law_id,
                root=tmp_root,
                input_path=v2_dir,
                edition="2024-01-01",
                force=True,
            )
            self.assertEqual(res_v2["status"], "onboarded")
            self.assertEqual(res_v2["articles"], 2)
            self.assertEqual(res_v2["edition"], "2024-01-01")
            self.assertEqual(sorted(p.name for p in articles_dir.iterdir()), ["第001条.md", "第002条.md"])
            self.assertEqual((articles_dir / "第001条.md").read_bytes(), art1_v2)
            self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 1)
            reloaded = nvr.load_registrations(tmp_root / "scripts/norm_verify_registrations.json", root=tmp_root)
            loaded_src = next(s for s in reloaded["sources"] if s["law"] == law_id)
            self.assertEqual(loaded_src["edition"], "2024-01-01")
            self.assertEqual(len(nvr.complete_source_articles(loaded_src, root=tmp_root)), 2)

    def test_simulated_manifest_or_registry_write_failure_rolls_back_atomically(self) -> None:
        art1_v1 = "# 第一条\n\n稳定有效旧版第一条。\n".encode("utf-8")
        art2_v1 = "# 第二条\n\n范围：\n（一）甲；\n（二）乙。\n".encode("utf-8")
        readme_v1 = "# 中华人民共和国测试法（旧版说明）\n".encode("utf-8")
        art1_v2 = "# 第一条\n\n拟写入的新版第一条（写入中途失败应回滚）。\n".encode("utf-8")

        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp) / "repo"
            law_id, _ = _make_synthetic_repo(
                tmp_root,
                numbered_articles={"第001条.md": art1_v1, "第002条.md": art2_v1},
                readme_bytes=readme_v1,
            )
            v1_dir = Path(tmp) / "v1"
            v1_dir.mkdir()
            (v1_dir / "README.md").write_bytes(readme_v1)
            (v1_dir / "第001条.md").write_bytes(art1_v1)
            (v1_dir / "第002条.md").write_bytes(art2_v1)

            v2_dir = Path(tmp) / "v2"
            v2_dir.mkdir()
            # Omit README.md in v2 so live commit actually unlinks an existing manifest-owned file before failing!
            (v2_dir / "第001条.md").write_bytes(art1_v2)
            (v2_dir / "第002条.md").write_bytes(art2_v1)

            real_write_lf = ons._write_lf_bytes
            manifest_path = (tmp_root / f"corpus/national/{law_id}/source.json").resolve()
            shard_path = (tmp_root / f"scripts/norm_verify_registrations/{law_id}.json").resolve()
            base_reg_path = (tmp_root / "scripts/norm_verify_registrations.json").resolve()

            # 1. First-time onboarding failure on `source.json` or shard write leaves zero orphan dirs/files.
            base_reg_sha = hashlib.sha256(base_reg_path.read_bytes()).hexdigest()
            for fail_target, label in ((manifest_path, "initial_manifest"), (shard_path, "initial_shard")):
                def fail_initial(path: Path, data: bytes, *, _target: Path = fail_target) -> None:
                    if path.resolve() == _target:
                        raise OSError(f"simulated write failure on {_target.name}")
                    real_write_lf(path, data)

                with self.subTest(case=label):
                    with mock.patch.object(ons, "_write_lf_bytes", side_effect=fail_initial):
                        with self.assertRaisesRegex(OSError, "simulated write failure"):
                            ons.onboard_statute(law_id, root=tmp_root, input_path=v1_dir, edition="2023-12-29")
                    self.assertFalse((tmp_root / f"corpus/national/{law_id}").exists())
                    self.assertFalse(shard_path.exists())
                    self.assertEqual(hashlib.sha256(base_reg_path.read_bytes()).hexdigest(), base_reg_sha)
                    self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 0)

            # 2. Onboard valid v1 cleanly and record SHA-256 digests of articles, source.json, and shard registry.
            res_v1 = ons.onboard_statute(law_id, root=tmp_root, input_path=v1_dir, edition="2023-12-29")
            self.assertEqual(res_v1["status"], "onboarded")

            v1_paths = [
                tmp_root / f"corpus/national/{law_id}/articles/README.md",
                tmp_root / f"corpus/national/{law_id}/articles/第001条.md",
                tmp_root / f"corpus/national/{law_id}/articles/第002条.md",
                manifest_path,
                shard_path,
                base_reg_path,
            ]
            v1_digests = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in v1_paths}

            # 3. Simulate mid-commit failure on `source.json` write AND on shard registry write during v1 -> v2 swap.
            for fail_target, label in ((manifest_path, "upgrade_manifest"), (shard_path, "upgrade_shard")):
                observed_mid_commit_mutation = False

                def fail_upgrade(path: Path, data: bytes, *, _target: Path = fail_target) -> None:
                    nonlocal observed_mid_commit_mutation
                    if path.resolve() == _target:
                        # Confirm live articles were already mutated (Art. 1 updated & README.md unlinked)
                        # before the simulated failure fires, proving rollback genuinely restores them.
                        live_art1 = tmp_root / f"corpus/national/{law_id}/articles/第001条.md"
                        live_readme = tmp_root / f"corpus/national/{law_id}/articles/README.md"
                        if live_art1.read_bytes() == art1_v2 and not live_readme.exists():
                            observed_mid_commit_mutation = True
                        raise OSError(f"simulated write failure on {_target.name}")
                    real_write_lf(path, data)

                with self.subTest(case=label):
                    with mock.patch.object(ons, "_write_lf_bytes", side_effect=fail_upgrade):
                        with self.assertRaisesRegex(OSError, "simulated write failure"):
                            ons.onboard_statute(
                                law_id,
                                root=tmp_root,
                                input_path=v2_dir,
                                edition="2024-06-01",
                                source_url="https://flk.npc.gov.cn/detail?id=v2",
                                official_override=True,
                                force=True,
                            )
                    self.assertTrue(observed_mid_commit_mutation)
                    for p in v1_paths:
                        self.assertTrue(p.is_file(), f"Missing restored file: {p}")
                    self.assertEqual(
                        {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in v1_paths},
                        v1_digests,
                    )
                    self.assertEqual(list(tmp_root.rglob("*.tmp")), [])
                    self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 1)
                    reloaded = nvr.load_registrations(base_reg_path, root=tmp_root)
                    loaded_src = next(s for s in reloaded["sources"] if s["law"] == law_id)
                    self.assertEqual(loaded_src["edition"], "2023-12-29")
                    loaded_arts = nvr.complete_source_articles(loaded_src, root=tmp_root)
                    self.assertEqual(len(loaded_arts), 2)
                    self.assertIn("稳定有效旧版第一条", loaded_arts[0].paragraphs[0].text)

            # 4. Also verify base-registry (`scripts/norm_verify_registrations.json`) write failure rollback.
            shard_bytes_backup = shard_path.read_bytes()
            reloaded_for_base = nvr.load_registrations(base_reg_path, root=tmp_root)
            shard_path.unlink()
            base_reg_with_law = ons._json_bytes(reloaded_for_base)
            base_reg_path.write_bytes(base_reg_with_law)
            base_v1_digests = {
                p: hashlib.sha256(p.read_bytes()).hexdigest()
                for p in v1_paths
                if p != shard_path
            }

            def fail_base_reg(path: Path, data: bytes) -> None:
                if path.resolve() == base_reg_path:
                    raise OSError("simulated base registrations write failure")
                real_write_lf(path, data)

            try:
                with mock.patch.object(ons, "_write_lf_bytes", side_effect=fail_base_reg):
                    with self.assertRaisesRegex(OSError, "simulated base registrations write failure"):
                        ons.onboard_statute(
                            law_id,
                            root=tmp_root,
                            input_path=v2_dir,
                            edition="2024-06-01",
                            source_url="https://flk.npc.gov.cn/detail?id=v2",
                            official_override=True,
                            force=True,
                        )
                self.assertFalse(shard_path.exists())
                self.assertEqual(
                    {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in base_v1_digests},
                    base_v1_digests,
                )
                self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 1)
                reloaded_after = nvr.load_registrations(base_reg_path, root=tmp_root)
                loaded_base_src = next(s for s in reloaded_after["sources"] if s["law"] == law_id)
                self.assertEqual(loaded_base_src["edition"], "2023-12-29")
                self.assertEqual(len(nvr.complete_source_articles(loaded_base_src, root=tmp_root)), 2)
            finally:
                base_reg_path.write_text('{"sources": [], "groups": []}\n', encoding="utf-8")
                shard_path.write_bytes(shard_bytes_backup)

    def test_unnumbered_decision_unknown_file_rejection_and_os_replace_rollback(self) -> None:
        art1 = "# 第一条\n\n正文。\n".encode("utf-8")
        art2 = "# 第二条\n\n范围：\n（一）甲；\n（二）乙。\n".encode("utf-8")
        dec_body = "一、决定第一段。\n\n二、决定第二段。\n".encode("utf-8")
        notes_bytes = "unregistered decision note\n".encode("utf-8")

        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp) / "repo"
            _, dec_id = _make_synthetic_repo(
                tmp_root,
                numbered_articles={"第001条.md": art1, "第002条.md": art2},
                decision_body=dec_body,
            )
            dec_input = Path(tmp) / "dec.md"
            dec_input.write_bytes(dec_body)

            dec_dir = tmp_root / f"corpus/national/{dec_id}"
            dec_dir.mkdir(parents=True)
            notes_path = dec_dir / "notes.txt"
            notes_path.write_bytes(notes_bytes)

            with self.assertRaisesRegex(ValueError, r"unregistered file .*notes\.txt"):
                ons.onboard_statute(dec_id, root=tmp_root, input_path=dec_input, edition="2024-04-26")
            self.assertEqual(notes_path.read_bytes(), notes_bytes)
            self.assertFalse((dec_dir / "source.json").exists())

            notes_path.unlink()
            res = ons.onboard_statute(dec_id, root=tmp_root, input_path=dec_input, edition="2024-04-26")
            self.assertEqual(res["status"], "onboarded")

            dec_paths = [
                dec_dir / f"{dec_id}.md",
                dec_dir / "source.json",
                tmp_root / f"scripts/norm_verify_registrations/{dec_id}.json",
            ]
            before_digests = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in dec_paths}

            real_replace = ons.os.replace
            shard_target = (tmp_root / f"scripts/norm_verify_registrations/{dec_id}.json").resolve()

            def fail_replace_on_shard(src: str | Path, dst: str | Path) -> None:
                if Path(dst).resolve() == shard_target:
                    raise OSError("simulated os.replace failure on decision shard")
                real_replace(src, dst)

            with mock.patch.object(ons.os, "replace", side_effect=fail_replace_on_shard):
                with self.assertRaisesRegex(OSError, "simulated os.replace failure"):
                    ons.onboard_statute(
                        dec_id,
                        root=tmp_root,
                        input_path=dec_input,
                        edition="2024-05-01",
                        force=True,
                    )
            self.assertEqual(
                {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in dec_paths},
                before_digests,
            )
            self.assertEqual(list(tmp_root.rglob("*.tmp")), [])
            self.assertEqual(ons.verify_corpus_national_tree(tmp_root), 1)

    def test_registry_write_targets_disjoint_shard_for_new_law_and_base_table_for_legacy_entry(self) -> None:
        art1 = "# 第一条\n\n为了核验新法分片写入与存量基础注册表写回边界，制定本法。\n".encode("utf-8")
        art2 = "# 第二条\n\n适用情形：\n（一）情形甲；\n（二）情形乙。\n".encode("utf-8")

        with tempfile.TemporaryDirectory() as tmp:
            # Case A: Statute absent from base `scripts/norm_verify_registrations.json` writes only disjoint shard.
            repo_new = Path(tmp) / "repo_new"
            law_id, _ = _make_synthetic_repo(
                repo_new,
                numbered_articles={"第001条.md": art1, "第002条.md": art2},
            )
            input_dir = Path(tmp) / "input"
            input_dir.mkdir()
            (input_dir / "第001条.md").write_bytes(art1)
            (input_dir / "第002条.md").write_bytes(art2)

            # Missing required source flag (`--fetch-pinned`/`--mirror-dir`/`--input`) must exit 2.
            import contextlib
            import io
            err_buf = io.StringIO()
            with contextlib.redirect_stderr(err_buf), self.assertRaises(SystemExit) as missing_src_cm:
                ons.main(["--law", law_id, "--root", str(repo_new)])
            self.assertEqual(missing_src_cm.exception.code, 2)
            self.assertIn("--fetch-pinned", err_buf.getvalue())

            base_new_path = repo_new / "scripts/norm_verify_registrations.json"
            base_new_before = base_new_path.read_bytes()
            res_new = ons.onboard_statute(law_id, root=repo_new, input_path=input_dir, edition="2023-12-29")
            self.assertEqual(res_new["status"], "onboarded")
            self.assertEqual(base_new_path.read_bytes(), base_new_before)
            self.assertTrue((repo_new / f"corpus/national/{law_id}/articles/第001条.md").is_file())
            self.assertTrue((repo_new / f"corpus/national/{law_id}/articles/第002条.md").is_file())
            self.assertTrue((repo_new / f"corpus/national/{law_id}/source.json").is_file())
            self.assertTrue((repo_new / f"scripts/norm_verify_registrations/{law_id}.json").is_file())

            # Case B: Legacy statute pre-registered in `scripts/norm_verify_registrations.json` without `complete_text`
            # updates `complete_text` in place in the base table without creating a duplicate shard.
            repo_legacy = Path(tmp) / "repo_legacy"
            legacy_law_id, _ = _make_synthetic_repo(
                repo_legacy,
                numbered_articles={"第001条.md": art1, "第002条.md": art2},
            )
            statute_meta = json.loads(
                (repo_legacy / "reports/national_300_skeleton_index.json").read_text(encoding="utf-8")
            )["statutes"][0]
            base_legacy_path = repo_legacy / "scripts/norm_verify_registrations.json"
            base_legacy_path.write_bytes(
                ons._json_bytes(
                    {
                        "sources": [
                            {
                                "declaration": "NormSemanticsPilot.legacyOrganic",
                                "owner": "CnLaw.Generated.Economic.NormVerify",
                                "law": legacy_law_id,
                                "edition": "2023-12-29",
                                "effective": statute_meta["effective_date"],
                                "items": "CnLawNational.N.Economic.S099.items",
                                "statute": "CnLawNational.S.Economic.S099.statute",
                                "fingerprint": "CnLawNational.S.Economic.S099.sha256",
                                "sha256": statute_meta["sha256"],
                            }
                        ],
                        "groups": [],
                    }
                )
            )
            res_legacy = ons.onboard_statute(legacy_law_id, root=repo_legacy, input_path=input_dir)
            self.assertEqual(res_legacy["status"], "onboarded")
            self.assertFalse((repo_legacy / f"scripts/norm_verify_registrations/{legacy_law_id}.json").exists())
            self.assertTrue((repo_legacy / f"corpus/national/{legacy_law_id}/articles/第001条.md").is_file())
            self.assertTrue((repo_legacy / f"corpus/national/{legacy_law_id}/source.json").is_file())
            updated_base = json.loads(base_legacy_path.read_text(encoding="utf-8"))
            self.assertEqual(
                updated_base["sources"][0]["complete_text"],
                {"manifest": f"corpus/national/{legacy_law_id}/source.json", "file": "articles"},
            )
            self.assertEqual(updated_base["sources"][0]["declaration"], "NormSemanticsPilot.legacyOrganic")
            self.assertEqual(ons.verify_corpus_national_tree(repo_legacy), 1)
            reloaded_legacy = nvr.load_registrations(base_legacy_path, root=repo_legacy)
            self.assertEqual(len(reloaded_legacy["sources"]), 1)
            self.assertEqual(
                len(nvr.complete_source_articles(reloaded_legacy["sources"][0], root=repo_legacy)),
                2,
            )


if __name__ == "__main__":
    unittest.main()
