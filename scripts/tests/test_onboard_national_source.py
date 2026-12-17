"""Tests for `scripts/onboard_national_source.py` and live `corpus/national/` integrity."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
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


if __name__ == "__main__":
    unittest.main()
