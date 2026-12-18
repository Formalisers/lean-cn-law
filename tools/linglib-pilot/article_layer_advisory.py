"""Find or refresh display-only original-text labels in formalized_article commands."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TAG = "-- AI 层级原文："


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path, nargs="*", help="default: all tracked Lean sources")
    parser.add_argument("--fix", action="store_true", help="refresh generated comments only")
    args = parser.parse_args()
    paths = args.paths or [
        ROOT / os.fsdecode(p) for p in
        subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"], cwd=ROOT).split(b"\0")
        if p
    ]
    candidates = {}
    for path in paths:
        lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
        if any("formalized_article" in line for line in lines):
            candidates[str(path.resolve())] = lines
    if not candidates:
        print("Reviewed 0 formalized_article commands (non-blocking).")
        return
    with tempfile.TemporaryDirectory() as directory:
        manifest = Path(directory) / "files.txt"
        manifest.write_text("\n".join(candidates), encoding="utf-8")
        data = subprocess.check_output(
            ["lake", "env", "lean", str(HERE / "PrintArticleLayers.lean")],
            cwd=ROOT, text=True, env={**os.environ, "CNLAW_ARTICLE_LAYER_INPUT": str(manifest)})
    articles = labels = 0
    for file, commands in json.loads(data).items():
        source = Path(file)
        label = source.relative_to(ROOT) if source.is_relative_to(ROOT) else source
        lines = candidates[file]
        existing, wanted = set(), {}
        for command in commands:
            articles += 1
            existing.update(i for i in range(command["start"] - 1, command["end"])
                            if lines[i].lstrip().startswith(TAG))
            for row in command["layers"]:
                i = row["line"] - 1
                quote = row["quotation"]
                if not quote or i in wanted:
                    print(f"ADVISORY {label}:{i + 1}: 无法生成唯一、非空的层级原文标注")
                    continue
                ws = re.match(r"[ \t]*", lines[i]).group()
                wanted[i] = f'{ws}{TAG}{row["role"]}｜{quote}\n'
        for i, expected in sorted(wanted.items()):
            if lines[i - 1] != expected:
                print(f"ADVISORY {label}:{i + 1}: "
                      f"原文标注缺失或过时：{expected.strip()[len(TAG):]}")
        for i in sorted(existing - {i - 1 for i in wanted}):
            print(f"ADVISORY {label}:{i + 1}: 孤立的层级原文标注：只标句子和短语，词叶不需此注释")
        labels += len(wanted)
        if args.fix and wanted:
            # Keep prose outside macro commands, including the first sentence's label.
            generated = existing | {i - 1 for i in wanted if lines[i - 1].lstrip().startswith(TAG)}
            output = []
            for i, line in enumerate(lines):
                if i in wanted:
                    output.append(wanted[i])
                if i not in generated:
                    output.append(line)
            source.write_text("".join(output), encoding="utf-8")
    print(f"Reviewed {labels} sentence and phrase labels in {articles} "
          "formalized_article commands (non-blocking).")


if __name__ == "__main__":
    main()
