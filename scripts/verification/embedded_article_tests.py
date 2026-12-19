"""Read a test-only Lean block stored at the end of an article source."""

from pathlib import Path
import sys

START = "/- CNLAW-EMBEDDED-TESTS"
END = "CNLAW-END-TESTS -/"


def extract_embedded_tests(source: str) -> str:
    """Return the sole EOF block, retaining the article's original line numbers."""
    lines = source.splitlines(keepends=True)
    starts = [i for i, line in enumerate(lines) if line.rstrip("\r\n") == START]
    ends = [i for i, line in enumerate(lines) if line.rstrip("\r\n") == END]
    if len(starts) != 1 or len(ends) != 1:
        raise ValueError("expected exactly one embedded test block")
    first, last = starts[0], ends[0]
    if last <= first + 1 or any(line.strip() for line in lines[last + 1:]):
        raise ValueError("embedded tests must be nonempty and at the end of the file")
    body = "".join(lines[first + 1:last])
    if not body.strip():
        raise ValueError("embedded test block is empty")
    return "\n" * (first + 1) + body


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: embedded_article_tests.py ARTICLE.lean")
    sys.stdout.buffer.write(extract_embedded_tests(
        Path(sys.argv[1]).read_text(encoding="utf-8")).encode("utf-8"))
