import unittest

from scripts.verification.embedded_article_tests import END, START, extract_embedded_tests


class EmbeddedArticleTests(unittest.TestCase):
    def test_preserves_payload_and_line_number(self):
        contents = "def lemma := 1\n\n" + START + "\n/- nested comment -/\n#guard true\n" + END + "\n"
        self.assertEqual(extract_embedded_tests(contents), "\n\n\n/- nested comment -/\n#guard true\n")

    def test_rejects_missing_duplicate_empty_or_nonterminal_blocks(self):
        good = START + "\n#guard true\n" + END + "\n"
        for source in ("#guard true\n", good + good, START + "\n \n" + END, good + "def other := 2"):
            with self.subTest(source=source), self.assertRaises(ValueError):
                extract_embedded_tests(source)


    def test_comment_only_is_not_a_suite(self):
        body = "-- an empty suite\n/- outer\n/- inner -/\n-/\n"
        with self.assertRaisesRegex(ValueError, "empty"):
            extract_embedded_tests(f"{START}\n{body}{END}\n")
