"""Render selected exact paragraph evidence from the pinned Constitution corpus."""
import argparse
import json
from collections import defaultdict
from pathlib import Path

from reconstruct import article_evidence

OUTPUT = Path(__file__).resolve().parents[2] / "CnLaw/Generated/Constitution/RetainedParagraphs.lean"


def render(addresses):
    """Keep one quotation per distinct body; all matching edition keys are explicit."""
    blocks = []
    for article, paragraph in sorted(set(addresses)):
        if paragraph <= 0:
            raise ValueError("paragraph must be positive")
        grouped = defaultdict(list)
        for row in article_evidence(article)["editions"]:
            paragraphs = row["paragraphs"] or []
            if len(paragraphs) < paragraph:
                raise ValueError(f"article {article}, paragraph {paragraph} absent in {row['edition']}")
            grouped[paragraphs[paragraph - 1]].append(row["edition"])
        for text, editions in grouped.items():
            keys = json.dumps(editions, ensure_ascii=False)
            quotation = json.dumps(text, ensure_ascii=False)
            segments = text.split("。")
            plain = (segments[-1] == "" and all(segments[:-1]) and
                     not any(token in text for token in ("！", "？", "“", "”", "「", "」")))
            sentences = json.dumps([body + "。" for body in segments[:-1]] if plain else [],
                                   ensure_ascii=False)
            blocks.append(f"  ({article}, {paragraph}, {keys}, {quotation}, {sentences})")
    body = ",\n".join(blocks)
    return f'''-- Generated from manifest-checked fixed texts and amendments.
import CnLaw.Kernel.LawSource

namespace CnLaw.Generated.Constitution.RetainedParagraphs

private def rows : List (Nat × Nat × List String × String × List String) := [
{body}]

/-- Select the actual source paragraph of this instrument and edition.
Ambiguous, missing or foreign evidence does not supply a quotation. -/
def sourceAt? (edition : CnLaw.Edition.Reference) (article paragraph : Nat) :
    Option CnLaw.LawSource.SourceText :=
  if edition.instrument != "cn_01_001" then none else
    match rows.filter (fun (a, p, keys, _, _) => a == article && p == paragraph &&
      keys.contains edition.key) with
    | [(_, _, _, quote, _)] =>
      some (CnLaw.LawSource.SourceText.inEdition edition (.ordinary article) (toString paragraph) quote)
    | _ => none

/-- Select a nonempty sentence in a pinned, unquoted, full-stop-delimited
paragraph. The index is zero-based and never changes the provision locator;
other sentence delimiters require independently registered source boundaries. -/
def fullStopSentenceAt? (edition : CnLaw.Edition.Reference) (article paragraph sentence : Nat) :
    Option CnLaw.LawSource.SourceText := do
  if edition.instrument != "cn_01_001" then none else
    match rows.filter (fun (a, p, keys, _, _) => a == article && p == paragraph &&
      keys.contains edition.key) with
    | [(_, _, _, _, sentences)] =>
      sentences[sentence]?.map (CnLaw.LawSource.SourceText.inEdition edition
        (.ordinary article) (toString paragraph))
    | _ => none

end CnLaw.Generated.Constitution.RetainedParagraphs
'''


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("addresses", nargs="+", help="article:paragraph")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        text = render([tuple(map(int, addr.split(":"))) for addr in args.addresses])
    except (ValueError, TypeError) as error:
        parser.error(str(error))
    if args.check:
        if OUTPUT.read_text(encoding="utf-8") != text:
            parser.error("generated evidence is stale")
    else:
        OUTPUT.write_text(text, encoding="utf-8")
