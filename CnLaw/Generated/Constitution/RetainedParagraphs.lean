-- Generated from manifest-checked fixed texts and amendments.
import CnLaw.Kernel.LawSource

namespace CnLaw.Generated.Constitution.RetainedParagraphs

private def rows : List (Nat × Nat × List String × String × List String) := [
  (3, 3, ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14"], "国家行政机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。", ["国家行政机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"]),
  (3, 3, ["2018-03-11"], "国家行政机关、监察机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。", ["国家行政机关、监察机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"]),
  (4, 1, ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14"], "中华人民共和国各民族一律平等。国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等、团结、互助关系。禁止对任何民族的歧视和压迫，禁止破坏民族团结和制造民族分裂的行为。", ["中华人民共和国各民族一律平等。", "国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等、团结、互助关系。", "禁止对任何民族的歧视和压迫，禁止破坏民族团结和制造民族分裂的行为。"]),
  (4, 1, ["2018-03-11"], "中华人民共和国各民族一律平等。国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等团结互助和谐关系。禁止对任何民族的歧视和压迫，禁止破坏民族团结和制造民族分裂的行为。", ["中华人民共和国各民族一律平等。", "国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等团结互助和谐关系。", "禁止对任何民族的歧视和压迫，禁止破坏民族团结和制造民族分裂的行为。"])]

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
