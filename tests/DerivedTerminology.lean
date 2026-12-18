import CnLaw.Syntax.Article
import CnLaw.Syntax.EditionRegistry

/-! Explicit term exports can share real phrase constituents without creating
a second quotation, tree, or interpretation. -/
namespace CnLaw.DerivedTerminologyChecks
open CnLaw.Syntax CnLaw.Syntax.Terminology CnLaw.LawSource CnLaw.LegalModel
open CnLaw.InterpretiveAuthority

private def term : TermId := ⟨`fixture.testAffairs⟩
private def source : SourceText :=
  ⟨⟨.registered "fixture-law", "v1", .ordinary 1, "1"⟩, "经济和文化事业"⟩

private def leaf (text : String) : ClauseTree ReviewTypeBinding :=
  ClauseTree.word ⟨text, "", "", .fromSyntax, [], []⟩

private def tree := ClauseTree.phrase .nominal ""
  [leaf "经济", leaf "和", leaf "文化", leaf "事业"]

private def absent (parts : List String) :=
  ((tree.withTermParts term parts).termEntries source 0).2.isEmpty

#guard absent ["经济", "不存在"]
#guard absent ["事业", "经济"]
#guard absent ["经济", "经济"]
#guard absent ["经济"]
#guard ((ClauseTree.phrase .nominal "" [leaf "经济", leaf "经济", leaf "事业"]
  ).withTermParts term ["经济", "事业"] |>.termEntries source 0).2.isEmpty

edition_family for registered "fixture-author-syntax" titled "Synthetic phrase fixture" where
  enacted ("2020-01-01", 20200101)

formalized_article fixtureArticle retained_from .enacted2020 where
  | S fixtureClause source 1 "1"
    | NOUN export_term economyAffairs ["经济", "事业"] export_term culturalAffairs ["文化", "事业"]
      | NOUN "经济"
      | CCONJ "和"
      | NOUN "文化"
      | NOUN "事业" =>
          model_word root_field head : String := "事业" =>
            { explanation := "仅测试术语导出，不认定事实。", value := .fromSyntax }
    | PUNCT "。"

#guard String.join (fixtureClause.syntax.components.map (·.text)) == "经济和文化事业。"
#guard fixtureClause.termEntries.map (·.term) ==
  [fixtureClause.economyAffairs, fixtureClause.culturalAffairs]
#guard (Terminology.lookup terminology_index "经济事业").any (fun (row, offers) =>
  row.term == fixtureClause.economyAffairs && row.source.quotation == "经济和文化事业。" &&
  row.sourceSegments.map (·.firstToken) == [0, 3] && offers.isEmpty)
#guard (Terminology.lookup terminology_index "文化事业").any (fun (row, offers) =>
  row.term == fixtureClause.culturalAffairs && row.source.quotation == "经济和文化事业。" &&
  row.sourceSegments.map (·.firstToken) == [2, 3] && offers.isEmpty)
#guard (Terminology.lookup terminology_index "经济和文化事业").isEmpty

end CnLaw.DerivedTerminologyChecks
