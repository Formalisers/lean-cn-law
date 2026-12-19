import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«035-PoliticalFreedoms»

open CnLaw CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.PoliticalFreedoms

private def sentences := article35.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (fun row =>
  row.source.quotation == "中华人民共和国公民有言论、出版、集会、结社、游行、示威的自由。")

private def freedomRule := politicalFreedoms.model.expected.entitlement
#guard freedomRule.activeStatus (.established, .established) == .established
#guard freedomRule.activeStatus (.established, .negated) == .negated
#guard freedomRule.activeStatus (.negated, .established) == .negated
#guard freedomRule.activeStatus (.established, .undetermined) == .undetermined
#guard freedomRule.activeStatus (.undetermined, .established) == .undetermined

#guard freedomRule.effect.map (·.key) == [
  "cn.constitution.art35.freedomOfSpeech", "cn.constitution.art35.freedomOfPublication",
  "cn.constitution.art35.freedomOfAssembly", "cn.constitution.art35.freedomOfAssociation",
  "cn.constitution.art35.freedomOfProcession", "cn.constitution.art35.freedomOfDemonstration"]

private def spanText (row : SentenceProjection) (bounds : Nat × Nat) : String :=
  ((row.source.quotation.drop bounds.1).take (bounds.2 - bounds.1)).toString

#guard sentences.all fun row =>
  row.tree.constituentSpans.any fun modifier =>
    spanText row modifier.span == "言论、出版、集会、结社、游行、示威的" &&
    modifier.parent.isSome && row.tree.constituentSpans.any (fun head =>
      spanText row head.span == "自由" && head.parent == modifier.parent)

#guard sentences.all (fun row =>
  ((CnLaw.Semantics.Constitution.editionFamily.namedReferences.find?
      (·.reference.key == row.source.provision.edition)) >>= fun version =>
    CnLaw.Generated.Constitution.RetainedParagraphs.sourceAt? version.reference 35 1).any
        (·.quotation == row.source.quotation))

private def query := politicalFreedoms.model.expected.freedomFor
#guard freedomRule.effect.all (fun freedom =>
  query freedom .established (fun key =>
    if key == politicalFreedoms.citizen then .established else .negated) == .established)
#guard freedomRule.effect.all (fun freedom =>
  query freedom .established (fun key =>
    if key == politicalFreedoms.citizen then .undetermined else .established) == .undetermined)
#guard query ⟨"unlisted-freedom"⟩ .established (fun _ => .established) == .negated
#guard politicalFreedoms.termEntries.any (fun row => !row.declaresTerm && row.spelling == "公民")

private def associations := politicalFreedoms.model.expected.freedomsByActivity
#guard associations.length == 6
#guard associations.all (fun (freedom, activity) => freedom != activity)
#guard associations.all (fun (_, activity) =>
  query activity .established (fun _ => .established) == .negated)
#guard ["言论", "出版", "集会", "结社", "游行", "示威"].all (fun word =>
  politicalFreedoms.termEntries.any (fun row => row.declaresTerm && row.spelling == word))

private def wordNames := ["言论", "出版", "集会", "结社", "游行", "示威"]
#guard wordNames.all (fun word =>
  politicalFreedoms.termEntries.any (fun row => row.declaresTerm &&
    row.spelling == word ++ "自由" && row.sourceSegments.map (·.text) == [word, "自由"]))
#guard (politicalFreedoms.termEntries.filter (fun row => row.declaresTerm &&
  row.spelling == "言论自由")).all (fun row => row.sourceSegments.map (·.firstToken) == [3, 15])
