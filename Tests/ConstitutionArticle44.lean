import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«044-RetirementAndSupport»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.RetirementAndSupport

private def national := CnLawNational.N.Constitution.S001.i_104.rules
private def sentences := article44.reviewProjection.sentences
private def implement := implementRetirement.model.expected.implement
private def protection := protectRetiredLife.model.expected.protection
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard sentences.all (·.source.provision.paragraph == "1")
#guard national.map (·.kind) == [implement.effect.1, protection.effect.1]

private def actor (id : OrgId) : FactStatus :=
  if id == implementRetirement.state then .established else .negated
private def membership (worker employer : ObjectId) (status : FactStatus := .established) :
    ObjectId → ObjectId → FactStatus :=
  fun a b => if a == worker && b == employer then status else .negated
private def law (kind prescription : ObjectId) : FactStatus :=
  if kind == implementRetirement.law && prescription == implementRetirement.legalBasis
  then .established else .negated
#guard implement.activeStatus (.established, actor,
  membership implementRetirement.employees implementRetirement.enterprise, law) == .established
#guard implement.activeStatus (.established, actor,
  membership implementRetirement.employees implementRetirement.institution, law) == .established
#guard implement.activeStatus (.established, actor,
  membership implementRetirement.officials implementRetirement.stateOrgan, law) == .established
#guard implement.activeStatus (.established, actor,
  membership implementRetirement.officials implementRetirement.enterprise, law) == .negated
#guard implement.activeStatus (.established, actor,
  membership implementRetirement.employees implementRetirement.stateOrgan, law) == .negated
#guard implement.activeStatus (.established, actor,
  membership implementRetirement.officials implementRetirement.stateOrgan, fun _ _ => .undetermined) == .undetermined
#guard protection.activeStatus (.established,
  membership protectRetiredLife.retiredPerson protectRetiredLife.actualRetirement) == .established
#guard protection.activeStatus (.established,
  membership protectRetiredLife.retiredPerson protectRetiredLife.actualRetirement .undetermined) == .undetermined
#guard protection.activeStatus (.established, fun _ _ => .negated) == .negated
#guard protection.effect.2.2 == (implementRetirement.state, protectRetiredLife.society)
#guard implementRetirement.termEntries.any (fun r => r.spelling == "退休制度" && r.declaresTerm)

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.quotation.startsWith "国家依照")).all fun row =>
  row.tree.constituentSpans.any fun first =>
    spanText row first.span == "企业事业组织的职工" &&
    row.tree.constituentSpans.any (fun second =>
      spanText row second.span == "国家机关工作人员" && second.parent == first.parent)
#print axioms implementRetirement.implement
