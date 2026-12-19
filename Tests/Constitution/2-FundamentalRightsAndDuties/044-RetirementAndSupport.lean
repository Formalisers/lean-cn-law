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
#guard protectRetiredLife.protectedLife.subject == protectRetiredLife.livelihood
#guard protectRetiredLife.protectedLife.property == protectRetiredLife.support

private def retiree : ObjectId := ⟨"article44.case.retiree"⟩
private def otherRetiree : ObjectId := ⟨"article44.case.other"⟩
private def observedMeasures (subject : ObjectId) (stateStatus societyStatus : FactStatus) :=
  protectRetiredLife.measuresFor subject
    (fun who actor target action =>
      if who == retiree && actor == implementRetirement.state && target == protectRetiredLife.livelihood &&
        action == protectRetiredLife.support then stateStatus else .undetermined)
    (fun who actor target action =>
      if who == retiree && actor == protectRetiredLife.society && target == protectRetiredLife.livelihood &&
        action == protectRetiredLife.support then societyStatus else .undetermined)

private def evidenceStatuses : List FactStatus := [.established, .negated, .undetermined]
#guard evidenceStatuses.all (fun a => evidenceStatuses.all (fun b =>
  observedMeasures retiree a b == (a,b) &&
  protection.activeStatus (.established,
    membership protectRetiredLife.retiredPerson protectRetiredLife.actualRetirement) == .established))
#guard observedMeasures otherRetiree .established .established == (.undetermined,.undetermined)

#guard implementRetirement.termEntries.any (fun r => r.spelling == "退休制度" && r.declaresTerm)

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.quotation.startsWith "国家依照")).all fun row =>
  row.tree.constituentSpans.any fun first =>
    spanText row first.span == "企业事业组织的职工" &&
    row.tree.constituentSpans.any (fun second =>
      spanText row second.span == "国家机关工作人员" && second.parent == first.parent)
private def governanceEvidence (fact : FactStatus) (lawKey basisKey : ObjectId) : FactStatus :=
  implement.activeStatus (.established, actor,
    membership implementRetirement.officials implementRetirement.stateOrgan,
    fun l b => if l == lawKey && b == basisKey then fact else .undetermined)
#guard [.established, .negated, .undetermined].all (fun evidence =>
  governanceEvidence evidence implementRetirement.law implementRetirement.legalBasis == evidence)
#guard governanceEvidence .established implementRetirement.legalBasis implementRetirement.law == .undetermined

private def markerUnder (row : SentenceProjection) (phrase marker : String) : Bool :=
  row.tree.constituentSpans.any fun parent =>
    parent.phrase && spanText row parent.span == phrase &&
    row.tree.constituentSpans.any (fun child =>
      !child.phrase && spanText row child.span == marker && child.parent == some parent.id)

#guard (sentences.filter (·.source.quotation.startsWith "国家依照")).all fun row =>
  markerUnder row "依照法律规定" "依照" &&
  markerUnder row "企业事业组织的" "的" &&
  markerUnder row "企业事业组织的职工和国家机关工作人员" "和" &&
  markerUnder row "企业事业组织的职工和国家机关工作人员的" "的"
#guard (sentences.filter (·.source.quotation.startsWith "退休人员的")).all fun row =>
  markerUnder row "退休人员的" "的" && markerUnder row "国家和社会" "和" &&
  markerUnder row "国家和社会的" "的"

#print axioms implementRetirement.implement
