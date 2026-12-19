import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«041-CivicSupervision»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.CivicSupervision

private def earlier := CnLawNational.N.Constitution.S001.i_95.rules
private def response := CnLawNational.N.Constitution.S001.i_96.rules
private def recovery := CnLawNational.N.Constitution.S001.i_97.rules
private def independentWritten : List String :=
  [String.intercalate "，" (earlier.map (·.quote))] ++ response.map (·.quote) ++ recovery.map (·.quote)
private def sentences := article41.reviewProjection.sentences

#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == independentWritten
#guard independentWritten.all (fun q => (sentences.filter (·.source.quotation == q)).length == 6)
#guard (earlier ++ response ++ recovery).map (·.kind) ==
  [oversight.criticismRule.effect.1, oversight.abuseRule.effect, handlePetitions.handlingRule.effect.1,
    prohibitRetaliation.retaliationRule.effect, seekCompensation.compensationRule.effect.1]
#guard oversight.filingRule.effect.1 == oversight.criticismRule.effect.1

private def one (id : ObjectId) (status : FactStatus := .established) : ObjectId → FactStatus :=
  fun k => if k == id then status else .negated
#guard oversight.criticismRule.activeStatus
  (.established, .established, one oversight.criticizedOfficial) == .established
#guard oversight.criticismRule.activeStatus
  (.established, .undetermined, one oversight.criticizedOrgan) == .undetermined
#guard oversight.filingRule.activeStatus
  (.established, .established, one oversight.reportedOrgan, .established, one oversight.dereliction)
  == .established
#guard oversight.filingRule.activeStatus
  (.established, .established, one oversight.reportedOrgan, .negated, one oversight.dereliction)
  == .negated
#guard oversight.filingRule.activeStatus
  (.established, .established, one oversight.reportedOrgan, .established, fun _ => .undetermined)
  == .undetermined
#guard oversight.filingRule.activeStatus
  (.established, .established, one oversight.reportedOrgan, .established, fun _ => .negated)
  == .negated

#guard oversight.abuseRule.activeStatus (.established, .established, one oversight.fabricate) == .negated
#guard oversight.abuseRule.activeStatus (.established, .established, one oversight.maliciousAccusation) == .negated
#guard oversight.abuseRule.activeStatus (.established, .established, fun k =>
  if k == oversight.distort || k == oversight.maliciousAccusation then .established else .negated) == .established
#guard oversight.abuseRule.activeStatus (.established, .established, fun k =>
  if k == oversight.maliciousAccusation then .established else .undetermined) == .undetermined

#guard oversight.filingRule.effect.2.length == 3
#guard oversight.filingRule.effect.2.all (fun form =>
  handlePetitions.handlingRule.activeStatus (.established, .established, .established, one form)
    == .established &&
  handlePetitions.handlingRule.activeStatus (.established, .established, .undetermined, one form)
    == .undetermined)
#guard handlePetitions.handlingRule.activeStatus
  (.established, .established, .established, one oversight.criticism) == .negated
#guard prohibitRetaliation.retaliationRule.activeStatus
  (.established, .established, one prohibitRetaliation.suppress) == .established
#guard prohibitRetaliation.retaliationRule.activeStatus
  (.established, .established, one prohibitRetaliation.retaliate) == .established
#guard prohibitRetaliation.retaliationRule.activeStatus
  (.established, .established, one prohibitRetaliation.retaliate .undetermined) == .undetermined

private def key : CompensationKey := ⟨⟨"infringement"⟩, ⟨"citizen"⟩, ⟨"claimant"⟩, ⟨"loss"⟩⟩
private def claim (k : CompensationKey) (why : FactStatus := .established)
    (basis : FactStatus := .established) : FactStatus :=
  seekCompensation.compensationFor k (fun _ => .established)
    (fun _ kind => one seekCompensation.responsibleOfficial .established kind)
    (fun _ => .established) (fun _ => .established)
    (fun c => if c == key then why else .undetermined) (fun _ => basis)
#guard claim key == .established
#guard claim key .negated == .negated
#guard claim key .undetermined == .undetermined
#guard claim key .established .undetermined == .undetermined
#guard claim { key with infringement := ⟨"different-infringement"⟩ } == .undetermined
#guard claim { key with injuredCitizen := ⟨"different-citizen"⟩ } == .undetermined
#guard claim { key with claimant := ⟨"different-claimant"⟩ } == .undetermined
#guard claim { key with loss := ⟨"different-loss"⟩ } == .undetermined
private def otherCase : CompensationKey := {key with loss := ⟨"other-loss"⟩}
private def sameCase (witness : CompensationKey) (status : FactStatus := .established)
    (observed : CompensationKey) : FactStatus :=
  if observed == witness then status else .undetermined

private def splitClaim (actorCase infringementCase damageCase causeCase basisCase : CompensationKey) :=
  seekCompensation.compensationFor key (sameCase key)
    (fun observed kind => if kind == seekCompensation.responsibleOfficial
      then sameCase actorCase .established observed else .negated)
    (sameCase infringementCase) (sameCase damageCase) (sameCase causeCase) (sameCase basisCase)

#guard splitClaim key key key key key == .established
#guard splitClaim otherCase key key key key == .undetermined
#guard splitClaim key otherCase key key key == .undetermined
#guard splitClaim key key otherCase key key == .undetermined
#guard splitClaim key key key otherCase key == .undetermined
#guard splitClaim key key key key otherCase == .undetermined

#guard seekCompensation.termEntries.any (fun t => t.spelling == "赔偿" && t.declaresTerm)
#guard handlePetitions.termEntries.any (fun t => t.spelling == "申诉" && !t.declaresTerm)
#print axioms seekCompensation.compensationFor

#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 6

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString

#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  row.tree.constituentSpans.any fun critique =>
    (spanText row critique.span).endsWith "有提出批评和建议的权利" &&
    row.tree.constituentSpans.any (fun petition =>
      (spanText row petition.span).endsWith "有向有关国家机关提出申诉、控告或者检举的权利" &&
      petition.parent == critique.parent) &&
    row.tree.constituentSpans.any (fun limitation =>
      (spanText row limitation.span).startsWith "但是不得" && limitation.parent == critique.parent)
#guard (sentences.filter (·.source.provision.paragraph == "3")).all fun row =>
  row.tree.constituentSpans.any fun claimant =>
    (spanText row claimant.span).endsWith "受到损失的人" &&
    row.tree.constituentSpans.any (fun cause =>
      (spanText row cause.span).startsWith "由于" && (spanText row cause.span).endsWith "受到损失的")
