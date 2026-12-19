import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«032-ForeignPersons»

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.ForeignPersons

private def sentences := article32.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def territorial := protectAndComply.model.expected
#guard territorial.protection.effect == .right
#guard territorial.compliance.effect == .duty
#guard territorial.protection.activeStatus (.established, .established, .established, .undetermined)
  == .undetermined
#guard territorial.compliance.activeStatus (.established, .established, .established) == .established
#guard territorial.protection.activeStatus (.established, .established, .negated, .established) == .negated
#guard territorial.compliance.activeStatus (.established, .established, .undetermined) == .undetermined

private def decision := asylum.model.expected
#guard decision.grant.effect == .permission
#guard decision.grant.activeStatus (.established, .established, .established, .established) == .established
#guard decision.grant.activeStatus (.established, .established, .negated, .established) == .negated
#guard decision.grant.activeStatus (.established, .established, .established, .undetermined) == .undetermined
#guard decision.conferred (.established, .undetermined) == .undetermined
#guard decision.conferred (.established, .negated) == .negated
#guard decision.conferred (.established, .established) == .established

open CnLaw.Objects

#guard sentences.all (fun row =>
  ((CnLaw.Semantics.Constitution.editionFamily.namedReferences.find?
      (·.reference.key == row.source.provision.edition)) >>= fun version =>
    CnLaw.Generated.Constitution.RetainedParagraphs.sourceAt? version.reference 32
      (if row.source.provision.paragraph == "1" then 1 else 2)).any
        (·.quotation == row.source.quotation))

#guard protectAndComply.termEntries.any (fun row => row.declaresTerm && row.spelling == "外国人")
#guard asylum.termEntries.any (fun row => !row.declaresTerm && row.spelling == "外国人")

private def protection := territorial.protectionFor
private def compliance := territorial.complianceFor
#guard protection protectAndComply.state protectAndComply.protectedRight
  (fun key => if key == protectAndComply.lawfulness then .undetermined else .established) == .undetermined
#guard protection protectAndComply.state protectAndComply.protectedInterest
  (fun key => if key == protectAndComply.territory then .negated else .established) == .negated
#guard protection protectAndComply.state ⟨"unlisted"⟩ (fun _ => .established) == .negated
#guard compliance protectAndComply.complianceLaw
  (fun key => if key == protectAndComply.lawfulness then .negated else .established) == .established
#guard compliance protectAndComply.complianceLaw
  (fun key => if key == protectAndComply.complianceTerritory then .undetermined else .established) == .undetermined

#guard decision.grantFor asylum.state .established (fun key =>
  if key == asylum.politicalGround then .undetermined else .established) == .undetermined
#guard decision.grantFor asylum.state .established (fun key =>
  if key == protectAndComply.territory then .negated else .established) == .established
#guard decision.grantFor ⟨"other"⟩ .established (fun _ => .established) == .negated
#guard decision.conferredFor asylum.state .established (fun key =>
  if key == asylum.decision then .undetermined else .established) == .undetermined

private def claimant : ObjectId := ⟨"case.claimant"⟩
private def requestOne : ObjectId := ⟨"case.request-one"⟩
private def requestTwo : ObjectId := ⟨"case.request-two"⟩

private def linkedRequest (motivatedRequest effectiveGrant : ObjectId) :=
  asylum.considerRequest asylum.state .established claimant requestOne
    (fun person category aspect => if person == claimant && category == asylum.applicant &&
      aspect == asylum.applicantForeignLink then .established else .negated)
    (fun person request action objective =>
      if person == claimant && request == requestOne && action == asylum.asylumRequest && objective == asylum.refuge
        then .established else .negated)
    (fun person request action reason nature =>
      if person == claimant && request == motivatedRequest && action == asylum.asylumRequest &&
        reason == asylum.politicalGround && nature == asylum.political then .established else .undetermined)
    (fun person request act content right =>
      if person == claimant && request == effectiveGrant && act == asylum.decision &&
        content == asylum.shelter && right == asylum.right then .established else .undetermined)
#guard linkedRequest requestOne requestOne == (.established, .established)
#guard linkedRequest requestTwo requestOne == (.undetermined, .undetermined)
#guard linkedRequest requestOne requestTwo == (.established, .undetermined)
