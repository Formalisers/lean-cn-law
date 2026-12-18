import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.ElectoralRights

private def sentences := article34.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6

private def rightRule := votingAndCandidacy.model.expected.entitlement
#guard rightRule.effect ==
  (⟨"cn.constitution.rightToVote"⟩, ⟨"cn.constitution.rightToStandForElection"⟩)
#guard rightRule.activeStatus (.established, .established, .established, .negated) == .established
#guard rightRule.activeStatus (.established, .established, .established, .established) == .negated
#guard rightRule.activeStatus (.established, .established, .established, .undetermined) == .undetermined
#guard rightRule.activeStatus (.established, .established, .negated, .negated) == .negated
#guard rightRule.activeStatus (.established, .undetermined, .established, .negated) == .undetermined
#guard rightRule.activeStatus (.negated, .established, .established, .negated) == .negated

open CnLaw.Objects

#guard sentences.all (fun row =>
  ((CnLaw.Semantics.Constitution.editionFamily.namedReferences.find?
      (·.reference.key == row.source.provision.edition)) >>= fun version =>
    CnLaw.Generated.Constitution.RetainedParagraphs.sourceAt? version.reference 34 1).any
        (·.quotation == row.source.quotation))

private def eligibility := votingAndCandidacy.model.expected.entitlementFor
private def ordinary (key : ObjectId) : FactStatus :=
  if key == votingAndCandidacy.citizen then .established else .negated

#guard eligibility votingAndCandidacy.voteRight .established (some 18) ordinary == .established
#guard eligibility votingAndCandidacy.candidacyRight .established (some 18) ordinary == .established
#guard eligibility votingAndCandidacy.voteRight .established (some 17) ordinary == .negated
#guard eligibility votingAndCandidacy.candidacyRight .established none ordinary == .undetermined
#guard eligibility votingAndCandidacy.voteRight .established (some 18)
  (fun _ => .established) == .negated
#guard eligibility votingAndCandidacy.candidacyRight .established (some 18) (fun key =>
  if key == votingAndCandidacy.deprivationBasis then .undetermined else .established) == .undetermined
#guard eligibility votingAndCandidacy.voteRight .established (some 18) (fun key =>
  if key == votingAndCandidacy.politicalRights then .negated else .established) == .established
#guard eligibility votingAndCandidacy.candidacyRight .established (some 18) (fun key =>
  if key == votingAndCandidacy.deprivationAct then .negated else .established) == .established
#guard eligibility ⟨"other-right"⟩ .established (some 18) ordinary == .negated
#guard votingAndCandidacy.termEntries.any (fun row => !row.declaresTerm && row.spelling == "公民")
#guard votingAndCandidacy.termEntries.any (fun row => row.declaresTerm && row.spelling == "被选举权")
#guard votingAndCandidacy.model.expected.disregardedFacets.eraseDups.length == 9
#guard votingAndCandidacy.model.expected.disregardedFacets.all (fun ignored =>
  eligibility votingAndCandidacy.voteRight .established (some 18)
    (fun key => if key == ignored then .established else ordinary key) == .established)
