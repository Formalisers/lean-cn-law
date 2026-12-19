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

private def adultVoter : ObjectId := ⟨"case.citizen"⟩
private def anotherVoter : ObjectId := ⟨"case.another-citizen"⟩
private def eligibleWith (age : Nat) (recordHolder : ObjectId) (lossStatus : FactStatus) :=
  votingAndCandidacy.eligibilityAt Nat 2018 adultVoter votingAndCandidacy.voteRight .established
    (fun instant who role => if instant == 2018 && who == adultVoter && role == votingAndCandidacy.citizen
      then .established else .negated)
    (fun instant who act unit => if instant == 2018 && who == adultVoter &&
      act == votingAndCandidacy.ageReached && unit == votingAndCandidacy.fullYears then some age else none)
    (fun instant who basis act right facet =>
      if instant == 2018 && who == recordHolder && basis == votingAndCandidacy.deprivationBasis &&
        act == votingAndCandidacy.deprivationAct && right == votingAndCandidacy.politicalRights &&
        facet == votingAndCandidacy.political then lossStatus else .undetermined)
#guard eligibleWith 17 adultVoter .negated == .negated
#guard eligibleWith 18 adultVoter .negated == .established
#guard eligibleWith 18 adultVoter .established == .negated
#guard eligibleWith 18 anotherVoter .established == .undetermined
#guard votingAndCandidacy.roleForRight votingAndCandidacy.candidacyRight
  == some (.right, votingAndCandidacy.standsForElection)

#guard votingAndCandidacy.roleForRight votingAndCandidacy.voteRight
  == some (.right, votingAndCandidacy.votes)
#guard votingAndCandidacy.roleForRight votingAndCandidacy.votes == none
#guard votingAndCandidacy.roleForRight votingAndCandidacy.standsForElection == none

private def candidacyWithRecord (recordInstant : Nat) (basisKey : ObjectId) (lossStatus : FactStatus) :=
  votingAndCandidacy.eligibilityAt Nat 2018 adultVoter votingAndCandidacy.candidacyRight .established
    (fun _ _ _ => .established) (fun _ _ _ _ => some 18)
    (fun instant who basis act right facet =>
      if instant == recordInstant && who == adultVoter && basis == basisKey &&
        act == votingAndCandidacy.deprivationAct && right == votingAndCandidacy.politicalRights &&
        facet == votingAndCandidacy.political then lossStatus else .undetermined)

#guard candidacyWithRecord 2018 votingAndCandidacy.deprivationBasis .established == .negated
#guard candidacyWithRecord 2018 votingAndCandidacy.deprivationBasis .negated == .established
#guard candidacyWithRecord 2017 votingAndCandidacy.deprivationBasis .established == .undetermined
#guard candidacyWithRecord 2018 votingAndCandidacy.deprivationAct .established == .undetermined

private def criterionAllowed := votingAndCandidacy.qualificationCriterionAllowed
#guard [votingAndCandidacy.voteRight, votingAndCandidacy.candidacyRight].all (fun right =>
  votingAndCandidacy.disregardedFacets.all (fun criterion =>
    criterionAllowed right criterion == .negated))
#guard criterionAllowed votingAndCandidacy.voteRight ⟨"unlisted-criterion"⟩ == .undetermined
#guard criterionAllowed ⟨"different-right"⟩ votingAndCandidacy.residenceLength == .undetermined
#guard criterionAllowed votingAndCandidacy.candidacyRight votingAndCandidacy.ageReached == .undetermined
