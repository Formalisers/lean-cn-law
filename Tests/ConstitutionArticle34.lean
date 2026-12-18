import CnLaw.Semantics.Constitution.FundamentalRightsAndDuties.ElectoralRights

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
