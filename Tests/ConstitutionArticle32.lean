import CnLaw.Semantics.Constitution.GeneralPrinciples.ForeignPersons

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
