import CnLaw.Semantics.Constitution.GeneralPrinciples.ForeignInvestment

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.ForeignInvestment

private def sentences := article18.reviewProjection.sentences
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12

private def permit := permitInvestment.model.expected.permit
#guard permit.effect == .permission
#guard permit.activeStatus
  (.established, .established, .negated, .negated, .established, .established,
    .established, .established, .negated, .negated, .negated) == .established
#guard permit.activeStatus
  (.established, .established, .established, .negated, .negated, .established,
    .negated, .undetermined, .established, .negated, .established) == .established
#guard permit.activeStatus
  (.established, .undetermined, .established, .negated, .negated, .established,
    .established, .established, .negated, .negated, .negated) == .undetermined
#guard permit.activeStatus
  (.established, .established, .established, .negated, .negated, .undetermined,
    .established, .established, .negated, .negated, .negated) == .undetermined
#guard permit.activeStatus
  (.established, .established, .established, .negated, .negated, .established,
    .established, .negated, .negated, .negated, .negated) == .negated

private def scope := entitiesComply.model.expected.scope
private def protection := protectEntities.model.expected.protection
#guard scope (.established, .negated, .negated, .established) == .established
#guard scope (.negated, .negated, .established, .established) == .negated
#guard scope (.undetermined, .established, .negated, .negated) == .undetermined
#guard entitiesComply.model.expected.rule.effect == .duty
#guard protection.effect == .right
#guard protection.activeStatus (.established, (.established, .negated, .negated, .established), .established)
  == .established
#guard protection.activeStatus (.established, (.established, .negated, .negated, .negated), .established)
  == .negated
#guard protection.activeStatus (.established, (.established, .established, .negated, .negated), .undetermined)
  == .undetermined
