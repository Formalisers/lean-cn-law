import CnLaw.Semantics.Constitution.GeneralPrinciples.NaturalResources

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.NaturalResources

private def rows := article9.reviewProjection.sentences
#guard rows.length == 18
#guard (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard (rows.filter (·.source.provision.paragraph == "1")).length == 6
#guard (rows.filter (·.source.provision.paragraph == "2")).length == 12

private def ownership := resourceOwnership.model.expected.ownership
#guard ownership (.established, .established, .established) == (.negated, .established)
#guard ownership (.established, .established, .negated) == (.established, .negated)
#guard ownership (.established, .established, .undetermined) == (.undetermined, .undetermined)
#guard ownership (.established, .negated, .undetermined) == (.established, .negated)
#guard ownership (.negated, .established, .established) == (.negated, .negated)

private def reasonableUse := protectResources.model.expected.reasonableUse
private def preserve := protectResources.model.expected.preserve
#guard reasonableUse.effect == .duty
#guard reasonableUse.activeStatus (.established, .undetermined) == .undetermined
#guard preserve.effect == .duty
#guard preserve.activeStatus (.established, .established, .negated, .established) == .established
#guard preserve.activeStatus (.established, .negated, .established, .established) == .established
#guard preserve.activeStatus (.established, .negated, .established, .negated) == .negated

private def rule := prohibitEncroachment.model.expected.rule
#guard rule.effect == .prohibition
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .established)
  == .established
#guard rule.activeStatus (.established, .negated, .established, .negated, .established, .established)
  == .established
#guard rule.activeStatus (.undetermined, .established, .negated, .established, .negated, .established)
  == .undetermined
#guard rule.activeStatus (.established, .established, .negated, .negated, .negated, .established)
  == .negated

#guard protectResources.model.expected.resources == resourceOwnership.model.expected.resources
#guard prohibitEncroachment.model.expected.resources == resourceOwnership.model.expected.resources
