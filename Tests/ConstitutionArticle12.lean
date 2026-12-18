import CnLaw.Semantics.Constitution.GeneralPrinciples.PublicProperty

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.PublicProperty

private def sentences := article12.reviewProjection.sentences
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12

#guard inviolability.model.expected.principle == .purpose
#guard protectProperty.model.expected.property == inviolability.model.expected.property
#guard protectProperty.model.expected.rule.effect == .duty
#guard protectProperty.model.expected.rule.activeStatus (.established, .undetermined) == .undetermined

private def rule := prohibitPropertyHarm.model.expected.rule
#guard rule.effect == .prohibition
-- Either kind of property suffices, and so does either prohibited act.
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .established, .negated)
  == .established
#guard rule.activeStatus (.established, .negated, .established, .negated, .established, .negated, .established)
  == .established
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .negated, .undetermined)
  == .undetermined
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .negated, .negated)
  == .negated
#guard rule.activeStatus (.undetermined, .negated, .established, .established, .negated, .established, .negated)
  == .undetermined
