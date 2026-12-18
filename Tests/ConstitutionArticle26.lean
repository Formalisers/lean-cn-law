import CnLaw.Semantics.Constitution.GeneralPrinciples.Environment

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.Environment

private def sentences := article26.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def environment := protectEnvironment.model.expected
#guard environment.protection.effect == .duty
#guard environment.protection.activeStatus (.established, .negated, .established, .established, .negated)
  == .established
#guard environment.protection.activeStatus (.established, .established, .negated, .negated, .established)
  == .established
#guard environment.protection.activeStatus (.established, .established, .negated, .negated, .undetermined)
  == .undetermined
#guard environment.abatement.effect == .duty
#guard environment.abatement.activeStatus (.established, .negated, .established, .negated, .established)
  == .established
#guard environment.abatement.activeStatus (.established, .established, .negated, .negated, .undetermined)
  == .undetermined

private def forestry := forests.model.expected
#guard forestry.planting.effect == .duty
#guard forestry.planting.activeStatus (.established, .negated, .established, .established) == .established
#guard forestry.planting.activeStatus (.established, .established, .negated, .negated) == .negated
#guard forestry.conservation.effect == .duty
#guard forestry.conservation.activeStatus (.established, .established) == .established
