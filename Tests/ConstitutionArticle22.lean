import CnLaw.Semantics.Constitution.GeneralPrinciples.CultureAndHeritage

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.CultureAndHeritage

private def sentences := article22.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def culture := developCulture.model.expected
#guard culture.modality == .duty
#guard culture.serviceGoals .established .established == .established
#guard culture.serviceGoals .established .undetermined == .undetermined
#guard [culture.library, culture.museum, culture.culturalCenter].eraseDups.length == 3

private def heritage := protectHeritage.model.expected.protection
#guard heritage.effect == .duty
#guard heritage.activeStatus (.established, .established, .negated, .negated) == .established
#guard heritage.activeStatus (.established, .negated, .established, .negated) == .established
#guard heritage.activeStatus (.established, .negated, .negated, .established) == .established
#guard heritage.activeStatus (.established, .negated, .negated, .undetermined) == .undetermined
#guard heritage.activeStatus (.established, .negated, .negated, .negated) == .negated
