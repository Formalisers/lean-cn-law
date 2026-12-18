import CnLaw.Semantics.Constitution.GeneralPrinciples.HealthAndSports

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.HealthAndSports

private def sentences := article21.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def health := promotePublicHealth.model.expected
private def sport := promoteSports.model.expected
#guard health.modality == .duty
#guard sport.modality == .duty
#guard health.modernMedicine != health.traditionalMedicine
#guard health.healthActivities != sport.sportsActivities

#guard health.support.effect == .purpose
#guard health.support.activeStatus (.established, .established, .negated, .negated, .established)
  == .established
#guard health.support.activeStatus (.established, .negated, .established, .negated, .established)
  == .established
#guard health.support.activeStatus (.established, .negated, .negated, .established, .established)
  == .established
#guard health.support.activeStatus (.established, .negated, .negated, .undetermined, .established)
  == .undetermined
#guard health.support.activeStatus (.established, .established, .negated, .negated, .negated)
  == .negated
