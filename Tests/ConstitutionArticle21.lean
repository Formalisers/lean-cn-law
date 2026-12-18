import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«021-HealthAndSports»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.CollectiveEconomy
open CnLaw.Semantics.Constitution.Education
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
#guard promotePublicHealth.modernMedicine != promotePublicHealth.traditionalMedicine
#guard promotePublicHealth.healthActivities != promoteSports.sportsActivities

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

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2].all fun p =>
      let rs := sentences.filter (fun r =>
        r.source.provision.edition == ref.key && r.source.provision.paragraph == toString p)
      (sourceAt? ref 21 p).any fun source =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == source.quotation)

private def facilities (category : ObjectId) (hosts : FactStatus) :=
  health.supportFor .established (fun id => if category == id then .established else .negated)
    (fun id => if id == promotePublicHealth.hostingHealthFacility then hosts else .negated)

#guard [boundedRuralRights.participatingOrganization, encourageSocialEducation.stateInstitution,
        promotePublicHealth.streetOrganization].all fun category =>
  facilities category .established ==
    [(.purpose, promotePublicHealth.encourageFacilities, .established),
     (.purpose, promotePublicHealth.supportFacilities, .established)]
#guard facilities promotePublicHealth.streetOrganization .undetermined ==
  [(.purpose, promotePublicHealth.encourageFacilities, .undetermined),
   (.purpose, promotePublicHealth.supportFacilities, .undetermined)]
#guard facilities promotePublicHealth.healthActivities .established ==
  [(.purpose, promotePublicHealth.encourageFacilities, .negated),
   (.purpose, promotePublicHealth.supportFacilities, .negated)]
#guard health.duties promotePublicHealth.state ==
  [(promotePublicHealth.developServices, promotePublicHealth.healthServices),
   (promotePublicHealth.developMedicines, promotePublicHealth.modernMedicine),
   (promotePublicHealth.developMedicines, promotePublicHealth.traditionalMedicine),
   (promotePublicHealth.runHealthActivities, promotePublicHealth.healthActivities),
   (promotePublicHealth.protectHealth, promotePublicHealth.publicHealth)]
#guard (sport.duties promotePublicHealth.state).map (·.2) ==
  [promoteSports.sportServices, promoteSports.sportsActivities, promoteSports.physique]
