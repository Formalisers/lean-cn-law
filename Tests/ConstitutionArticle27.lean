import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«027-PublicService»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.Education
open CnLaw.Semantics.Constitution.PublicService

private def sentences := article27.reviewProjection.sentences
#guard sentences.length == 13
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).map (·.source.provision.edition) == ["2018-03-11"]

#guard accountableAdministration.model.expected.governance.effect == .duty
#guard accountableAdministration.opposition == .purpose
#guard serveAndAnswer.model.expected.service.activeStatus (.established, .established, .negated) == .established
#guard serveAndAnswer.model.expected.service.activeStatus (.established, .negated, .established) == .established

private def appointment := constitutionalOath.model.expected
#guard appointment.oath.effect == .duty
#guard appointment.oath.activeStatus (.negated, .established, .established) == .negated
#guard appointment.oath.activeStatus (.established, .established, .established) == .established
#guard appointment.oath.activeStatus (.established, .established, .negated) == .negated

-- These are evidence-interface checks, not a registry for the separate oath decisions.
-- The 2015 decision took effect on 2016-01-01, the constitutional paragraph
-- on 2018-03-11, and the revised decision on 2018-03-12.
-- The revised procedure is unavailable under that decision on March 11;
-- this says nothing about duties under the original decision.
#guard constitutionalOath.procedureEvidence (.negated, .established) == .negated
#guard constitutionalOath.procedureEvidence (.undetermined, .established) == .undetermined
#guard constitutionalOath.procedureEvidence (.established, .undetermined) == .undetermined
#guard constitutionalOath.procedureEvidence (.established, .established) == .established

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2, 3].all fun p =>
      let rs := sentences.filter (fun r => r.source.provision.edition == ref.key &&
        r.source.provision.paragraph == toString p)
      match sourceAt? ref 27 p with
      | none => rs.isEmpty
      | some src => !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

private def asCategory (key : ObjectId) (actual : ObjectId) : FactStatus :=
  if key == actual then .established else .negated

#guard (accountableAdministration.model.expected.responsibilities .established
  (asCategory widerEducation.stateStaff)).all (·.2.2 == .negated)
#guard (accountableAdministration.model.expected.responsibilities .established
  (asCategory complianceDuty.stateOrgans)).any
    (fun row => row == (.purpose, accountableAdministration.bureaucracy, .established))
#guard [complianceDuty.stateOrgans, widerEducation.stateStaff].all fun category =>
  let actual := serveAndAnswer.model.expected.responsibilities .established (asCategory category)
  actual.length == 6 && actual.all (fun result => result.1 == .duty && result.2.2 == .established)

private def oathEvidence (inForce office law publicProof : FactStatus) :=
  appointment.assessment inForce (asCategory widerEducation.stateStaff)
    (fun key => if key == constitutionalOath.takingOffice then office else .negated)
    .established
    (fun key => if key == constitutionalOath.procedureSource then law
      else if key == constitutionalOath.swearOath then .established
      else if key == constitutionalOath.publicly then publicProof else .negated)

#guard oathEvidence .established .established .established .undetermined ==
  (.established, .established, .undetermined)
#guard oathEvidence .established .established .undetermined .established ==
  (.established, .undetermined, .undetermined)
#guard oathEvidence .established .negated .established .established ==
  (.negated, .established, .negated)
#guard oathEvidence .negated .established .established .established ==
  (.negated, .established, .negated)
#guard oathEvidence .established .established .established .established ==
  (.established, .established, .established)
#guard constitutionalOath.termEntries.any (fun t => t.declaresTerm && t.spelling == "宪法宣誓" &&
  t.source.provision.edition == "2018-03-11")

#guard serveAndAnswer.model.expected.localQualifications ==
  [(serveAndAnswer.maintainContact, serveAndAnswer.regularly),
   (serveAndAnswer.servePeople, serveAndAnswer.effort)]

private def inspectedOrgan : ObjectId := ⟨"case.organ"⟩
#guard (accountableAdministration.implementationEvidence .established inspectedOrgan
  (fun id state category =>
    if id == inspectedOrgan && state == accountableAdministration.organsState &&
      category == accountableAdministration.stateOrgan then .established else .negated)
  (fun _ action key element =>
    if action == accountableAdministration.applyStaffSystem && key == accountableAdministration.staffSystem &&
      element == accountableAdministration.evaluation then .undetermined else .established)).filter (·.2.2 == .undetermined)
  == [(accountableAdministration.applyStaffSystem, accountableAdministration.evaluation, .undetermined)]
#guard (serveAndAnswer.serviceEvidence .established inspectedOrgan
  (fun id kind => if id == inspectedOrgan && kind == serveAndAnswer.stateOrgan then .established else .negated)
  (fun _ _ _ => .established)
  (fun action qual =>
    if action == serveAndAnswer.maintainContact && qual == serveAndAnswer.closeContact then .undetermined
    else .established)).filter (·.2.2 == .undetermined)
  == [(serveAndAnswer.maintainContact, serveAndAnswer.contact, .undetermined)]

private def official : ObjectId := ⟨"case.public-official"⟩
private def thisAppointment : ObjectId := ⟨"case.exact-thisAppointment"⟩
private def otherAppointment : ObjectId := ⟨"case.unrelated-thisAppointment"⟩

private def verifiedOath (forAppointment : ObjectId) (publicEvidence : FactStatus) :=
  constitutionalOath.assessOccurrence .established official thisAppointment
    (fun who whereId job cls => if who == official && whereId == constitutionalOath.staffState &&
      job == constitutionalOath.staffWork && cls == constitutionalOath.stateWorker then .established else .negated)
    (fun who key act time => if who == official && key == thisAppointment && act == constitutionalOath.takingOffice &&
      time == constitutionalOath.officeMoment then .established else .negated)
    (fun _ _ law rule => if law == constitutionalOath.statute && rule == constitutionalOath.procedureSource
      then .established else .negated)
    (fun who key performance oath document => if who == official && key == forAppointment &&
      performance == constitutionalOath.perform && oath == constitutionalOath.swearOath &&
      document == constitutionalOath.constitution then .established else .negated)
    (fun who key method => if who == official && key == forAppointment && method == constitutionalOath.publicly
      then publicEvidence else .negated)

#guard verifiedOath thisAppointment .established == (.established, .established, .established)
#guard verifiedOath thisAppointment .undetermined == (.established, .established, .undetermined)
#guard verifiedOath otherAppointment .established == (.established, .established, .negated)
