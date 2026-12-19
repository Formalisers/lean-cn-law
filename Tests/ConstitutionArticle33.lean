import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.CitizenshipAndRights

private def sentences := article33.reviewProjection.sentences
#guard sentences.length == 20
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
private def rights := sentences.filter (·.legacyDeclarationKey == `rightsAndDuties)
#guard rights.map (·.source.provision.paragraph) == ["3", "3", "3", "3", "4", "4"]
#guard ((sentences.filter (·.legacyDeclarationKey == `respectHumanRights)).map (·.source.provision.edition))
  == ["2004-03-14", "2018-03-11"]

#guard defineCitizenship.model.expected.recognition.effect == .definition
#guard defineCitizenship.model.expected.recognition.activeStatus (.established, .established, .undetermined)
  == .undetermined
#guard equalBeforeLaw.model.expected.equality.effect == .right
#guard equalBeforeLaw.model.expected.equality.activeStatus (.established, .established) == .established

#guard respectHumanRights.model.expected.protection.effect == .duty
#guard respectHumanRights.model.expected.protection.activeStatus (.established, .established, .established, .negated)
  == .established
#guard respectHumanRights.model.expected.protection.activeStatus (.established, .established, .negated, .established)
  == .established
#guard rightsAndDuties.model.expected.right.activeStatus (.established, .established, .established)
  == .established
#guard rightsAndDuties.model.expected.duty.activeStatus (.established, .established, .undetermined)
  == .undetermined

open CnLaw.Objects

#guard sentences.all (fun row =>
  ((CnLaw.Semantics.Constitution.editionFamily.namedReferences.find?
      (·.reference.key == row.source.provision.edition)) >>= fun version =>
    CnLaw.Generated.Constitution.RetainedParagraphs.sourceAt? version.reference 33
      (row.source.provision.paragraph.toNat!)).any
        (·.quotation == row.source.quotation))

#guard defineCitizenship.termEntries.any (fun row => !row.declaresTerm && row.spelling == "公民")
#guard defineCitizenship.termEntries.any (fun row => row.declaresTerm && row.spelling == "国籍")
#guard respectHumanRights.termEntries.any (fun row => row.declaresTerm && row.spelling == "人权")

private def recognition := defineCitizenship.model.expected.recognizeFrom
#guard recognition defineCitizenship.nationalityState defineCitizenship.citizenClass .established
  (fun _ => .established) == .established
#guard recognition defineCitizenship.nationalityState defineCitizenship.citizenClass .established
  (fun key => if key == defineCitizenship.nationality then .undetermined else .established) == .undetermined
#guard recognition ⟨"not-PRC"⟩ defineCitizenship.citizenClass .established
  (fun _ => .established) == .negated

private def responsibility := respectHumanRights.model.expected.responsibility
#guard responsibility respectHumanRights.responsibleState respectHumanRights.respect .established
  (fun key => if key == respectHumanRights.humanRight then .established else .negated) == .established
#guard responsibility respectHumanRights.responsibleState respectHumanRights.protect .established
  (fun key => if key == respectHumanRights.humanRight then .undetermined else .established) == .undetermined
#guard responsibility respectHumanRights.responsibleState ⟨"other-act"⟩ .established
  (fun _ => .established) == .negated

private def paired := rightsAndDuties.model.expected
#guard paired.rightFor .established
  (fun key => if key == rightsAndDuties.sourcedDuty then .negated else .established) == .established
#guard paired.dutyFor .established
  (fun key => if key == rightsAndDuties.sourcedRight then .negated else .established) == .established

private def recognizedPerson : ObjectId := ⟨"case.person"⟩
private def otherPerson : ObjectId := ⟨"case.other-person"⟩
private def datedCitizenship (certified : ObjectId) (atTime : Nat) (status : FactStatus) :=
  defineCitizenship.recognizeAt Nat 2018 recognizedPerson .established
    (fun id kind => if id == recognizedPerson && kind == defineCitizenship.person then .established else .negated)
    (fun time person nation relation category =>
      if time == atTime && person == certified && nation == defineCitizenship.nationalityState &&
         relation == defineCitizenship.hasNationality && category == defineCitizenship.nationality then status else .undetermined)

#guard datedCitizenship recognizedPerson 2018 .established == .established
#guard datedCitizenship recognizedPerson 2017 .established == .undetermined
#guard datedCitizenship otherPerson 2018 .established == .undetermined
#guard rightsAndDuties.rightFrom .established recognizedPerson otherPerson (fun _ _ => .established)
  (fun _ _ act basis =>
    if act == rightsAndDuties.perform && basis == rightsAndDuties.dutyPrescription then .established else .undetermined)
  == .undetermined
#guard rightsAndDuties.dutyFrom .established recognizedPerson otherPerson (fun _ _ => .established)
  (fun _ _ act basis =>
    if act == rightsAndDuties.perform && basis == rightsAndDuties.dutyPrescription then .established else .undetermined)
  == .established
