import CnLaw.Semantics.Constitution.FundamentalRightsAndDuties.CitizenshipAndRights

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
