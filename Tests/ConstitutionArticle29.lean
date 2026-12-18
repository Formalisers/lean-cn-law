import CnLaw.Semantics.Constitution.GeneralPrinciples.NationalDefense

open CnLaw
open CnLaw.Semantics.Constitution.NationalDefense
open CnLaw.Semantics.Constitution.StateInstitutions (popularSovereignty)

private def sentences := article29.reviewProjection.sentences
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def missions := constitutionalMissions.model.expected
#guard armedForcesBelong.model.expected.holder == popularSovereignty.holder
#guard armedForcesBelong.model.expected.modality == .purpose
#guard missions.forces == armedForcesBelong.model.expected.forces
#guard buildDefenseInstitutions.model.expected.forces == missions.forces
#guard missions.modality == .purpose
#guard buildDefenseInstitutions.model.expected.modality == .duty
#guard [missions.consolidate, missions.resist, missions.homeland, missions.peacefulLabor,
  missions.nationBuilding, missions.publicService].eraseDups.length == 6
