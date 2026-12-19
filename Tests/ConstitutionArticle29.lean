import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«029-NationalDefense»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.NationalDefense
open CnLaw.Semantics.Constitution.StateInstitutions (popularSovereignty)

private def sentences := article29.reviewProjection.sentences
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def missions := constitutionalMissions.model.expected
#guard armedForcesBelong.holder == popularSovereignty.holder
#guard armedForcesBelong.model.expected.modality == .purpose
#guard missions.forces == armedForcesBelong.model.expected.forces
#guard buildDefenseInstitutions.model.expected.forces == missions.forces
#guard missions.modality == .purpose
#guard buildDefenseInstitutions.model.expected.modality == .duty
#guard [constitutionalMissions.consolidate, constitutionalMissions.resist, constitutionalMissions.homeland, constitutionalMissions.peacefulLabor,
  constitutionalMissions.nationBuilding, constitutionalMissions.publicService].eraseDups.length == 6

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2].all fun p =>
      let rs := sentences.filter (fun row => row.source.provision.edition == ref.key &&
        row.source.provision.paragraph == toString p)
      (sourceAt? ref 29 p).any fun src =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

#guard armedForcesBelong.model.expected.belonging == (complianceDuty.armedForces, popularSovereignty.holder)
#guard (missions.missionsFor complianceDuty.armedForces).length == 6
#guard (missions.missionsFor complianceDuty.armedForces).all (·.1 == .purpose)
#guard (missions.missionsFor popularSovereignty.holder).isEmpty

#guard buildDefenseInstitutions.model.expected.buildFor armedForcesBelong.state ==
  ([(complianceDuty.armedForces, buildDefenseInstitutions.revolutionary),
    (complianceDuty.armedForces, buildDefenseInstitutions.modernized),
    (complianceDuty.armedForces, buildDefenseInstitutions.regularized)],
   some buildDefenseInstitutions.defenseCapacity)
#guard (buildDefenseInstitutions.model.expected.buildFor ⟨"differentActor"⟩) == ([], none)
#guard armedForcesBelong.termEntries.any (fun entry => !entry.declaresTerm && entry.spelling == "武装力量")

#guard armedForcesBelong.owningPrinciple.subject == armedForcesBelong.forces
#guard armedForcesBelong.owningPrinciple.property.2.1 == armedForcesBelong.holder
#guard (constitutionalMissions.scopeFor constitutionalMissions.forces).filter
  (fun row => row.2.2.2 == some constitutionalMissions.effort) ==
  [(.purpose, constitutionalMissions.publicService, constitutionalMissions.publicService,
    some constitutionalMissions.effort)]
#guard (buildDefenseInstitutions.dutiesWithContext buildDefenseInstitutions.state).filter
  (fun row => row.1 == buildDefenseInstitutions.augment) ==
  [(buildDefenseInstitutions.augment, buildDefenseInstitutions.defenseCapacity,
    some buildDefenseInstitutions.defenseDomain)]
