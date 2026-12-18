import CnLaw.Semantics.Constitution.GeneralPrinciples.EconomicDevelopment

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.EconomicDevelopment

private def sentences := article14.reviewProjection.sentences
#guard sentences.length == 20
#guard (sentences.filter (·.source.provision.paragraph == "4")).map (·.source.provision.edition)
  == ["2004-03-14", "2018-03-11"]
#guard (sentences.filter (·.legacyDeclarationKey == `developProductivity)).length == 6

private def means := developProductivity.model.expected
#guard means.modality == .purpose
#guard [means.developWorkers, means.diffuseScience, means.improveManagement, means.useAccountability,
  means.improveWork].eraseDups.length == 5
#guard [means.productivity, means.economicBenefit, means.productiveForces].eraseDups.length == 3
#guard economize.model.expected.modality == .purpose

private def improvement := improveLiving.model.expected.improvement
#guard improvement (.established, .established, .negated) == (.established, .negated)
#guard improvement (.established, .negated, .established) == (.negated, .established)
#guard improvement (.undetermined, .established, .established) == (.undetermined, .undetermined)

private def security := establishSocialSecurity.model.expected
#guard security.duty.effect == .duty
#guard security.duty.activeStatus .established == .established
#guard security.suitability .established .negated == .negated
#guard security.suitability .established .undetermined == .undetermined
