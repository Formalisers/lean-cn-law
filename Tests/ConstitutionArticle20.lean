import CnLaw.Semantics.Constitution.GeneralPrinciples.ScienceAndTechnology

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.ScienceAndTechnology

private def sentences := article20.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

private def model := scienceAndTechnology.model.expected
#guard model.naturalScience != model.socialScience
#guard model.scienceKnowledge != model.technicalKnowledge
#guard model.awardPolicy.effect == .duty
#guard model.awardPolicy.activeStatus .undetermined == .undetermined
#guard model.awardTarget .established .negated == .established
#guard model.awardTarget .negated .established == .established
#guard model.awardTarget .negated .undetermined == .undetermined
#guard model.awardTarget .negated .negated == .negated
