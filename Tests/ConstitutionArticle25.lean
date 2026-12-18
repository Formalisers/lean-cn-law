import CnLaw.Semantics.Constitution.GeneralPrinciples.PopulationPolicy

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.PopulationPolicy

private def sentences := article25.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

private def model := populationPolicy.model.expected
#guard model.modality == .purpose
#guard model.populationGrowth != model.developmentPlan
#guard model.policy != model.developmentPlan
#guard model.alignment (.established, .established, .established) == .established
#guard model.alignment (.established, .established, .undetermined) == .undetermined
#guard model.alignment (.established, .undetermined, .established) == .undetermined
#guard model.alignment (.established, .established, .negated) == .negated
