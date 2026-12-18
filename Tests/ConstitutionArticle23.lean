import CnLaw.Semantics.Constitution.GeneralPrinciples.ProfessionalTalent

open CnLaw
open CnLaw.Semantics.Constitution.ProfessionalTalent

private def sentences := article23.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

private def policy := developTalent.model.expected
#guard policy.modality == .duty
#guard policy.referent == policy.intellectuals
#guard policy.referent != policy.professionals
#guard policy.conditions != policy.role
