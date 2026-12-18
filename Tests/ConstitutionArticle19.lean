import CnLaw.Semantics.Constitution.GeneralPrinciples.Education

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.Education

private def sentences := article19.reviewProjection.sentences
#guard sentences.length == 30
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard [1, 2, 3, 4, 5].all fun p => (sentences.filter (·.source.provision.paragraph == toString p)).length == 6
#guard developEducation.model.expected.modality == .duty
#guard educationalStages.model.expected.modality == .duty

private def stages := educationalStages.model.expected
#guard [stages.compulsoryPrimary, stages.secondary, stages.vocational, stages.higher, stages.preschool].eraseDups.length == 5

private def participants := widerEducation.model.expected.participants
#guard participants (.negated, .negated, .established, .negated) == .established
#guard participants (.negated, .negated, .negated, .undetermined) == .undetermined
#guard participants (.negated, .negated, .negated, .negated) == .negated

private def support := encourageSocialEducation.model.expected.support
#guard support.effect == .purpose
#guard support.activeStatus (.established, .negated, .established, .negated, .established) == .established
#guard support.activeStatus (.established, .negated, .negated, .established, .undetermined) == .undetermined
#guard support.activeStatus (.established, .established, .negated, .negated, .negated) == .negated
#guard promotePutonghua.model.expected.promotion == .duty
