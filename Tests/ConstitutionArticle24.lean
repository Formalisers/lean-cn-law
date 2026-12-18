import CnLaw.Semantics.Constitution.GeneralPrinciples.CivicEducation

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.CivicEducation

private def sentences := article24.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def civic := buildCivicCulture.model.expected
#guard civic.modality == .duty
#guard civic.communityMeasures (.established, .established, .negated, .established) == .established
#guard civic.communityMeasures (.established, .negated, .established, .established) == .established
#guard civic.communityMeasures (.undetermined, .established, .established, .established) == .undetermined

#guard (civicAdvocacy.modelAt .amended2004).any (fun m => m.expected.2.1.isNone && m.expected.2.2 == .purpose)
#guard (civicAdvocacy.modelAt .amended2018).any (fun m =>
  m.expected.2.1 == some civicAdvocacy.coreValues && m.expected.2.2 == .purpose)
