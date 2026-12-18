import CnLaw.Semantics.Constitution.GeneralPrinciples.SpecialAdministrativeRegions
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.OrganizationAuthority (npcOrgId)

private def sentences := article31.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

#guard establishSpecialRegion.model.expected.modality == .power
#guard establishSpecialRegion.model.expected.region == .specialAdministrativeRegion
#guard prescribeSpecialRegionSystem.model.expected.region == establishSpecialRegion.model.expected.region
#guard prescribeSpecialRegionSystem.model.expected.legislator == .organization npcOrgId

#guard specialRegionEstablishment .undetermined == .undetermined
#guard specialRegionEstablishment .negated == .negated
#guard specialRegionSystem npcOrgId .law .established == .established
#guard specialRegionSystem npcOrgId .law .undetermined == .undetermined
#guard specialRegionSystem ⟨"not-npc"⟩ .law .established == .negated
#guard prescribeSpecialRegionSystem.model.expected.path (.established, .negated, .established) == .negated
#guard directSubdivision .specialAdministrativeRegion .county .established == .undetermined
