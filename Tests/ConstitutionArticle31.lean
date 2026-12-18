import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.OrganizationAuthority (npcOrgId)

private def sentences := article31.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

#guard establishSpecialRegion.model.expected.modality == .power
#guard establishSpecialRegion.region == .specialAdministrativeRegion
#guard prescribeSpecialRegionSystem.model.expected.region == establishSpecialRegion.region
#guard prescribeSpecialRegionSystem.legislator == .organization npcOrgId

#guard specialRegionEstablishment .undetermined == .undetermined
#guard specialRegionEstablishment .negated == .negated
#guard specialRegionSystem npcOrgId .law .established == .established
#guard specialRegionSystem npcOrgId .law .undetermined == .undetermined
#guard specialRegionSystem ⟨"not-npc"⟩ .law .established == .negated
#guard prescribeSpecialRegionSystem.model.expected.path (.established, .negated, .established) == .negated
#guard directSubdivision .specialAdministrativeRegion .county .established == .undetermined

-- The lower-level archived source used by Article 95/96 models agrees with
-- Article 31's two author-tree sentences in the very same version and paragraph.
private def related31 (sources : List LawSource.SourceText) :=
  (sources.filter (fun s => s.provision.article == .ordinary 31)).map
    (fun s => (s.provision.registeredKey?, s.quotation))

#guard related31 constitutionalLevelBinding.supporting == related31 [specialRegion.reading.source]
#guard related31 requiredLocalClassBinding.supporting == related31 [specialRegion.reading.source]
#guard article31.reviewProjection.sentences.all (fun row =>
  ((editionFamily.namedReferences.find? (·.reference.key == row.source.provision.edition))
    >>= fun version => CnLaw.Generated.Constitution.RetainedParagraphs.sourceAt?
      version.reference 31 1).any (fun paragraph =>
        paragraph.quotation ==
          String.join ((sentences.filter (·.source.provision.edition == row.source.provision.edition)).map
            (·.source.quotation))))

private def establishment := establishSpecialRegion.model.expected.establishment
#guard establishment establishSpecialRegion.state .specialAdministrativeRegion
  (fun basis => if basis == establishSpecialRegion.requirement then .undetermined else .negated)
  == .undetermined
#guard establishment establishSpecialRegion.state .province (fun _ => .established) == .negated
#guard establishment ⟨"other"⟩ .specialAdministrativeRegion (fun _ => .established) == .negated

private def regimePath := prescribeSpecialRegionSystem.model.expected.legislativePath
#guard regimePath (.organization npcOrgId) .specialAdministrativeRegion prescribeSpecialRegionSystem.law
  (fun key => if key == prescribeSpecialRegionSystem.circumstances then .established else .negated)
  == .established
#guard regimePath (.organization npcOrgId) .specialAdministrativeRegion prescribeSpecialRegionSystem.law
  (fun key => if key == establishSpecialRegion.requirement then .established else .undetermined)
  == .undetermined
#guard regimePath (.organization npcOrgId) .county prescribeSpecialRegionSystem.law (fun _ => .established)
  == .negated
#guard establishSpecialRegion.termEntries.any (fun e => e.declaresTerm && e.spelling == "特别行政区")
#guard prescribeSpecialRegionSystem.termEntries.any (fun e =>
  !e.declaresTerm && e.spelling == "特别行政区")
