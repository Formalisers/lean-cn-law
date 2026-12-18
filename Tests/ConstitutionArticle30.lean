import CnLaw.Semantics.Constitution.GeneralPrinciples.AdministrativeDivisions

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans

private def sentences := article30.reviewProjection.sentences
#guard sentences.length == 42
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1.1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12
#guard firstLevelUnits == [.province, .autonomousRegion, .municipality]
#guard firstParagraphEdges.length == 17
#guard secondParagraphEdges.expected.length == 7
#guard directSubdivision .city .county .undetermined == .undetermined
#guard directSubdivision .city .county .established == .established
#guard directSubdivision .city .county .negated == .negated
#guard directSubdivision .municipality .municipalDistrict .undetermined == .established
#guard directSubdivision .autonomousPrefecture .autonomousPrefecture .established == .negated
#guard !ethnicAutonomousAreas.contains .ethnicTownship
