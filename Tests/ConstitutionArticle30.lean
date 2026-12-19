import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.LocalOrgans

private def sentences := article30.reviewProjection.sentences
#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1.1")).length == 0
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

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2, 3].all fun p =>
      let rs := sentences.filter (fun row => row.source.provision.edition == ref.key &&
        row.source.provision.paragraph == toString p)
      (sourceAt? ref 30 p).any fun src =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)
#guard printedDivisionParts ==
  ["中华人民共和国的行政区域划分如下：", "（一）全国分为省、自治区、直辖市；",
   "（二）省、自治区分为自治州、县、自治县、市；", "（三）县、自治县分为乡、民族乡、镇。"]
#guard String.join printedDivisionParts == divisionOutline.model.quotation
#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun r =>
  r.tree.children.length == 4 && String.join r.tree.tokens == String.join printedDivisionParts
#guard ["自治区", "直辖市", "自治州", "自治县", "民族乡"].all fun term =>
  divisionOutline.termEntries.any (fun entry => entry.declaresTerm && entry.spelling == term)

#guard subdivisionFor .city .county (fun condition =>
  if condition == cityDivision.qualifiedCity then .undetermined else .established) == .undetermined
#guard subdivisionFor .city .county (fun condition =>
  if condition == cityDivision.qualifiedCity then .established else .negated) == .established
#guard subdivisionFor .municipality .county (fun _ => .negated) == .established

#guard divisionOutline.nationalPartition.1 == 1
#guard divisionOutline.nationalPartition.2.1 == divisionOutline.state
#guard divisionOutline.provincialPartition.1 == 2
#guard divisionOutline.countyPartition.1 == 3
#guard divisionOutline.targetTerritories.2.1 == divisionOutline.nationalPartition.2.1
#guard cityDivision.municipalRule.2 == [.municipalDistrict, .county]
#guard prefectureDivision.prefectureRule.2.1 == .autonomousPrefecture
#guard autonomousAreas.placeKind.property.1 == autonomousAreas.ethnic
