import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

open CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.EthnicRelations

/-! Edition, scope and semantic boundary regressions for Article 4. -/
namespace CnLaw.ConstitutionArticle4Checks

private def retained : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

private def sourceSentence (edition : Edition) (ordinal : Nat) :=
  (editionFamily.reference? edition).bind fun ref =>
    CnLaw.Generated.Constitution.RetainedParagraphs.fullStopSentenceAt? ref 4 1 ordinal

#guard retained.all fun edition =>
  let rows := article4.reviewProjection.sentences.filter fun row =>
    row.source.provision.paragraph == "1" &&
    (editionFamily.reference? edition).any fun e => e.key == row.source.provision.edition
  ([0, 1, 2].filterMap (sourceSentence edition ·)) == rows.map (·.source)

#guard (sourceSentence .amended2018 3).isNone
#guard (sourceSentence .amended1980 1).isNone

private def relationQualities (e : Edition) :=
  (protectionAndRelations.modelAt e).map fun model => model.expected.2.2.2.2.2

#guard retained.all fun era =>
  relationQualities era == some ([protectionAndRelations.equal, protectionAndRelations.unity,
    protectionAndRelations.aid] ++
    (if era == .amended2018 then [protectionAndRelations.harmony] else []))

#guard (protectionAndRelations.modelAt .amended2018).any fun model =>
  let (state, (act, groups, scope, goods), (actions, communities, relations, _)) := model.expected
  state == ethnicEquality.state && act == protectionAndRelations.protect &&
  groups == protectionAndRelations.minority && scope == protectionAndRelations.lawful &&
  goods == [protectionAndRelations.rights, protectionAndRelations.interests] &&
  actions == [protectionAndRelations.maintain, protectionAndRelations.develop] &&
  communities == ethnicEquality.community && relations == protectionAndRelations.relation

-- The corpus excerpt must be exactly the one selected by the retained tree.
#guard (ArticleSentence.atRetainedTreeWith? `wrong editionFamily
  protectionAndRelations.retainedSyntax
  (fun edition => (protectionAndRelations.readingAt edition).map fun r =>
    { r with source := (sourceSentence edition 0).getD r.source })
  protectionAndRelations.retainedSource.evaluate .amended2018).isNone

private def prohibitions := ethnicConductBans.model.expected

#guard prohibitions.targetedRule.activeStatus
  (.established, .established, .established, .negated) == .established
#guard prohibitions.targetedRule.activeStatus
  (.established, .established, .negated, .established) == .established
#guard prohibitions.targetedRule.activeStatus
  (.established, .undetermined, .established, .negated) == .undetermined
#guard prohibitions.targetedRule.activeStatus
  (.negated, .established, .established, .established) == .negated
#guard prohibitions.divisionRule.activeStatus
  (.established, .established, .negated) == .established
#guard prohibitions.divisionRule.activeStatus
  (.established, .negated, .established) == .established
#guard prohibitions.divisionRule.activeStatus
  (.established, .undetermined, .negated) == .undetermined
#guard prohibitions.divisionRule.activeStatus
  (.established, .negated, .negated) == .negated
#guard match prohibitions.divisionRule.conclusion (.established, .negated, .established) with
  | .ok .prohibition => true
  | _ => false

#guard minorityDevelopment.model.expected.state == ethnicEquality.state
#guard minorityDevelopment.model.expected.groups == protectionAndRelations.minority
#guard minorityDevelopment.model.expected.economic != minorityDevelopment.model.expected.cultural

private def rows := article4.reviewProjection.sentences
#guard rows.length == 42
#guard retained.all fun edition =>
  let actual := rows.filter fun row =>
    (editionFamily.reference? edition).any fun e => row.source.provision.edition == e.key
  actual.map (·.source.provision.paragraph) == ["1", "1", "1", "2", "3", "3", "4"] &&
  actual.all (fun row => String.join row.tree.tokens == row.source.quotation)

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  row.tree.subtrees.any fun node => String.join ((PhraseStructure.Tree.terminals node).map (·.2)) == whole &&
    parts.all (fun part => node.children.any fun child => String.join ((PhraseStructure.Tree.terminals child).map (·.2)) == part)

#guard (rows.filter (fun row => row.source.provision.paragraph == "2")).all fun row =>
  childrenHave row row.source.quotation ["根据各少数民族的特点和需要", "帮助各少数民族地区加速经济和文化的发展"] &&
  childrenHave row "加速经济和文化的发展" ["加速", "经济和文化的发展"] &&
  childrenHave row "经济和文化的发展" ["经济和文化的", "发展"]

#guard (rows.filter (fun row => row.source.provision.paragraph == "4")).all fun row =>
  childrenHave row "都有使用和发展自己的语言文字的自由" ["都", "有", "使用和发展自己的语言文字的自由"] &&
  childrenHave row "都有保持或者改革自己的风俗习惯的自由" ["都", "有", "保持或者改革自己的风俗习惯的自由"] &&
  childrenHave row "自己的语言文字" ["自己的", "语言文字"] &&
  childrenHave row "自己的风俗习惯" ["自己的", "风俗习惯"]

open CnLaw.Semantics.Constitution.LocalOrgans (Unit autonomousOrganRole)
private def autonomy := regionalAutonomy.model.expected
private def constituentState := autonomousAreasInState.model.expected
#guard (ethnicEquality.equalStandingFor
  (fun _ category => if category == ethnicEquality.community then .established else .undetermined)
  ⟨"test.groupA"⟩).any (fun relation =>
    relation.subject == ⟨"test.groupA"⟩ && relation.property == ethnicEquality.relation)
#guard (ethnicEquality.equalStandingFor (fun _ _ => .undetermined) ⟨"test.groupA"⟩).isNone
#guard (autonomousAreasInState.partOfState).any (fun relation =>
  relation.participants true == .inl constituentState.classifiedAreas &&
  relation.participants false == .inr constituentState.state &&
  relation.property == (constituentState.relation, autonomousAreasInState.separation, false))
#guard constituentState.state == ethnicEquality.state
#guard constituentState.classifiedAreas ==
  [Unit.autonomousRegion, Unit.autonomousPrefecture, Unit.autonomousCounty]
#guard !(constituentState.classifiedAreas.contains Unit.ethnicTownship)
#guard autonomy.organRole == autonomousOrganRole.expected
#guard autonomy.establish != autonomy.autonomyPower
-- The territorial argument is a locus, not the organizational authority.
#guard regionalAutonomy.autonomyAtPlace.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  [(.inl autonomy.place, .inr (.inl autonomy.autonomy), autonomy.implement),
   (.inl autonomy.place, .inr (.inr autonomy.organRole), autonomy.establish),
   (.inl autonomy.place, .inr (.inl autonomy.autonomyPower), autonomy.exercise)]

#guard minorityDevelopment.assistance.participants true == .inl minorityDevelopment.state
#guard minorityDevelopment.assistance.participants false == .inr minorityDevelopment.beneficiaries
#guard minorityDevelopment.assistance.property ==
  (minorityDevelopment.assist, protectionAndRelations.minority,
    [minorityDevelopment.features, minorityDevelopment.needs])
#guard minorityDevelopment.developmentPurpose.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  [(.inl minorityDevelopment.beneficiaries, .inr minorityDevelopment.economic,
    (minorityDevelopment.speedUp, minorityDevelopment.development)),
   (.inl minorityDevelopment.beneficiaries, .inr minorityDevelopment.cultural,
    (minorityDevelopment.speedUp, minorityDevelopment.development))]


#guard ethnicConductBans.targetedStatus .established (fun key =>
  if key == ethnicConductBans.protectedCommunity || key == ethnicConductBans.discrimination
  then .established else .negated) == .established
#guard ethnicConductBans.targetedStatus .established (fun key =>
  if key == ethnicConductBans.protectedCommunity then .established
  else if key == ethnicConductBans.discrimination then .undetermined else .negated) == .undetermined
#guard ethnicConductBans.targetedStatus .established (fun key =>
  if key == ethnicConductBans.protectedCommunity || key == ethnicConductBans.causing
  then .established else .negated) == .negated
#guard ethnicConductBans.divisionStatus .established (fun key object =>
  if key == ethnicConductBans.causing && object == ethnicConductBans.divisionTarget
  then .established else .negated) == .established
#guard ethnicConductBans.divisionStatus .established (fun key object =>
  if key == ethnicConductBans.causing && object == ethnicConductBans.unityTarget
  then .established else .negated) == .negated
#guard ethnicConductBans.divisionStatus .established (fun key _ =>
  if key == ethnicConductBans.discrimination then .established else .negated) == .negated

private def freedoms := culturalFreedoms.model.expected
#guard freedoms.languageOwner == freedoms.holders && freedoms.customsOwner == freedoms.holders
#guard freedoms.languageFreedom != freedoms.customsFreedom
#guard freedoms.useLanguage != freedoms.developLanguage
#guard freedoms.retainCustoms != freedoms.reformCustoms

private def terms (entries : List CnLaw.Syntax.Terminology.Entry) :=
  (entries.filter (·.declaresTerm)).map (·.spelling)

#guard (terms ethnicEquality.termEntries).contains "民族"
#guard (terms (protectionAndRelations.termOccurrencesAt .enacted1982)).contains "少数民族"
#guard (terms ethnicConductBans.termEntries).contains "民族团结"
#guard (terms ethnicConductBans.termEntries).contains "民族分裂"
#guard !(terms ethnicConductBans.termEntries).contains "分裂"
#guard ["区域自治", "自治机关", "自治权"].all (terms regionalAutonomy.termEntries).contains
#guard !(terms regionalAutonomy.termEntries).contains "自治"
#guard (terms autonomousAreasInState.termEntries).contains "民族自治地方"

-- Same subject category, but separate holders and their own objects.
private def freedomEndpoints (holder : CnLaw.Objects.ObjectId) :=
  (culturalFreedoms.freedomsFor
      (fun h category => if h == holder && category == freedoms.holders then .established else .undetermined) holder).map (·.map fun r =>
    (r.participants true, r.participants false, r.property))

#guard freedomEndpoints ⟨"test.groupA"⟩ == some [
  (.inl ⟨"test.groupA"⟩, .inr (⟨"test.groupA"⟩, culturalFreedoms.languageScript),
    (freedoms.languageFreedom, [freedoms.useLanguage, freedoms.developLanguage])),
  (.inl ⟨"test.groupA"⟩, .inr (⟨"test.groupA"⟩, culturalFreedoms.customaryPractice),
    (freedoms.customsFreedom, [freedoms.retainCustoms, freedoms.reformCustoms]))]
#guard (freedomEndpoints ⟨"test.groupB"⟩).any (·.all fun (_, target, _) =>
  target.getRight?.any (·.1 == ⟨"test.groupB"⟩))
#guard (culturalFreedoms.freedomsFor (fun _ _ => .undetermined) ⟨"test.groupA"⟩).isNone
#guard (culturalFreedoms.freedomsFor (fun _ _ => .negated) ⟨"test.groupA"⟩).any List.isEmpty

private def constituentQuery := culturalFreedoms.freedomForConstituent
private def knownGroup : CnLaw.Objects.ObjectId := ⟨"test.groupC"⟩
#guard [culturalFreedoms.languageFacet, culturalFreedoms.writingFacet].all (fun key =>
  constituentQuery (fun _ _ => .established) knownGroup key ==
    some [freedoms.useLanguage, freedoms.developLanguage])
#guard [culturalFreedoms.customFacet, culturalFreedoms.practiceFacet].all (fun key =>
  constituentQuery (fun _ _ => .established) knownGroup key ==
    some [freedoms.retainCustoms, freedoms.reformCustoms])
#guard constituentQuery (fun _ _ => .undetermined) knownGroup culturalFreedoms.writingFacet == none
#guard constituentQuery (fun _ _ => .established) knownGroup ⟨"foreign-facet"⟩ == none

end CnLaw.ConstitutionArticle4Checks
