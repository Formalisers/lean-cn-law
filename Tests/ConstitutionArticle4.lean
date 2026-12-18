import CnLaw.Semantics.Constitution.GeneralPrinciples.EthnicRelations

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

open CnLaw.Semantics.Constitution.LocalOrgans (Unit autonomousOrganRole)
private def autonomy := regionalAutonomy.model.expected
private def constituentState := autonomousAreasInState.model.expected
#guard constituentState.state == ethnicEquality.state
#guard constituentState.classifiedAreas ==
  [Unit.autonomousRegion, Unit.autonomousPrefecture, Unit.autonomousCounty]
#guard !(constituentState.classifiedAreas.contains Unit.ethnicTownship)
#guard autonomy.organRole == autonomousOrganRole.expected
#guard autonomy.establish != autonomy.autonomyPower

private def freedoms := culturalFreedoms.model.expected
#guard freedoms.languageOwner == freedoms.holders && freedoms.customsOwner == freedoms.holders
#guard freedoms.languageFreedom != freedoms.customsFreedom
#guard freedoms.useLanguage != freedoms.developLanguage
#guard freedoms.retainCustoms != freedoms.reformCustoms

end CnLaw.ConstitutionArticle4Checks
