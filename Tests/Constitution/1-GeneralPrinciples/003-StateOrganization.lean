import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»

/-! Verify Article 3's six registered editions, the 2018 addition of the
supervision commission, the shared-subject syntax and the typed values used by
the syntax tree. This checks the entry and its generated projections, not the
validity of the constitutional text or any concrete exercise of power. -/
namespace CnLaw.ConstitutionArticle3Checks

open CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateInstitutions
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans

private def firstQuotation := "中华人民共和国的国家机构实行民主集中制的原则。"
private def secondQuotation :=
  "全国人民代表大会和地方各级人民代表大会都由民主选举产生，对人民负责，受人民监督。"
private def oldThirdQuotation :=
  "国家行政机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"
private def currentThirdQuotation :=
  "国家行政机关、监察机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"
private def fourthQuotation :=
  "中央和地方的国家机构职权的划分，遵循在中央的统一领导下，充分发挥地方的主动性、积极性的原则。"

private def editions :=
  ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14", "2018-03-11"]

private def rows := article3.reviewProjection.sentences

private def quotationsFor (edition : String) : List String :=
  [firstQuotation, secondQuotation,
    if edition == "2018-03-11" then currentThirdQuotation else oldThirdQuotation,
    fourthQuotation]

#guard rows.length == 24
#guard editions.all fun edition =>
  ((rows.filter (·.source.provision.edition == edition)).map (·.source.quotation)) ==
    quotationsFor edition
#guard rows.all fun row => String.join row.tree.tokens == row.source.quotation
#guard (rows.map fun row => row.source.provision.paragraph) ==
  (editions.flatMap fun _ => ["1", "2", "3", "4"])
#guard (rows.filter (·.source.provision.paragraph == "3")).all fun row =>
  row.source.quotation ==
    (if row.source.provision.edition == "2018-03-11" then currentThirdQuotation else oldThirdQuotation)
#guard (rows.filter (·.source.quotation == currentThirdQuotation)).all fun row =>
  row.source.provision.edition == "2018-03-11" && row.tree.tokens.contains "监察机关"
#guard (rows.filter (·.source.quotation == oldThirdQuotation)).all fun row =>
  row.source.provision.edition != "2018-03-11" && !(row.tree.tokens.contains "监察机关")

private def spansOf (row : SentenceProjection) (text : String) :=
  row.tree.constituentSpans.filter fun part =>
    ((row.source.quotation.drop part.span.1).take (part.span.2 - part.span.1)).toString == text

private def siblings (row : SentenceProjection) (a b : String) : Bool :=
  (spansOf row a).any fun left => left.parent.isSome &&
    (spansOf row b).any (fun right => left.parent == right.parent)

private def secondRows := rows.filter (·.source.quotation == secondQuotation)

-- The two organ names share the same subject and the three consequence phrases
-- are coordinated predications, not three separate subjects.
#guard secondRows.all fun row =>
  siblings row "全国人民代表大会" "地方各级人民代表大会" &&
  siblings row "由民主选举产生" "对人民负责" &&
  siblings row "由民主选举产生" "受人民监督" &&
  siblings row "对人民负责" "受人民监督" &&
  !siblings row "对人民负责" "产生"

private def markerCount (row : SentenceProjection) (group marker : String) (count : Nat) : Bool :=
  (spansOf row group).any fun whole =>
    whole.phrase && ((spansOf row marker).filter (fun leaf =>
      !leaf.phrase && leaf.parent == some whole.id)).length == count

#guard secondRows.all fun row =>
  markerCount row "都由民主选举产生，对人民负责，受人民监督" "，" 2
#guard (rows.filter (·.source.provision.paragraph == "3")).all fun row =>
  markerCount row "都由人民代表大会产生，对它负责，受它监督" "，" 2

private def fourthRows := rows.filter (·.source.quotation == fourthQuotation)

-- The leadership phrase attaches to the exercise, not directly to the
-- principle noun or to each object. The broader allocation reading is visible
-- only as a syntax candidate and supplies no separate authority.
#guard fourthRows.length == 6
#guard fourthRows.all fun row =>
  markerCount row "在中央的统一领导下" "在" 1 &&
  markerCount row "在中央的统一领导下" "下" 1 &&
  markerCount row "主动性、积极性" "、" 1 &&
  siblings row "在中央的统一领导下" "充分发挥地方的主动性、积极性" &&
  !siblings row "在中央的统一领导下" "原则" &&
  siblings row "在中央的统一领导下，充分发挥地方的主动性、积极性的" "原则" &&
  siblings row "地方的" "主动性、积极性" &&
  !siblings row "地方的主动性、积极性" "在中央的统一领导下" &&
  row.tree.subtrees.any fun part =>
    part.value.cat.review.any fun review =>
      review.scope.any fun entry => entry.1 == "句法候选（非默认）"

example : centralLocalDivision.leadershipScope =
  (⟨centralLocalDivision.localExercise, centralLocalDivision.centralLeadership⟩ :
    CnLaw.Objects.PropertyAttribution CnLaw.Objects.ObjectId CnLaw.Objects.ObjectId) := rfl
example : centralLocalDivision.leadershipScope ≠
  (⟨centralLocalDivision.division, centralLocalDivision.centralLeadership⟩ :
    CnLaw.Objects.PropertyAttribution CnLaw.Objects.ObjectId CnLaw.Objects.ObjectId) := by
  intro equal
  have target := congrArg CnLaw.Objects.PropertyAttribution.subject equal
  exact (by decide : centralLocalDivision.localExercise ≠ centralLocalDivision.division) target

#guard democraticCentralism.model.expected.subject == stateNature.subject
#guard democraticCentralism.model.expected.organs ==
  (⟨"cn.constitution.art3.stateOrgans"⟩ : CnLaw.Objects.ObjectId)
#guard democraticCentralism.model.expected.implementation ==
  (⟨"cn.constitution.art3.implementDemocraticCentralism"⟩ : CnLaw.Objects.ObjectId)
#guard democraticCentralism.model.expected.principle ==
  (⟨"cn.constitution.democraticCentralism"⟩ : CnLaw.Objects.ObjectId)

private def firstRows := rows.filter (·.source.quotation == firstQuotation)
#guard firstRows.all fun row =>
  siblings row "中华人民共和国的国家机构" "实行民主集中制的原则" &&
  siblings row "中华人民共和国的" "国家机构" &&
  siblings row "民主集中制的" "原则"

#guard democraticCentralism.principleRelation.participants true == .inl democraticCentralism.organs
#guard democraticCentralism.principleRelation.participants false == .inr democraticCentralism.principle
#guard democraticCentralism.principleRelation.property == democraticCentralism.implementation

#guard representativeOrigin.model.expected.quantifier == .universal
#guard representativeOrigin.representativeOrgans == powerOrgans.organs
#guard representativeOrigin.representativeOrgans ==
  [.organization npcOrgId, .organizationType localCongressType]
#guard representativeOrigin.model.expected.people == popularSovereignty.holder
#guard representativeOrigin.model.expected.election ==
  (⟨"cn.constitution.art3.democraticElection"⟩ : CnLaw.Objects.ObjectId)
#guard representativeOrigin.model.expected.accountability ==
  (⟨"cn.constitution.art3.accountableToPeople"⟩ : CnLaw.Objects.ObjectId)
#guard representativeOrigin.model.expected.supervision ==
  (⟨"cn.constitution.art3.supervisedByPeople"⟩ : CnLaw.Objects.ObjectId)

#guard representativeOrigin.supervisingPeople == representativeOrigin.people

private abbrev ThirdRoleReader :=
  ClauseTree CnLaw.LegalModel.ReviewTypeBinding →
    Option (Option (CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId →
      CnLaw.Objects.PropertyAttribution CnLaw.Objects.ObjectId CnLaw.Objects.ObjectId))

private def article3RoleReaders : List ThirdRoleReader :=
  [stateOrganAccountability.formationByAtNode, stateOrganAccountability.responsibilityTowardsAtNode,
    stateOrganAccountability.oversightThroughAtNode]

private def withThirdQuantifier (q : Option CnLaw.LegalModel.ScopeQuantifier)
    (roles : List ThirdRoleReader := article3RoleReaders) :=
  match (stateOrganAccountability.retainedSyntax .amended2018).join with
  | none => none
  | some tree =>
    let source := RetainedSource.binaryRelations
      (fun (edition : CnLaw.Semantics.Constitution.Edition) =>
        (stateOrganAccountability.readingAt edition).map (fun (r : CnLaw.LegalModel.ConceptReading) => r.source))
      "测试" "只替换量词，保持机关类别、端点和谓词不变。"
      [stateOrganAccountability.administrationAtNode, stateOrganAccountability.supervisionCommissionAtNode,
        stateOrganAccountability.courtAtNode, stateOrganAccountability.procuratorateAtNode]
      stateOrganAccountability.congressCategoryAtNode
      [stateOrganAccountability.formationAtNode, stateOrganAccountability.accountabilityAtNode,
        stateOrganAccountability.supervisionAtNode]
      [stateOrganAccountability.pronounResponsibleAtNode, stateOrganAccountability.pronounSupervisedAtNode]
      (some (fun _ => some q)) roles
    source.evaluate .amended2018 tree

#guard (withThirdQuantifier (some .universal)).any (·.length == 12)
#guard (withThirdQuantifier (some .existential)).isNone
#guard (withThirdQuantifier none).isNone
#guard (withThirdQuantifier (some .universal) [stateOrganAccountability.formationByAtNode]).isNone
#guard (withThirdQuantifier (some .universal)
  [stateOrganAccountability.formationByAtNode, (fun _ => some none),
    stateOrganAccountability.oversightThroughAtNode]).isNone


-- The optional typed word is bound once, and is not available in earlier
-- editions merely because its stable declaration exists.
#guard ((stateOrganAccountability.retainedSyntax .enacted1982).join.bind
  stateOrganAccountability.supervisionCommissionAtNode) == some none
#guard ((stateOrganAccountability.retainedSyntax .amended2018).join.bind
  stateOrganAccountability.supervisionCommissionAtNode) == some (some supervisionType)
#guard ((stateOrganAccountability.retainedSyntax .amended2018).join.bind
  stateOrganAccountability.pronounSupervisedAtNode) ==
    some (some stateOrganAccountability.congressCategory)

#guard (stateOrganAccountability.modelAt .enacted1982).map (fun row => (row.expected.filterMap (fun rel => (rel.participants true).getLeft?)).eraseDups) ==
  some [stateAdministrativeType, peopleCourtType, peopleProcuratorateType]
#guard (stateOrganAccountability.modelAt .amended2018).map (fun row => (row.expected.filterMap (fun rel => (rel.participants true).getLeft?)).eraseDups) ==
  some [stateAdministrativeType, supervisionType, peopleCourtType, peopleProcuratorateType]
#guard (stateOrganAccountability.modelAt .enacted1982).any (fun row => row.expected.length == 9)
#guard (stateOrganAccountability.modelAt .amended2018).any (fun row =>
  row.expected.length == 12 &&
  row.expected.all (fun rel => rel.participants false == .inr stateOrganAccountability.congressCategory) &&
  (row.expected.map (·.property)).eraseDups.length == 3)
#guard (stateOrganAccountability.modelAt .amended1980).isNone
-- One category was inserted; no real endpoint or existing norm changes.
private def accountabilityEdges (edition : CnLaw.Semantics.Constitution.Edition) :=
  ((stateOrganAccountability.modelAt edition).map fun row =>
    row.expected.map fun rel => (rel.participants true, rel.participants false, rel.property)).getD []

private def earlyAccountability := accountabilityEdges .amended2004
private def revisedAccountability := accountabilityEdges .amended2018
#guard earlyAccountability.eraseDups.length == 9
#guard revisedAccountability.eraseDups.length == 12
#guard revisedAccountability.filter (·.1 != .inl supervisionType) == earlyAccountability
#guard revisedAccountability.filter (·.1 == .inl supervisionType) ==
  ([stateOrganAccountability.formation, stateOrganAccountability.accountability,
      stateOrganAccountability.supervision].map fun mode =>
    (.inl supervisionType, .inr stateOrganAccountability.congressCategory, mode))


#guard fourthRows.all fun row => siblings row "中央和地方的" "国家机构"
#guard centralLocalDivision.leadingTier == centralLocalDivision.centralTier
#guard centralLocalDivision.localActor == centralLocalDivision.localTier
#guard article3.reviewProjection.sentences.filter (fun row => row.source.quotation == secondQuotation)
    |>.all (fun row =>
      siblings row "地方各级" "人民代表大会" && siblings row "各" "级")
#guard representativeOrganActors.expected ==
  [representativeOrigin.npcOrgans, representativeOrigin.localCongress]
#guard representativeOrigin.representativeLocalLevel == powerOrgans.localLevel
#guard representativeOrigin.representativeLocalLevels.1 == powerOrgans.localLevels.1
#guard representativeOrigin.representativeLocalLevels.2 == powerOrgans.localLevels.2
#guard centralLocalDivision.localTier == powerOrgans.localLevel
#guard centralLocalDivision.organsInDivision == democraticCentralism.organs
#guard centralLocalDivision.exerciseExtent.subject == centralLocalDivision.localExercise
#guard centralLocalDivision.exerciseExtent.property == centralLocalDivision.extent
#guard centralLocalDivision.allocationRule.participants true == .inl centralLocalDivision.division
#guard centralLocalDivision.allocationRule.participants false == .inr centralLocalDivision.divisionPrinciple
#guard centralLocalDivision.allocationRule.property == centralLocalDivision.compliance

#guard centralLocalDivision.model.expected.centralLocalOrgans ==
  (⟨"cn.constitution.art3.centralAndLocalStateOrgans"⟩ : CnLaw.Objects.ObjectId)
#guard centralLocalDivision.model.expected.division ==
  (⟨"cn.constitution.art3.divisionOfFunctionsAndPowers"⟩ : CnLaw.Objects.ObjectId)
#guard centralLocalDivision.model.expected.centralLeadership ==
  (⟨"cn.constitution.art3.centralUnifiedLeadership"⟩ : CnLaw.Objects.ObjectId)
#guard centralLocalDivision.model.expected.localInitiative ==
  (⟨"cn.constitution.art3.localInitiative"⟩ : CnLaw.Objects.ObjectId)
#guard centralLocalDivision.model.expected.localEnthusiasm ==
  (⟨"cn.constitution.art3.localEnthusiasm"⟩ : CnLaw.Objects.ObjectId)
#guard centralLocalDivision.model.expected.divisionPrinciple ==
  (⟨"cn.constitution.art3.centralLocalDivisionPrinciple"⟩ : CnLaw.Objects.ObjectId)

-- The expected identifiers are independent of the slots being checked.
private def accountabilityRolesStable (edition : CnLaw.Semantics.Constitution.Edition) : Bool :=
  (stateOrganAccountability.modelAt edition).any fun row =>
    (row.expected.map (·.property.key)).eraseDups ==
      ["cn.constitution.art3.formedByCongress",
       "cn.constitution.art3.accountableToCongress",
       "cn.constitution.art3.supervisedByCongress"]

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993, .amended1999,
  .amended2004, .amended2018].all accountabilityRolesStable

-- The author tree drives all three predicates, with the distinct right endpoint
-- for formation and the correct People's reference for each later predicate.
#guard representativeOrigin.representativeRelations.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  representativeOrigin.representativeOrgans.flatMap (fun organ =>
    [(.inl organ, .inr representativeOrigin.election, representativeOrigin.elected),
     (.inl organ, .inr representativeOrigin.people, representativeOrigin.accountability),
     (.inl organ, .inr representativeOrigin.supervisingPeople, representativeOrigin.supervision)])
#guard representativeOrganRelations.expected ==
  [.democraticallyElected, .accountableToPeople, .supervisedByPeople]
#guard representativeOrganActors.expected == powerOrgans.organs

-- The current article 3(3) relationship roles cannot collapse into the
-- second paragraph's distinct relations to the people.
#guard (stateOrganAccountability.modelAt .amended2018).any (fun row =>
  row.expected.all (fun rel =>
    rel.property != representativeOrigin.model.expected.accountability &&
    rel.property != representativeOrigin.model.expected.supervision))

private def declared (entries : List CnLaw.Syntax.Terminology.Entry) :=
  entries.filter (·.declaresTerm)

#guard (declared democraticCentralism.termEntries).map (·.spelling) ==
  ["国家机构", "民主集中制"]
#guard (declared representativeOrigin.termEntries).map (·.spelling) == ["民主选举"]
-- Contextual facets keep their typed models without widening the public vocabulary.
#guard (declared centralLocalDivision.termEntries).isEmpty
#guard centralLocalDivision.localInitiative != centralLocalDivision.localEnthusiasm


-- The two head leaves use Article 2's contextual meanings. The surrounding
-- phrase must consume these typed leaves, not pass on a grammar-only label.
#guard representativeOrigin.representativeLocalLevels == representativeOrigin.representativeLevelScope
#guard representativeOrigin.model.expected.localCongress == representativeOrigin.representativeLocalCongress

end CnLaw.ConstitutionArticle3Checks
