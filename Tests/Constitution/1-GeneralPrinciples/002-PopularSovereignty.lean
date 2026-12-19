import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»

/-! Verify Article 2's six editions, syntax scopes and the limits of its
three-valued management conditions without assuming that they grant an office. -/
namespace CnLaw.ConstitutionArticle2Checks

open CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateInstitutions

private def quotations : List String :=
  ["中华人民共和国的一切权力属于人民。",
   "人民行使国家权力的机关是全国人民代表大会和地方各级人民代表大会。",
   "人民依照法律规定，通过各种途径和形式，管理国家事务，管理经济和文化事业，管理社会事务。"]

private def editions :=
  ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14", "2018-03-11"]

private def rows := article2.reviewProjection.sentences

#guard rows.length == 18
#guard editions.all fun edition =>
  ((rows.filter (·.source.provision.edition == edition)).map (·.source.quotation)) == quotations
#guard rows.all fun row => String.join row.tree.tokens == row.source.quotation

private def spansOf (row : SentenceProjection) (text : String) :=
  row.tree.constituentSpans.filter fun part =>
    ((row.source.quotation.drop part.span.1).take (part.span.2 - part.span.1)).toString == text

private def siblings (row : SentenceProjection) (a b : String) : Bool :=
  (spansOf row a).any fun left => left.parent.isSome &&
    (spansOf row b).any (fun right => right.phrase && left.parent == right.parent)

private def exactParts (row : SentenceProjection) : Bool :=
  (spansOf row "地方各级人民代表大会").any (·.phrase) &&
  ["地方", "各", "级", "人民代表大会"].all (row.tree.tokens.contains ·) &&
  !(row.tree.tokens.contains "地方各级人民代表大会")

#guard (rows.filter (·.source.quotation == quotations[1]!)).all exactParts
#guard (rows.filter (·.source.quotation == quotations[1]!)).all fun row =>
  siblings row "机关" "人民行使国家权力的"


private def managementGroup := "管理国家事务，管理经济和文化事业，管理社会事务"

-- The selected leaves expose their direct grammatical owner, not a legal model
-- or the text of an unrelated sibling. The two outer commas remain unmarked.
private def inheritedSyntaxMarkers (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) :
    List (String × String) :=
  tree.components.flatMap fun leaf =>
    match leaf.value with
    | .fromSyntax =>
      (leaf.scopeFacets.filter (·.1 == "所属句法层级")).map (fun facet => (leaf.text, facet.2))
    | _ => []

#guard inheritedSyntaxMarkers popularSovereignty.syntax == [("的", "中华人民共和国的")]
#guard inheritedSyntaxMarkers powerOrgans.syntax ==
  [("的", "人民行使国家权力的"), ("和", "全国人民代表大会和地方各级人民代表大会")]
#guard inheritedSyntaxMarkers publicManagement.syntax ==
  [("和", "各种途径和形式"), ("，", managementGroup), ("和", "经济和文化事业"),
    ("，", managementGroup)]


private def managementScopeMatches (row : SentenceProjection) : Bool :=
  siblings row "依照法律规定" managementGroup &&
  siblings row "通过各种途径和形式" managementGroup &&
  !siblings row "依照法律规定" "管理国家事务" &&
  !siblings row "通过各种途径和形式" "管理国家事务"

#guard (rows.filter (·.source.quotation == quotations[2]!)).all managementScopeMatches

#guard publicManagement.meansScope.subject == publicManagement.channels
#guard publicManagement.meansScope.property == publicManagement.openMeansScope
#guard publicManagement.openMeansScope != publicManagement.legalBasis


-- The selected edition yields six links, keyed by predicate occurrence, not
-- by the shared lexeme or the common action ID. The middle predicate stays one.
private def managementPredicates :=
  ["管理国家事务", "管理经济和文化事业", "管理社会事务"]

private def attachmentText (tree : Tree) (path : List Nat) : Option String :=
  (tree.atPath? path).map (String.join ∘ Tree.tokens)

#guard (rows.filter (·.source.quotation == quotations[2]!)).all fun row =>
  row.sharedAdjunctAttachments.map (fun edge =>
    (attachmentText row.tree edge.source, attachmentText row.tree edge.target, edge.distribution)) ==
  ["依照法律规定", "通过各种途径和形式"].flatMap fun modifier =>
    managementPredicates.map fun predicate => (some modifier, some predicate, .distributive)

#guard (rows.filter (·.source.quotation != quotations[2]!)).all
  (·.sharedAdjunctAttachments.isEmpty)

-- A separate complement of 禁止 groups the actor with 破坏, not with 禁止.
private def prohibitionRows :=
  article1.reviewProjection.sentences.filter
    (·.source.quotation == "禁止任何组织或者个人破坏社会主义制度。")

#guard prohibitionRows.length == 6
#guard prohibitionRows.all fun row =>
  String.join row.tree.tokens == row.source.quotation &&
  siblings row "任何组织或者个人" "破坏社会主义制度" &&
  siblings row "禁止" "任何组织或者个人破坏社会主义制度" &&
  !siblings row "禁止" "任何组织或者个人"

-- Change the compiled tree, not its source words. In the first mutant only the way
-- qualifier is narrowed; the second puts both qualifiers inside the first predicate.
private def wrongManagementScope (tree : Tree) (both : Bool) : Option Tree :=
  match tree with
  | .node root [actor, .node outer [basis, comma₁, way, comma₂,
      .node grouping (.node first body :: rest)], stop] =>
    let narrowed := .node first ((if both then [basis, comma₁] else []) ++ [way, comma₂] ++ body)
    let leadingNodes := if both then [] else [basis, comma₁]
    some (.node root [actor, .node outer (leadingNodes ++ [.node grouping (narrowed :: rest)]), stop])
  | _ => none

#guard (rows.filter (·.source.quotation == quotations[2]!)).all fun row =>
  [false, true].all fun both =>
    (wrongManagementScope row.tree both).any fun wrong =>
      String.join wrong.tokens == row.source.quotation &&
      !managementScopeMatches { row with tree := wrong } &&
      wrong.sharedAdjunctAttachments.length == (if both then 0 else 3)

#guard popularSovereignty.model.expected.quantifier == .universal
#guard popularSovereignty.model.expected.holder == ⟨"cn.constitution.people"⟩
#guard powerOrgans.model.expected.actor == popularSovereignty.model.expected.holder
#guard publicManagement.model.expected.actor == popularSovereignty.model.expected.holder

-- Existing Norm consumers and the syntax entry see the same organ identities.
example : powerOrgans.organs = statePowerOrganRefs := rfl
example : powerOrgans.organs =
    [powerOrgans.model.expected.npc, powerOrgans.model.expected.localCongress] := rfl

-- The modifier can be reused independently of the institution it modifies.
#guard powerOrgans.localLevels.1 == powerOrgans.localLevel
#guard powerOrgans.localLevels.2 == .universal
private def powerOrganExports := (powerOrgans.termEntries.filter (·.declaresTerm)).map (·.spelling)
#guard (powerOrganExports.filter (fun s => s == "地方" || s == "地方各级")).length == 2
#guard ["全国人民代表大会", "地方各级人民代表大会", "地方各级", "地方"].all powerOrganExports.contains

-- Export exactly the two terms. Both reuse the same head token from the original.
private def declaredTerms := publicManagement.termEntries.filter (·.declaresTerm)
#guard declaredTerms.map (·.term) ==
  [publicManagement.economyAffairs, publicManagement.culturalAffairs]
#guard declaredTerms.map (·.spelling) == ["经济事业", "文化事业"]
#guard declaredTerms.map (fun row => row.sourceSegments.map (·.text)) ==
  [["经济", "事业"], ["文化", "事业"]]
#guard declaredTerms.all (fun row => row.tokenCount == 0)
#guard publicManagement.manageEconomy == publicManagement.model.expected.action
#guard publicManagement.manageSociety == publicManagement.model.expected.action

-- This conjunction checks only the two conditions, never the grant of an authority.
#guard publicManagement.model.expected.managementConditions .established .established == .established
#guard publicManagement.model.expected.managementConditions .undetermined .established == .undetermined
#guard publicManagement.model.expected.managementConditions .established .undetermined == .undetermined
#guard publicManagement.model.expected.managementConditions .negated .established == .negated
#guard publicManagement.model.expected.managementConditions .established .negated == .negated

end CnLaw.ConstitutionArticle2Checks


-- Checking attachment alone misses consumers that never read the shared means condition.
namespace CnLaw.ConstitutionArticle2Checks

open CnLaw.Organization
open CnLaw.Semantics.Constitution.StateInstitutions

private def readsBothManagementConditions
    (query : PublicManagementMatter → FactStatus → FactStatus → FactStatus) : Bool :=
  [PublicManagementMatter.stateAffairs, .economyCulture, .socialAffairs].all fun matter =>
    query matter .established .established == .established &&
    query matter .established .undetermined == .undetermined &&
    query matter .established .negated == .negated &&
    query matter .undetermined .established == .undetermined &&
    query matter .negated .established == .negated

#guard readsBothManagementConditions publicManagementRequirementsBinding.expected

-- Both mutants still compile with the correct interface but ignore the indicated evidence.
#guard !readsBothManagementConditions (fun _ law _ => law)
#guard !readsBothManagementConditions (fun _ _ means => means)

end CnLaw.ConstitutionArticle2Checks

open CnLaw.Semantics.Constitution.StateInstitutions in
#guard stateNature.workerClassHead == `socialClass
open CnLaw.Semantics.Constitution.StateInstitutions in
#guard (stateNature.alliance Nat).id == stateNature.allianceHead
open CnLaw.Semantics.Constitution.StateInstitutions in
#guard !(prohibitUndermine.applicableSystemReading ⟨"unrelated-object-kind"⟩ none).isSome
open CnLaw.Semantics.Constitution.StateInstitutions in
#guard powerOrgans.identificationOf.2.2.2 == statePowerOrganRefs
open CnLaw.Semantics.Constitution.StateInstitutions in
#guard publicManagement.managementContext
    (fun law rule => if law == publicManagement.statute && rule == publicManagement.legalBasis
      then .established else .negated)
    (fun channel forms =>
      if channel == publicManagement.channel && forms == publicManagement.channels then .undetermined else .negated)
  == .undetermined

open CnLaw.Semantics.Constitution.StateInstitutions in
#guard ([.established, .negated, .undetermined] : List CnLaw.Organization.FactStatus).all (fun legal =>
  ([.established, .negated, .undetermined] : List CnLaw.Organization.FactStatus).all (fun method =>
    publicManagement.managementContext
      (fun law rule =>
        if law == publicManagement.statute && rule == publicManagement.legalBasis then legal else .negated)
      (fun channel forms =>
        if channel == publicManagement.channel && forms == publicManagement.channels then method else .negated)
      == legal.and method))

open CnLaw.Semantics.Constitution.StateInstitutions in
#guard ([.stateAffairs, .economyCulture, .socialAffairs] : List PublicManagementMatter).all (fun matter =>
  ([.established, .negated, .undetermined] : List CnLaw.Organization.FactStatus).all (fun legal =>
    ([.established, .negated, .undetermined] : List CnLaw.Organization.FactStatus).all (fun method =>
      publicManagementRequirementsFromEvidence matter
        (fun key =>
          if key == publicManagement.legalBasis then legal
          else if key == publicManagement.channels then method else .negated) ==
        some (legal.and method))))
