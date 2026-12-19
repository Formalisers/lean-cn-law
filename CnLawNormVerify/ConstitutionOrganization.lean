import CnLawNormVerify.ArticleAlignment
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»

/-! Article 3. Check the typed edges against their lexical roles before
rendering fields. This module has no dependency on the national Norm data. -/
namespace CnLawNormVerify.ConstitutionOrganization

open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitution.StateInstitutions CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLawNormVerify.ArticleAlignment

private def id3 (key : String) : ObjectId := ⟨"cn.constitution.art3." ++ key⟩

/-- A list of actors and a list of predicates checked separately would miss
a swapped endpoint or a missing edge for just one actor. -/
def covers [DecidableEq α] (edges : List (ObjectRelation Bool (α ⊕ ObjectId) ObjectId))
    (actors : List α) (roles : List (ObjectId × ObjectId)) : Bool :=
  !actors.isEmpty && !roles.isEmpty &&
  (edges.map fun edge => (edge.participants true, edge.participants false, edge.property)) ==
    actors.flatMap fun actor => roles.map fun (target, role) => (.inl actor, .inr target, role)

private def representatives : Bool :=
  representativeOrigin.representativeLocalLevels == powerOrgans.localLevels &&
  representativeOrigin.representativeLevelQuantifier == .universal &&
  covers representativeOrigin.representativeRelations powerOrgans.organs
    [(id3 "democraticElection", id3 "formedByDemocraticElection"),
     (popularSovereignty.holder, id3 "accountableToPeople"),
     (popularSovereignty.holder, id3 "supervisedByPeople")]

private def accountable (sentence : SentenceProjection) (subject : Tree) : Bool := Id.run do
  let [(edition, _)] := CnLaw.Semantics.Constitution.editionFamily.registered.filter
    (·.2.reference.key == sentence.source.provision.edition) | return false
  let some model := stateOrganAccountability.modelAt edition | return false
  let actors := if edition == .amended2018 then
      [stateAdministrativeType, supervisionType, peopleCourtType, peopleProcuratorateType]
    else [stateAdministrativeType, peopleCourtType, peopleProcuratorateType]
  let congress := id3 "peopleCongress"
  return model.reading.source == sentence.source &&
    (subject.tokens.contains "监察机关" == (edition == .amended2018)) &&
    covers model.expected actors
      [(congress, id3 "formedByCongress"), (congress, id3 "accountableToCongress"),
       (congress, id3 "supervisedByCongress")]

/- Leadership constrains the exercise of local initiative and enthusiasm.
The division itself is governed by a principle, not an individual permission. -/
open centralLocalDivision in
private def divisionRoles : Bool :=
  allocationRule.participants true == .inl (id3 "divisionOfFunctionsAndPowers") &&
  allocationRule.participants false == .inr (id3 "centralLocalDivisionPrinciple") &&
  allocationRule.property == id3 "governedByPrinciple" &&
  centralLocalOrgans == id3 "centralAndLocalStateOrgans" &&
  competence == id3 "institutionalCompetence" && organsInDivision == democraticCentralism.organs &&
  leadership.subject == centralTier && centralTier == id3 "centralTier" &&
  localQualities.subject == localTier && localTier == powerOrgans.localLevel &&
  leadership.subject != localQualities.subject &&
  leadershipScope.subject == localExercise && localExercise == id3 "givePlayToLocalInitiative" &&
  leadershipScope.property == leadership.property && leadership.property == id3 "centralUnifiedLeadership" &&
  exerciseExtent.subject == localExercise && exerciseExtent.property == id3 "fullExercise" &&
  localQualities.previous == id3 "localInitiative" && localQualities.next == id3 "localEnthusiasm"

inductive Fields where
  | syntax
  | extraction

/-- Keep the syntactic split available for diagnosis. The independent
extractor omits the distributive marker in §2 only. In §4 it puts the
competence division in the action and omits the topic comma. Neither
convention permits dropping the corresponding relation from the model. -/
def project (fields : Fields) (name : Lean.Name) (sentence : SentenceProjection)
    (effect : RelationalNormEffect) : Option Norm := do
  let source := sentence.source
  let [original] := article3.reviewProjection.sentences.filter (·.source == source) | none
  guard (name == `CnLaw.Semantics.Constitution.StateInstitutions ++ original.legacyDeclarationKey)
  guard (sentence.key == original.key && sentence.tree.tokens == original.tree.tokens)
  let kind := effect.kind
  let quote := source.quotation
  if name == `CnLaw.Semantics.Constitution.StateInstitutions.centralLocalDivision then
    guard (effect.distribution.isNone && divisionRoles)
    let [topic, comma, predicate, stop] := sentence.tree.children | none
    guard (Tree.tokens comma == ["，"] && Tree.tokens stop == ["。"])
    let [modifier, division] := topic.children | none
    let [power, particle] := modifier.children | none
    let [organs, competence] := power.children | none
    let what := String.join (Tree.tokens predicate)
    match fields with
    | .syntax => return { kind, quote, who := String.join (Tree.tokens topic), what }
    | .extraction =>
      return { kind, quote, who := String.join (Tree.tokens organs),
               what := String.join (Tree.tokens competence ++ Tree.tokens particle ++ Tree.tokens division) ++ what }
  guard (effect.distribution == some .universal)
  let [subject, predicate, stop] := sentence.tree.children | none
  let [allMarker, formation, comma, responsible, comma', supervised] := predicate.children | none
  guard (Tree.tokens stop == ["。"] && Tree.tokens allMarker == ["都"] &&
    Tree.tokens comma == ["，"] && Tree.tokens comma' == ["，"])
  let who := String.join (Tree.tokens subject)
  if name == `CnLaw.Semantics.Constitution.StateInstitutions.representativeOrigin then
    guard representatives
    if let .extraction := fields then
      return { kind, quote, who,
               what := String.join ([formation, comma, responsible, comma', supervised].flatMap Tree.tokens) }
  else
    guard (name == `CnLaw.Semantics.Constitution.StateInstitutions.stateOrganAccountability &&
      accountable sentence subject)
  return { kind, quote, who, what := String.join (Tree.tokens predicate) }

/-- The first paragraph's simple shape also has an actual typed relation.
Check both endpoints and its predicate before comparing the surface fields. -/
private def principle (row : SentenceProjection) (effect : SimpleNormEffect) : Option Norm := do
  let link := democraticCentralism.principleRelation
  guard (link.participants true == .inl (id3 "stateOrgans") &&
    link.participants false == .inr (⟨"cn.constitution.democraticCentralism"⟩ : ObjectId) &&
    link.property == id3 "implementDemocraticCentralism")
  simplePredication row effect.kind

/-- The independent S001 extraction is for the 2018 edition only. Historical
model projections are available via project, without a historical verdict.
Resolve both effect types together so conflicting declarations cannot pass. -/
def compareArticle (snapshot : NormSemanticsPilot.Snapshot) (articles : List CompiledArticle)
    (simple : List CompiledEffect) (relations : List CompiledRelation)
    (fields : Fields := .extraction) : List (LawSource.SourceText × Result) :=
  let bindings : List (CompiledPayload (SimpleNormEffect ⊕ RelationalNormEffect)) :=
    (simple.map fun r => ⟨r.sentence, .inl r.effect⟩) ++
    (relations.map fun r => ⟨r.sentence, .inr r.effect⟩)
  let rows := comparePayloads snapshot articles bindings fun name row effect => do
    guard (snapshot.edition == "2018-03-11" && snapshot.law == "cn_01_001")
    match effect with
    | .inl e =>
      guard (name == `CnLaw.Semantics.Constitution.StateInstitutions.democraticCentralism &&
        row.source.provision.paragraph == "1")
      principle row e
    | .inr e => project fields name row e
  rows.filter fun (source, _) => source.provision.article == .ordinary 3

end CnLawNormVerify.ConstitutionOrganization
