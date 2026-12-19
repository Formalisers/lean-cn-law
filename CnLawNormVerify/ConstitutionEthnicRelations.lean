import CnLawNormVerify.CheckedSentence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-! Compare only the model's part–whole classification and the two freedoms.
The place in the autonomy clause is a topic. The protected group in the ban
is a target. Neither supplies the missing actor of a concrete exercise. -/
namespace CnLawNormVerify.ConstitutionEthnicRelations
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.LocalOrgans (Unit)
open CnLawNormVerify.ArticleAlignment

def areas := autonomousAreasInStateHistory.ruleAt ⟨.amended2018, by decide⟩
def freedoms := culturalFreedomsHistory.ruleAt ⟨.amended2018, by decide⟩

private def id4 (key : String) : ObjectId := ⟨"cn.constitution.art4." ++ key⟩

private def areaEffect : Option NKind := do
  let m := areas.expected
  let link ← autonomousAreasInState.partOfState
  guard (m.classifiedAreas == [Unit.autonomousRegion, Unit.autonomousPrefecture, Unit.autonomousCounty] &&
    m.quantifier == .universal && m.state == stateNature.subject &&
    link.participants true == .inl m.classifiedAreas && link.participants false == .inr m.state &&
    link.property == (id4 "inseparablePartOfState", id4 "territorialSeparation", false) &&
    autonomousAreasInState.separability == id4 "possibilityOfSeparation")
  return autonomousAreasInState.classification

private def freedomEffect : Option NKind := do
  let m := freedoms.expected
  guard (m.holders == id4 "ethnicCommunities" &&
    culturalFreedoms.languageModality == culturalFreedoms.customsModality &&
    culturalFreedoms.languageCoordination == .unorderedAddition &&
    culturalFreedoms.customsCoordination == .disjunction)
  -- The same holder must own the objects in both branches. The witness
  -- instantiates a model query only. It asserts no real-world membership.
  let holder := id4 "testHolder"
  let membership := fun person kind =>
    if person == holder && kind == m.holders then CnLaw.Organization.FactStatus.established
    else .undetermined
  let some [language, customs] := culturalFreedoms.freedomsFor membership holder | none
  guard (language.participants true == .inl holder &&
    language.participants false == .inr (holder, id4 "languageScript") &&
    language.property == (id4 "languageScriptFreedom", [id4 "useLanguageScript", id4 "developLanguageScript"]) &&
    customs.participants true == .inl holder &&
    customs.participants false == .inr (holder, id4 "customaryPractice") &&
    customs.property == (id4 "customsFreedom", [id4 "retainCustoms", id4 "reformCustoms"]))
  return culturalFreedoms.languageModality

private def project (name : Lean.Name) (sentence : SentenceProjection) (kind : NKind) : Option Norm := do
  let [original] := article4.reviewProjection.sentences.filter (·.source == sentence.source) | none
  guard ((sentence.source == areas.reading.source || sentence.source == freedoms.reading.source) &&
    sentence.tree.shape == original.tree.shape && sentence.key == original.key &&
    name == `CnLaw.Semantics.Constitution.EthnicRelations ++ original.legacyDeclarationKey)
  simplePredication sentence kind

/-- Keep the seven sentence positions, including unsupported roles. The
two coordinated freedoms supply one effect only if both branches resolve. -/
def compareArticle (snapshot : Snapshot) (articles : List CompiledArticle)
    (payloads : List CompiledModality) :=
  let select := fun (first : Lean.Name) (others : List Lean.Name) (effect : Option NKind) => do
    let kind ← effect
    let seen := payloads.filter (·.sentence == first.getPrefix)
    let required := first :: others
    guard (seen.length == required.length && required.all fun name =>
      (seen.filter (·.declaration == name)).length == 1)
    guard (seen.all (·.effect == kind))
    seen.head?
  let effects := [
    select ``autonomousAreasInState.classification [] areaEffect,
    select ``culturalFreedoms.languageModality [``culturalFreedoms.customsModality] freedomEffect
  ].filterMap id
  let results := comparePayloads snapshot articles effects project
  let expected := article4.reviewProjection.sentences.filter
    (·.source.provision.edition == areas.provision.edition)
  expected.map fun sentence =>
    let result := match results.filter (·.1 == sentence.source) with
      | [(_, answer)] => answer
      | _ => .unavailable
    (sentence.source, result)

def evidence (source : LawSource.SourceText) (snapshot : Snapshot) : List RecordEvidence := Id.run do
  let results := compareArticle snapshot normverify_compiled_articles normverify_modalities
  return CheckedSentence.evidence source snapshot results

def checkedEvidence {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) : List RecordEvidence :=
  evidence model.reading.source snapshot

/-- The generated driver must provide the exact compiled edition model.
Equal quotations on different models cannot establish this equality. -/
def regressions {α : Type} (model reviewed : LegalModel α) (snapshot : Snapshot)
    (_same : model = reviewed := by rfl) : List Bool :=
  CheckedSentence.regressions model snapshot evidence

end CnLawNormVerify.ConstitutionEthnicRelations
