import CnLawNormVerify.ArticleAlignment
import CnLawNormVerify.Adapter
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-! Compare the four 2018 records using the compiled sentence, its own
modality and the typed roles. The independent extraction enters only at
the final comparison. Individual membership and sanctions remain outside it. -/
namespace CnLawNormVerify.ConstitutionStateNature

open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.TemporalValidity
open CnLaw.Semantics.Constitution.StateInstitutions
open CnLawNormVerify.ArticleAlignment

private def nature := stateNatureHistory.ruleAt ⟨.amended2018, by decide⟩
private def system := fundamentalSystemHistory.ruleAt ⟨.amended2018, by decide⟩
private def party := partyLeadershipHistory.ruleAt ⟨.amended2018, by decide⟩
private def ban := prohibitUndermineHistory.ruleAt ⟨.amended2018, by decide⟩

private def natureRoles : Bool :=
  let m := nature.expected
  let (workers, action, regime) := stateNature.leadershipRef.project Day
  let (target, basis) := stateNature.foundationRef.project Day
  m.subject.id == ⟨"cn-prc"⟩ && m.category.id == ⟨"state"⟩ &&
    m.ideology.key == "cn.constitution.socialism" &&
    workers.id == m.workers.id && workers.id.key == "cn.constitution.workerClass" &&
    action.id == m.leading.id && action.id.key == "cn.constitution.art1.workerLeadership" &&
    regime.id == m.regime.id && regime.id.key == "cn.constitution.peoplesDemocraticDictatorship" &&
    target == regime.id && basis.id == m.alliance.id &&
    basis.id.key == "cn.constitution.workerPeasantAlliance" &&
    m.allianceComposition.subject == basis.id &&
    m.allianceComposition.previous.id == .worker && m.allianceComposition.next.id == .peasant

private def systemRoles : Bool :=
  let m := system.expected
  m.owner.id == nature.expected.subject.id && m.owner.id == ⟨"cn-prc"⟩ &&
    m.role.key == "cn.constitution.fundamental" &&
    m.classification.1.key == "cn.constitution.socialistSystem" &&
    m.classification.2 == nature.expected.ideology &&
    m.classification.2.key == "cn.constitution.socialism"

private def partyRoles : Bool :=
  let m := party.expected
  let relation := m.feature dateClock
  m.party.id == ⟨"cn-cpc"⟩ && relation.right.1 == m.party.id &&
    relation.right.2.key == "cn.constitution.art1.partyLeadership" &&
    relation.left.key == "cn.constitution.socialismWithChineseCharacteristics" &&
    relation.kind == (.superlative, .essential)

private def prohibition (s : SentenceProjection) (kind : NKind) : Option Norm := do
  let m := ban.expected
  guard (m.subjectQuantifier == .universal && m.modality == kind &&
    m.action.id.key == "cn.constitution.art1.damage" && systemRoles &&
    prohibitUndermine.systemHead.key == "cn.constitution.art1.systemCategory" &&
    (prohibitUndermine.applicableSystemReading prohibitUndermine.systemHead none).isSome)
  let orgActor := Sum.inl nature.expected.subject.id
  let personActor := Sum.inr (⟨"sample"⟩ : PersonId)
  guard (prohibitUndermine.organizationBranch orgActor &&
    !prohibitUndermine.organizationBranch personActor && prohibitUndermine.personBranch personActor &&
    !prohibitUndermine.personBranch orgActor)
  let either := prohibitUndermine.subjectDisjunction
  guard (either (some true) (some false) == some true &&
    either (some false) (some true) == some true && either (some false) none == none &&
    either (some false) (some false) == some false)
  let [verb, stop] := s.tree.children | none
  let [operator, clause] := verb.children | none
  let [subject, predicate] := clause.children | none
  let [quantifier, actors] := subject.children | none
  let [org, link, person] := actors.children | none
  let [act, object] := predicate.children | none
  guard (Tree.tokens stop == ["。"] && Tree.tokens quantifier == ["任何"] &&
    Tree.tokens org == ["组织"] && Tree.tokens link == ["或者"] && Tree.tokens person == ["个人"] &&
    Tree.tokens act == ["破坏"] && Tree.tokens object == ["社会主义","制度"])
  return { kind, quote := s.source.quotation, who := String.join (Tree.tokens subject),
           what := String.join (Tree.tokens operator ++ Tree.tokens predicate) }

private def project (name : Lean.Name) (s : SentenceProjection) (kind : NKind) : Option Norm := do
  let [original] := article1.reviewProjection.sentences.filter (·.source == s.source) | none
  guard (s.tree.shape == original.tree.shape && s.key == original.key &&
    name == `CnLaw.Semantics.Constitution.StateInstitutions ++ original.legacyDeclarationKey)
  if s.source == ban.reading.source then return ← prohibition s kind
  guard ((s.source == nature.reading.source && natureRoles) ||
    (s.source == system.reading.source && systemRoles) ||
    (s.source == party.reading.source && partyRoles))
  simplePredication s kind

def compareArticle (snapshot : Snapshot) (articles : List CompiledArticle)
    (modalities : List CompiledModality) :=
  (comparePayloads snapshot articles modalities project).filter fun (source, _) =>
    source.provision.article == nature.provision.article

/-- The coverage driver calls the same comparison as the embedded regression.
A missing or duplicate match contributes no evidence, even on identical text. -/
def evidence (source : LawSource.SourceText) (snapshot : Snapshot) : List RecordEvidence := Id.run do
  let results := compareArticle snapshot normverify_compiled_articles normverify_modalities
  let [(_, .agrees)] := results.filter (·.1 == source) | return []
  let [row] := quotationEvidence source snapshot | return []
  return [{ row with aspect := .typedSentence }]

end CnLawNormVerify.ConstitutionStateNature
