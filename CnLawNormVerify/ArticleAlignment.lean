import CnLawNormVerify.Comparison
import CnLaw.Syntax.Article
import CnLaw.Kernel.LegalModel.NormProjection

/-! Join compiler-owned article sentences to independently extracted Norms.
A text match is a prerequisite for model comparison, not a coverage result. -/
namespace CnLawNormVerify.ArticleAlignment
open CnLaw CnLaw.LawSource CnLaw.Syntax NormSemanticsPilot

inductive Alignment where
  | missingSentence
  | duplicateSentence
  | inconsistentTree
  | positionUnavailable (reason : Lookup)
  | missingExactQuote
  | aligned (records : List Norm)
  deriving DecidableEq, Repr

/-- An exact source can carry several different Norms. Preserve them all;
do not choose the first role or deduplicate extractor observations by value. -/
def align (snapshot : Snapshot) (projections : List ArticleProjection)
    (source : SourceText) : Alignment := Id.run do
  let candidates := projections.flatMap (·.sentences) |>.filter (·.source == source)
  let [sentence] := candidates |
    return if candidates.isEmpty then .missingSentence else .duplicateSentence
  if source.quotation.isEmpty || String.join sentence.tree.tokens != source.quotation then
    return .inconsistentTree
  let found := lookup source.provision snapshot
  let rules ← match found with
    | .found rules | .foundThroughParent _ rules => pure rules
    | _ => return .positionUnavailable found
  let exact := rules.filter (·.quote == source.quotation)
  if exact.isEmpty then return .missingExactQuote
  return .aligned exact

/-- Article discovery is edition-scoped; no file paths or paragraph lists are
needed from an author. The returned rows have not passed semantic comparison. -/
def discover (snapshot : Snapshot) (projections : List ArticleProjection) :
    List (SourceText × Alignment) :=
  let sources := (projections.flatMap (·.sentences) |>.map (·.source)).eraseDups.filter fun s =>
    s.provision.edition == snapshot.edition && match s.provision.law with
    | .registered law => snapshot.acceptsLaw law
    | .pending .. => false
  sources.map fun source => (source, align snapshot projections source)

inductive Result where
  | agrees
  | differs
  | unavailable
  deriving DecidableEq, Repr

/-- The inputs are a typed effect from the author model and the already
compiled sentence. Only the supported simple case is projected: exactly one
subject, one predicate, and a sentence terminator. No normative kind is
inferred from spelling, and a predicate with additional semantic roles must
use a richer projection instead of pretending those roles are absent. -/
def simplePredication (sentence : SentenceProjection) (kind : NKind) : Option Norm := do
  let [subject, predicate, stop] := sentence.tree.children | none
  guard (String.join (Tree.tokens stop) == "。")
  let who := String.join (Tree.tokens subject)
  let what := String.join (Tree.tokens predicate)
  guard (!who.isEmpty && !what.isEmpty && who ++ what ++ "。" == sentence.source.quotation)
  return { kind, who, what, quote := sentence.source.quotation }

/-- Compare complete records for the supported shape, including empty fields.
An unmatched source or a non-singleton independent result is not agreement. -/
def compareSimple (snapshot : Snapshot) (projections : List ArticleProjection)
    (sentence : SentenceProjection) (kind : NKind) : Result :=
  match simplePredication sentence kind, align snapshot projections sentence.source with
  | some expected, .aligned [actual] => if expected == actual then .agrees else .differs
  | _, _ => .unavailable

/-- The generated review declaration and its lexical namespace are discovered
together, so a short sentence identifier never searches unrelated namespaces. -/
structure CompiledArticle where
  ownerNamespace : Lean.Name
  projection : ArticleProjection

structure CompiledEffect where
  sentence : Lean.Name
  effect : CnLaw.LegalModel.SimpleNormEffect

open Lean Elab Term in
elab "normverify_compiled_articles" : term => do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (name, _) =>
    if articleProjectionTag.hasTag env name then some name else none).mergeSort Name.quickLt
  let rows ← names.toArray.mapM fun n => do
    let ref := mkIdent n
    let owner := quote n.getPrefix.getPrefix
    `((⟨$owner, $ref⟩ : CompiledArticle))
  elabTerm (← `([$rows,*])) (some (mkApp (mkConst ``List [.zero]) (mkConst ``CompiledArticle)))

open Lean Elab Term in
elab "normverify_simple_effects" : term => do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (name, info) =>
    if info.type.isConstOf ``CnLaw.LegalModel.SimpleNormEffect &&
      formalizedNodePayloadTag.hasTag env name then some name else none).mergeSort Name.quickLt
  let rows ← names.toArray.mapM fun n => do
    let ref := mkIdent n
    let owner := quote n.getPrefix
    `((⟨$owner, $ref⟩ : CompiledEffect))
  elabTerm (← `([$rows,*])) (some (mkApp (mkConst ``List [.zero]) (mkConst ``CompiledEffect)))

/-- Discover comparisons for all sentences in the snapshot, preserving
unsupported or ambiguous rows as unavailable rather than counting them. -/
def compareDiscovered (snapshot : Snapshot) (articles : List CompiledArticle)
    (effects : List CompiledEffect) : List (SourceText × Result) :=
  let projections := articles.map (·.projection)
  (discover snapshot projections).map fun (source, _) =>
    let candidates := articles.flatMap fun article =>
      (article.projection.sentences.filter (·.source == source)).map fun sentence =>
        (article.ownerNamespace ++ sentence.legacyDeclarationKey, sentence)
    let result := match candidates with
      | [(name, sentence)] =>
        match effects.filter (·.sentence == name) with
        | [row] => compareSimple snapshot projections sentence row.effect.kind
        | _ => .unavailable
      | _ => .unavailable
    (source, result)

end CnLawNormVerify.ArticleAlignment
