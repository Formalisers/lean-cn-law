import CnLaw.Syntax.Article

/-! Sentence addresses projected from already authored source bindings and tree sentence order. -/

namespace CnLaw.Syntax

structure SentenceSource where
  source : CnLaw.LawSource.SourceText
  ordinal : Nat

/-- The qualified address complements the existing legal clause citation. -/
def SentenceSource.address (sentence : SentenceSource) : String :=
  s!"{sentence.source.provision.paragraph}[{sentence.ordinal}]"

private def SentenceSource.key (sentence : SentenceSource) : String × Nat :=
  (sentence.source.provision.referenceKey, sentence.ordinal)

/-- The projection's sentence key records the order within this exact provision
and edition. Returning none also rejects duplicate or missing sentence keys. -/
def ArticleProjection.sentenceSources? (projection : ArticleProjection) :
    Option (List SentenceSource) := do
  let sources ← projection.sentences.mapM fun sentence =>
    match sentence.key with
    | .num parent (ordinal + 1) =>
        let expected := Lean.Name.str `source sentence.source.provision.referenceKey
        if parent == expected then some ⟨sentence.source, ordinal + 1⟩ else none
    | _ => none
  let (_, duplicate) := sources.foldl (fun (seen, duplicate) source =>
    (seen.insert source.key, duplicate || seen.contains source.key))
    (({} : Std.HashSet (String × Nat)), false)
  if duplicate then none else some sources

/-- Resolve a sentence address from the formal projection. Edition, article,
and the full qualified address must identify one source. -/
def ArticleProjection.findSentenceSource? (projection : ArticleProjection)
    (edition : CnLaw.Edition.Reference) (article : CnLaw.ArticleId)
    (address : String) : Option CnLaw.LawSource.SourceText := do
  let sources ← projection.sentenceSources?
  let [result] := sources.filter fun row =>
    let p := row.source.provision
    p.law == .registered edition.instrument && p.edition == edition.key &&
      p.article == article && row.address == address | none
  return result.source

end CnLaw.Syntax
