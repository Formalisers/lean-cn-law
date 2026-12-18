import CnLaw.Semantics.Constitution.GeneralPrinciples.EthnicRelations

open CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.EthnicRelations

/-! Targeted opening-clause checks while Article 4 remains in its authoring worktree. -/
namespace CnLaw.ConstitutionArticle4Checks

private def retained : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

private def sourceSentence (edition : Edition) (ordinal : Nat) :=
  (editionFamily.reference? edition).bind fun ref =>
    CnLaw.Generated.Constitution.RetainedParagraphs.fullStopSentenceAt? ref 4 1 ordinal

#guard retained.all fun edition =>
  let rows := article4.reviewProjection.sentences.filter fun row =>
    (editionFamily.reference? edition).any fun e => e.key == row.source.provision.edition
  ([0, 1].filterMap (sourceSentence edition ·)) == rows.map (·.source)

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

end CnLaw.ConstitutionArticle4Checks
