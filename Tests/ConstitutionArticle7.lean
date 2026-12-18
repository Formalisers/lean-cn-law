import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOwnershipEconomy

open CnLaw CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateOwnershipEconomy
open CnLaw.Generated.Constitution.RetainedParagraphs

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def rows := article7.reviewProjection.sentences

#guard rows.length == 12
#guard editions.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    let selected := rows.filter (·.source.provision.edition == ref.key)
    (sourceAt? ref 7 1).any fun s =>
      selected.length == 2 && String.join (selected.map (·.source.quotation)) == s.quotation

private def matchingModels (e : Edition) (subject linkage : CnLaw.Objects.ObjectId) : Bool :=
  (economicRole.modelAt e).any (fun m =>
    let (current, mode, ownership, (_, leading)) := m.expected
    current == subject && mode == linkage &&
      ownership == CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.ownershipByAll &&
      leading == economicRole.leading) &&
  (protectEconomy.modelAt e).any (fun m => m.expected.2.1 == subject &&
    m.expected.2.2 == [protectEconomy.secure, protectEconomy.develop])

#guard [Edition.enacted1982,.amended1988].all fun e =>
  matchingModels e economicRole.stateRun economicRole.equality
#guard [Edition.amended1993,.amended1999,.amended2004,.amended2018].all fun e =>
  matchingModels e economicRole.stateOwned economicRole.explanation
#guard !(matchingModels .amended1993 economicRole.stateRun economicRole.equality)
#guard (ArticleSentence.atRetainedTreeWith? `wrongEdition editionFamily economicRole.retainedSyntax
  (fun _ => economicRole.readingAt .enacted1982) economicRole.retainedSource.evaluate .amended1993).isNone


private def oldSyntax := rows.find? (fun row =>
  row.source.provision.edition == "1988-04-12" &&
  row.source.quotation.startsWith "国营经济")
private def newSyntax := rows.find? (fun row =>
  row.source.provision.edition == "1993-03-29" &&
  row.source.quotation.startsWith "国有经济")

#guard oldSyntax.any fun row =>
  !(row.tree.children.any (·.value.cat.dependency == some .appos))
#guard newSyntax.any fun row =>
  (row.tree.children.filter (·.value.cat.dependency == some .appos)).length == 1
