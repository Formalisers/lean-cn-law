import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»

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
    let (current, mode, ownership, (context, leading, leadershipLink)) := m.expected
    current == subject && mode == linkage &&
      ownership == CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.ownershipByAll &&
      context == economicRole.context && leading == economicRole.leading &&
      leadershipLink == economicRole.leadershipLink) &&
  (protectEconomy.modelAt e).any (fun m => m.expected.2.1 == subject &&
    m.expected.2.2 == ([protectEconomy.secure, protectEconomy.develop], .duty))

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

private def exportedAt (e : Edition) :=
  (economicRole.termOccurrencesAt e).filter (·.declaresTerm) |>.map (·.spelling)
#guard [Edition.enacted1982, .amended1988].all (fun e =>
  (exportedAt e).contains "国营经济" && !(exportedAt e).contains "国有经济")
#guard [Edition.amended1993, .amended1999, .amended2004, .amended2018].all (fun e =>
  (exportedAt e).contains "国有经济" && !(exportedAt e).contains "国营经济")
#guard editions.all (fun e => (exportedAt e).contains "国民经济")
#guard (economicRole.termOccurrencesAt .amended2018).any (fun e =>
  !e.declaresTerm && e.spelling == "全民所有制" &&
   e.term == CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.ownershipByAllTerm)
#guard (protectEconomy.termOccurrencesAt .enacted1982).any (fun e =>
  !e.declaresTerm && e.term == economicRole.stateRunEconomyTerm)
#guard (protectEconomy.termOccurrencesAt .amended2018).any (fun e =>
  !e.declaresTerm && e.term == economicRole.stateOwnedEconomyTerm)

-- The node that is active as the economic head must follow the printed version.
private def economyHeads (edition : Edition) (isOld : Bool) : Bool :=
  ((economicRole.retainedSyntax edition).join).any fun tree =>
    ((economicRole.stateRunEconomyHeadAtNode tree).join.isSome == isOld) &&
    ((economicRole.stateOwnedEconomyHeadAtNode tree).join.isSome == !isOld) &&
    ((economicRole.nationalScopeAtNode tree).join == some economicRole.nationalScope) &&
    ((economicRole.leadingCharacterAtNode tree).join == some economicRole.leadingCharacter) &&
    ((economicRole.allPeopleHolderAtNode tree).join == some
      CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.allPeopleOwner)

#guard [Edition.enacted1982, .amended1988].all fun edition => economyHeads edition true
#guard [Edition.amended1993, .amended1999, .amended2004, .amended2018].all fun edition =>
  economyHeads edition false

-- The two role functions are bound in, and recovered from, the selected wording.
#guard editions.all (fun edition =>
  ((economicRole.retainedSyntax edition).join).any (fun tree =>
    ((economicRole.withinEconomyAtNode tree).join).any fun scope =>
      let role := scope economicRole.context economicRole.leading economicRole.leadershipLink
      role.subject == economicRole.context && role.property == (economicRole.leading, economicRole.leadershipLink)) &&
  ((protectEconomy.retainedSyntax edition).join).any (fun tree =>
    ((protectEconomy.protectedAspectsAtNode tree).join).any fun link =>
      let ownKind := if edition == .enacted1982 || edition == .amended1988
        then economicRole.stateRun else economicRole.stateOwned
      let relation := link ownKind protectEconomy.secure protectEconomy.develop
      relation.subject == ownKind && relation.property == [protectEconomy.secure, protectEconomy.develop]))
