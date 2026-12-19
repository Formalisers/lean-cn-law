import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Syntax.SharedAdjunct

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.EconomicSystem
open CnLaw.Generated.Constitution.RetainedParagraphs

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]

private def rows := article6.reviewProjection.sentences

#guard rows.length == 15
#guard editions.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    [1, 2].all fun p =>
      let selected := rows.filter fun row => row.source.provision.edition == ref.key &&
        row.source.provision.paragraph == toString p
      (sourceAt? ref 6 p).any fun s =>
        !selected.isEmpty && String.join (selected.map (·.source.quotation)) == s.quotation

#guard (publicOwnershipPrinciples.modelAt .enacted1982).any fun model =>
  model.reading.source.provision.paragraph == "2" &&
  (model.reading.source.quotation.splitOn "各尽所能，").length == 2
#guard (publicOwnershipPrinciples.modelAt .amended1999).any fun model =>
  model.reading.source.provision.paragraph == "1" &&
  (model.reading.source.quotation.splitOn "各尽所能、").length == 2
#guard editions.all (fun edition => (publicOwnershipPrinciples.modelAt edition).any fun m =>
  let old := edition == .enacted1982 || edition == .amended1988 || edition == .amended1993
  m.reading.source.provision.paragraph == (if old then "2" else "1") &&
    (m.reading.source.quotation.splitOn (if old then "各尽所能，" else "各尽所能、")).length == 2)

private def archiveSupport (archive : CnLaw.LawSource.PrintedSentenceIndex) :=
  RetainedSource.fromPrintedTree editionFamily archive (.ordinary 6)
    publicOwnershipPrinciples.retainedSyntax "核验同句移位" "" (fun _ _ => some ())
#guard ((archiveSupport sentenceIndex).readingAt .amended1999).isSome
#guard ((archiveSupport { sentenceIndex with rows := [] }).readingAt .amended1999).isNone
#guard ((archiveSupport { sentenceIndex with rows := sentenceIndex.rows ++ sentenceIndex.rows }
  ).readingAt .amended1999).isNone

#guard (publicOwnershipPrinciples.modelAt .enacted1982).map (·.expected) ==
  (publicOwnershipPrinciples.modelAt .amended2018).map (·.expected)

#guard editions.all fun edition =>
  (publicOwnershipPrinciples.modelAt edition).any fun model =>
    let (owner, (abolish, system, (subject, object, act)), (implement, principle, facets)) := model.expected
    owner == publicOwnershipFoundation.publicOwnership &&
    abolish == publicOwnershipPrinciples.abolish && system == publicOwnershipPrinciples.exploitation &&
    subject == publicOwnershipPrinciples.exploiterKind && object == publicOwnershipPrinciples.exploitedKind &&
    act == publicOwnershipPrinciples.exploitationAct &&
    implement == publicOwnershipPrinciples.implement && principle == publicOwnershipPrinciples.principle &&
    facets == [publicOwnershipPrinciples.contribution, publicOwnershipPrinciples.distribution]

#guard (rows.filter (·.source.quotation.startsWith "社会主义公有制消灭")).all fun row =>
  row.tree.subtrees.any fun node =>
    (PhraseStructure.Tree.terminals node).map (·.2) == ["人","剥削","人"] &&
    node.children.length == 3

private def stageRows := rows.filter (fun row =>
  row.source.quotation.startsWith "国家在社会主义初级阶段")
#guard stageRows.map (·.source.provision.edition) == ["1999-03-15","2004-03-14","2018-03-11"]
#guard stageRows.all fun row =>
  row.sharedAdjunctAttachments.length == 2 &&
  row.sharedAdjunctAttachments.all (·.distribution == .distributive)
#guard primaryStageSystems.model.expected.inStage .undetermined .established == .undetermined
#guard primaryStageSystems.model.expected.inStage .negated .established == .negated
#guard primaryStageSystems.model.expected.basicEconomicSystem !=
  primaryStageSystems.model.expected.distributionSystem
#guard publicOwnershipFoundation.model.expected.ownershipByAll !=
  publicOwnershipFoundation.model.expected.collectiveOwnership

#guard publicOwnershipFoundation.foundation.participants true == .inl publicOwnershipFoundation.economicSystem
#guard publicOwnershipFoundation.foundation.participants false == .inr publicOwnershipFoundation.publicOwnership
#guard publicOwnershipFoundation.foundation.property ==
  (publicOwnershipFoundation.basisRelation, publicOwnershipFoundation.productionMeans)
#guard publicOwnershipFoundation.ownershipForms.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  [(.inl publicOwnershipFoundation.publicOwnership, .inr publicOwnershipFoundation.ownershipByAll,
      publicOwnershipFoundation.formsLink),
   (.inl publicOwnershipFoundation.publicOwnership, .inr publicOwnershipFoundation.collectiveOwnership,
      publicOwnershipFoundation.formsLink)]
#guard ["生产资料", "社会主义公有制", "全民所有制", "劳动群众集体所有制", "社会主义经济制度"].all
  (fun term => (publicOwnershipFoundation.termEntries.filter (·.declaresTerm)).any (·.spelling == term))
#guard primaryStageSystems.termEntries.any fun e =>
  e.declaresTerm && e.spelling == "社会主义初级阶段" &&
    e.source.provision.edition == "1999-03-15" &&
    e.recordedWindows.map (·.1) == ["1999-03-15","2004-03-14","2018-03-11"]
#guard (publicOwnershipPrinciples.termOccurrencesAt .enacted1982).any
  (fun e => e.declaresTerm && e.spelling == "按劳分配" && e.source.provision.paragraph == "2")
#guard (publicOwnershipPrinciples.termOccurrencesAt .amended2018).any
  (fun e => e.declaresTerm && e.spelling == "按劳分配" && e.source.provision.paragraph == "1")
#guard primaryStageSystems.workBasedDistribution == publicOwnershipPrinciples.distribution
#guard (primaryStageSystems.stagePolicies .established (fun stage =>
  if stage == primaryStageSystems.primaryStage then .established else .undetermined)).any fun rows =>
    rows.map (fun rel => (rel.participants true, rel.participants false, rel.property)) ==
    [(.inl primaryStageSystems.state, .inr primaryStageSystems.basicEconomicSystem,
      (primaryStageSystems.retainEconomicSystem,
       [(primaryStageSystems.publicComponent, primaryStageSystems.publicOwnershipPriority),
        (primaryStageSystems.multipleOwnership, primaryStageSystems.jointDevelopment)])),
     (.inl primaryStageSystems.state, .inr primaryStageSystems.distributionSystem,
      (primaryStageSystems.retainDistributionSystem,
       [(primaryStageSystems.workBasedDistribution, primaryStageSystems.workDistributionPriority),
        (primaryStageSystems.multipleMethods, primaryStageSystems.coexistence)]))]
#guard (primaryStageSystems.stagePolicies .established (fun _ => .undetermined)).isNone
#guard (primaryStageSystems.stagePolicies .established (fun _ => .negated)).any List.isEmpty
#guard (primaryStageSystems.stagePolicies .negated (fun _ => .established)).any List.isEmpty

#guard publicOwnershipFoundation.economicSystemCharacter.subject ==
  publicOwnershipFoundation.economicSystem
#guard publicOwnershipFoundation.productionPurpose.subject == publicOwnershipFoundation.productionMeans
#guard publicOwnershipFoundation.productionPurpose.property == publicOwnershipFoundation.productiveUse
#guard publicOwnershipFoundation.ownershipBeneficiary publicOwnershipFoundation.ownershipByAll ==
  some (publicOwnershipFoundation.allPeopleOwner, none)
#guard publicOwnershipFoundation.ownershipBeneficiary publicOwnershipFoundation.collectiveOwnership ==
  some (publicOwnershipFoundation.collectiveOwner,
    some (publicOwnershipFoundation.workersAsGroup, publicOwnershipFoundation.workerQualifier))
#guard publicOwnershipFoundation.ownershipBeneficiary ⟨"unlisted-ownership"⟩ == none

#guard editions.all fun edition =>
  ((publicOwnershipPrinciples.retainedSyntax edition).join).any fun tree =>
    (publicOwnershipPrinciples.distributionLabourAtNode tree).join ==
      some publicOwnershipPrinciples.distributionLabour &&
    (publicOwnershipPrinciples.retainedIdeologyAtNode tree).join ==
      some publicOwnershipPrinciples.retainedIdeology
#guard primaryStageSystems.stageCharacter.subject == primaryStageSystems.primaryStage
#guard primaryStageSystems.stageSystemCharacter primaryStageSystems.basicEconomicSystem ==
  some (publicOwnershipFoundation.economicDomain,
    [primaryStageSystems.basicCharacter, primaryStageSystems.ownershipDiversity])
#guard primaryStageSystems.stageSystemCharacter primaryStageSystems.distributionSystem ==
  some (primaryStageSystems.distributionDomain, [publicOwnershipPrinciples.distributionLabour])
#guard primaryStageSystems.stageSystemCharacter ⟨"unknown-system"⟩ == none
