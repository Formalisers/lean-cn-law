import CnLaw.Semantics.Constitution.GeneralPrinciples.EconomicSystem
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
#guard (publicOwnershipPrinciples.modelAt .enacted1982).map (·.expected) ==
  (publicOwnershipPrinciples.modelAt .amended2018).map (·.expected)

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
