import CnLaw.Semantics.Constitution.GeneralPrinciples.EconomicOrder

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.EconomicOrder
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

private def sentences := article15.reviewProjection.sentences
#guard sentences.length == 18
private def prohibitions := sentences.filter (·.legacyDeclarationKey == `prohibitDisorder)
#guard prohibitions.length == 6
#guard prohibitions.map (·.source.provision.paragraph) == ["2", "2", "3", "3", "3", "3"]

#guard (establishSystem.modelAt .enacted1982).any (fun m =>
  m.expected.2.1 == establishSystem.planned && m.expected.2.2 == some publicOwnershipFoundation.publicOwnership)
#guard (establishSystem.modelAt .amended1993).any (fun m =>
  m.expected.2.1 == establishSystem.market && m.expected.2.2.isNone)
#guard establishSystem.planned != establishSystem.market
#guard coordinateWithPlanning.model.expected.planningBalance != coordinateWithPlanning.model.expected.marketAid
#guard regulateEconomy.model.expected.duty.effect == .duty

#guard (prohibitDisorder.modelAt .amended1988).any (fun m =>
  m.expected.activeStatus (.established, .undetermined, .established, .negated, .negated, .established)
    == .established)
#guard (prohibitDisorder.modelAt .amended1988).any (fun m =>
  m.expected.activeStatus (.established, .undetermined, .negated, .established, .established, .negated)
    == .established)
#guard (prohibitDisorder.modelAt .amended1993).any (fun m =>
  m.expected.activeStatus (.established, .established, .established, .negated, .negated, .established)
    == .negated)
#guard (prohibitDisorder.modelAt .amended2018).any (fun m =>
  m.expected.activeStatus (.established, .undetermined, .negated, .established, .established, .negated)
    == .undetermined)
#guard (prohibitDisorder.modelAt .amended2018).any (fun m =>
  m.expected.effect == .prohibition &&
  m.expected.activeStatus (.established, .established, .negated, .established, .established, .negated)
    == .established)

-- Retaining an alternative inside an embedded S must not flatten the clause
-- or leave a phantom plan-disruption node in the amended edition.
private def subordinateQuotes (edition : CnLaw.Semantics.Constitution.Edition) : List String :=
  ((prohibitDisorder.retainedSyntax edition).join.map fun tree =>
    tree.subtrees.filterMap fun part =>
      if part.value.cat.kind == some .sentence then
        some (String.join ((CnLaw.Syntax.ClauseTree.components part).map CnLaw.LegalModel.SourceComponent.text))
      else none).getD []

#guard (subordinateQuotes .enacted1982).contains "任何组织或者个人扰乱社会经济秩序，破坏国家经济计划"
#guard (subordinateQuotes .amended2018).contains "任何组织或者个人扰乱社会经济秩序"
#guard !(subordinateQuotes .amended2018).contains "任何组织或者个人扰乱社会经济秩序，破坏国家经济计划"
