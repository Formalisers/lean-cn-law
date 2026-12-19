import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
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
  m.expected.1.activeStatus (.established, .undetermined, .established, .negated, .negated, .established)
    == .established)
#guard (prohibitDisorder.modelAt .amended1988).any (fun m =>
  m.expected.1.activeStatus (.established, .undetermined, .negated, .established, .established, .negated)
    == .established)
#guard (prohibitDisorder.modelAt .amended1993).any (fun m =>
  m.expected.1.activeStatus (.established, .established, .established, .negated, .negated, .established)
    == .negated)
#guard (prohibitDisorder.modelAt .amended2018).any (fun m =>
  m.expected.1.activeStatus (.established, .undetermined, .negated, .established, .established, .negated)
    == .undetermined)
#guard (prohibitDisorder.modelAt .amended2018).any (fun m =>
  m.expected.1.effect == .prohibition &&
  m.expected.1.activeStatus (.established, .established, .negated, .established, .established, .negated)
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

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2, 3].all fun p =>
      let rs := sentences.filter (fun r =>
        r.source.provision.edition == ref.key && r.source.provision.paragraph == toString p)
      match sourceAt? ref 15 p with
      | none => rs.isEmpty
      | some source => !rs.isEmpty && String.join (rs.map (·.source.quotation)) == source.quotation)

#guard establishSystem.market == (⟨"cn.constitution.art11.socialistMarketEconomy"⟩ : ObjectId)
#guard (establishSystem.termOccurrencesAt .enacted1982).any (fun e =>
  e.declaresTerm && e.spelling == "计划经济" && e.source.provision.edition == "1982-12-04")
#guard !(establishSystem.termOccurrencesAt .amended1993).any (fun e => e.spelling == "计划经济")
#guard (establishSystem.termOccurrencesAt .amended1993).any (fun e =>
  e.declaresTerm && e.spelling == "社会主义市场经济" && e.source.provision.edition == "1993-03-29")
#guard !(establishSystem.termOccurrencesAt .amended1988).any (fun e => e.spelling == "社会主义市场经济")
#guard CnLaw.Semantics.Constitution.NonPublicEconomy.marketComponent.marketEconomyTerm.declaration ==
  `CnLaw.Semantics.Constitution.NonPublicEconomy.marketComponent.marketEconomyTerm
#guard regulateEconomy.model.expected.duties .established regulateEconomy.state
  == [(.duty, regulateEconomy.legislation, .established), (.duty, regulateEconomy.coordination, .established)]

private def queriedDisorder (e : Edition) (s : FactStatus) (action : ObjectId)
    (target : ObjectId := if action == prohibitDisorder.planHarm then prohibitDisorder.nationalPlan
      else prohibitDisorder.socialOrder) :=
  (prohibitDisorder.modelAt e).map fun m =>
    m.expected.2 .established
      (fun who basis => if who == prohibitDisorder.prohibitingState && basis == prohibitDisorder.legalBasis
        then s else .negated)
      (fun who => if who == prohibitDisorder.person then .established else .negated)
      (fun fact object => if fact == action && object == target then .established else .negated)

#guard queriedDisorder .amended1988 .negated prohibitDisorder.planHarm == some .established
#guard queriedDisorder .amended1993 .established prohibitDisorder.planHarm == some .negated
#guard queriedDisorder .amended2018 .undetermined prohibitDisorder.disruption == some .undetermined
#guard queriedDisorder .amended2018 .established prohibitDisorder.disruption == some .established

private def deleteBinding (field : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let edited := match label with
      | .terminal category token =>
        if category.anchor.any (·.slot == field) then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else label
      | _ => label
    RoseTree.node edited children

private def rejectsMissingBinding (edition : Edition) (slot : Lean.Name) : Bool :=
  ((prohibitDisorder.retainedSyntax edition).join).any fun tree =>
    let damaged := deleteBinding slot tree
    (tree.components.map (·.text)) == (damaged.components.map (·.text)) &&
    (prohibitDisorder.retainedSource.evaluate edition damaged).isNone

#guard rejectsMissingBinding .amended1993 `prohibitingState
#guard rejectsMissingBinding .amended1993 `legalBasis
#guard rejectsMissingBinding .amended1988 `planHarm
#guard rejectsMissingBinding .amended1988 `nationalPlan
#guard rejectsMissingBinding .amended1993 `socialOrder

#guard ((establishSystem.retainedSyntax .enacted1982).join).any fun tree =>
  let damaged := deleteBinding `basis tree
  (damaged.components.map (·.text)) == (tree.components.map (·.text)) &&
  (establishSystem.retainedSource.evaluate .enacted1982 damaged).isNone

-- The published identifier survives relocation, while indexed auto-imports now
-- resolve to the module holding the 1993 definition, not the old 1999 use.
open Lean Elab Command in
run_cmd do
  let key := CnLaw.Semantics.Constitution.NonPublicEconomy.marketComponent.marketEconomyTerm.declaration
  let env ← getEnv
  let some idx := env.getModuleIdxFor? key | throwError "missing relocated term owner"
  unless env.header.moduleNames[idx.toNat]! == `CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder» do
    throwError "wrong module for the retained public term identifier"

#guard coordinateWithPlanning.planningMeasures .established coordinateWithPlanning.state
  (fun means action aspect =>
    if means == coordinateWithPlanning.planningBalance && action == coordinateWithPlanning.planning &&
      aspect == coordinateWithPlanning.integrated then .established
    else if means == coordinateWithPlanning.marketAid && action == coordinateWithPlanning.adjust &&
      aspect == coordinateWithPlanning.assistance then .undetermined else .negated)
  (fun action economy development proportion =>
    if action == coordinateWithPlanning.ensure && economy == coordinateWithPlanning.economy &&
      development == coordinateWithPlanning.development && proportion == coordinateWithPlanning.proportion
      then .established else .negated)
  == ([(coordinateWithPlanning.planningBalance, .established), (coordinateWithPlanning.marketAid, .undetermined)],
    .established)
#guard regulateEconomy.assessDuties .established regulateEconomy.state
  (fun action object aspect =>
    if action == regulateEconomy.strengthen && object == regulateEconomy.legislation &&
      aspect == regulateEconomy.legislationDomain then .established
    else if action == regulateEconomy.improve && object == regulateEconomy.coordination &&
      aspect == regulateEconomy.macroScope then .undetermined else .negated)
  == [(.duty, regulateEconomy.legislation, .established), (.duty, regulateEconomy.coordination, .undetermined)]

#guard queriedDisorder .amended1988 .established prohibitDisorder.planHarm prohibitDisorder.socialOrder
  == some .negated
#guard queriedDisorder .amended2018 .established prohibitDisorder.disruption prohibitDisorder.nationalPlan
  == some .negated
