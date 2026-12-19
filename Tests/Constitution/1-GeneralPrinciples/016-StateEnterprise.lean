import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.StateEnterprise

private def sentences := article16.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard operateAutonomously.stateRun != operateAutonomously.stateOwned

#guard (operateAutonomously.modelAt .enacted1982).any (fun m =>
  m.expected.2.1.effect == .right &&
  m.expected.2.1.activeStatus (.established, .established, .established, .established, .negated) == .negated)
#guard (operateAutonomously.modelAt .amended1988).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .established, .undetermined, .established)
    == .undetermined)
#guard (operateAutonomously.modelAt .amended1993).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .established, .undetermined, .negated) == .established)
#guard (operateAutonomously.modelAt .amended2018).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .undetermined, .established, .established)
    == .undetermined)

#guard (democraticManagement.modelAt .enacted1982).any (fun m => m.expected.1 == operateAutonomously.stateRun)
#guard (democraticManagement.modelAt .amended2018).any (fun m =>
  m.expected.1 == operateAutonomously.stateOwned && m.expected.2.1.effect == .duty &&
  m.expected.2.1.activeStatus (.established, .established) == .established &&
  m.expected.2.2.1 (.established, .negated, .established) == .established &&
  m.expected.2.2.1 (.established, .negated, .undetermined) == .undetermined &&
  m.expected.2.2.1 (.negated, .established, .negated) == .negated)

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2].all fun p =>
      let rs := sentences.filter (fun r =>
        r.source.provision.edition == ref.key && r.source.provision.paragraph == toString p)
      (sourceAt? ref 16 p).any fun original =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == original.quotation)

private def autonomy (e : Edition) (law leads plan : FactStatus) :=
  (operateAutonomously.modelAt e).map fun m =>
    m.expected.2.2 .established
      (fun kind id => if kind == operateAutonomously.runEnterprise && id == m.expected.1 then .established else .negated)
      (fun statute prescription id => if id == operateAutonomously.legalScope && statute == operateAutonomously.statute &&
        prescription == operateAutonomously.prescription then law else .negated)
      (fun id object who =>
        if id == operateAutonomously.follow && object == operateAutonomously.leadership &&
          who == operateAutonomously.leader then leads
        else if id == operateAutonomously.fulfill && object == operateAutonomously.plan &&
          who == operateAutonomously.planIssuer then plan else .negated)

#guard autonomy .amended1988 .established .negated .established == some .negated
#guard autonomy .amended1988 .established .established .undetermined == some .undetermined
#guard autonomy .amended1993 .established .negated .undetermined == some .established
#guard autonomy .amended2018 .undetermined .established .established == some .undetermined

private def management (e : Edition) (law congress other : FactStatus) :=
  (democraticManagement.modelAt e).map fun m =>
    m.expected.2.2.2 .established
      (fun kind id => if kind == democraticManagement.runEnterprise && id == m.expected.1 then .established else .negated)
      (fun statute id => if id == democraticManagement.law && statute == democraticManagement.statute
        then law else .negated)
      (fun id facet => if id == democraticManagement.congress &&
          [democraticManagement.workers, democraticManagement.representation, democraticManagement.democraticCharacter].contains facet
        then congress
        else if id == democraticManagement.others &&
          [democraticManagement.openForm, democraticManagement.democraticCharacter].contains facet then other else .negated)

#guard management .amended2018 .established .negated .established == some (.established, .established)
#guard management .amended2018 .undetermined .established .negated == some (.established, .undetermined)
#guard management .enacted1982 .established .established .negated == some (.established, .established)
#guard management .amended1993 .negated .established .established == some (.established, .negated)

#guard (operateAutonomously.termOccurrencesAt .enacted1982).any fun e =>
  e.declaresTerm && e.spelling == "国营企业"
#guard (operateAutonomously.termOccurrencesAt .amended1993).any fun e =>
  e.declaresTerm && e.spelling == "国有企业"
#guard (democraticManagement.termOccurrencesAt .amended2018).any fun e =>
  !e.declaresTerm && e.spelling == "国有企业"
#guard (democraticManagement.termOccurrencesAt .enacted1982).any fun e =>
  e.declaresTerm && e.spelling == "民主管理"

private def removeBound (slot : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal category token =>
        if category.anchor.any (·.slot == slot) then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else label
      | _ => label
    RoseTree.node result children

#guard [`follow, `fulfill, `oldRight].all fun slot =>
  ((operateAutonomously.retainedSyntax .enacted1982).join).any fun real =>
    let bad := removeBound slot real
    (real.components.map (·.text)) == (bad.components.map (·.text)) &&
    (operateAutonomously.retainedSource.evaluate .enacted1982 bad).isNone
#guard ((democraticManagement.retainedSyntax .amended2018).join).any fun real =>
  let bad := removeBound `others real
  (real.components.map (·.text)) == (bad.components.map (·.text)) &&
  (democraticManagement.retainedSource.evaluate .amended2018 bad).isNone


#guard ((operateAutonomously.retainedSyntax .amended1993).join).any fun real =>
  let bad := removeBound `newRight real
  (real.components.map (·.text)) == (bad.components.map (·.text)) &&
  (operateAutonomously.retainedSource.evaluate .amended1993 bad).isNone

#guard (operateAutonomously.modelAt .amended1988).any (fun m =>
  m.expected.2.2 .established (fun _ _ => .established) (fun _ _ _ => .established)
    (fun act target _ =>
      if act == operateAutonomously.follow && target == operateAutonomously.plan then .established
      else if act == operateAutonomously.fulfill && target == operateAutonomously.plan then .established
      else .negated) == .negated)
#guard (democraticManagement.modelAt .amended2018).any (fun m =>
  m.expected.2.2.2 .established (fun _ _ => .established) (fun _ _ => .established)
    (fun mode facet =>
      if mode == democraticManagement.congress then
        if facet == democraticManagement.representation then .undetermined else .established
      else .negated) == (.established, .undetermined))
#guard ((operateAutonomously.retainedSyntax .amended1988).join).any fun real =>
  let bad := removeBound `plan real
  (real.components.map (·.text)) == (bad.components.map (·.text)) &&
  (operateAutonomously.retainedSource.evaluate .amended1988 bad).isNone
