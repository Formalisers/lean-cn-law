import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.CollectiveEnterprise

private def sentences := article17.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

#guard (economicAutonomy.modelAt .enacted1982).any (fun m =>
  m.expected.2.1.effect == .right &&
  m.expected.2.1.activeStatus (.established, .established, .established, .negated) == .negated)
#guard (economicAutonomy.modelAt .amended1993).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .established, .negated) == .established)
#guard (economicAutonomy.modelAt .amended2018).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .undetermined, .established) == .undetermined)

#guard (democraticGovernance.modelAt .amended1988).any (fun m =>
  m.expected.2.2.1 (.established, .established, .undetermined, .established, .established, .negated, .negated)
    == (.undetermined, .negated, .negated))
#guard (democraticGovernance.modelAt .amended1993).any (fun m =>
  m.expected.2.2.1 (.established, .established, .undetermined, .established, .negated, .established, .established)
    == (.negated, .established, .established))
#guard (democraticGovernance.modelAt .amended2018).any (fun m =>
  m.expected.2.1.effect == .duty &&
  m.expected.2.1.activeStatus (.established, .established, .undetermined) == .established &&
  m.expected.2.2.1 (.established, .established, .established, .undetermined, .established, .negated, .established)
    == (.undetermined, .negated, .undetermined))

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2].all fun p =>
      let rs := sentences.filter (fun r =>
        r.source.provision.edition == ref.key && r.source.provision.paragraph == toString p)
      (sourceAt? ref 17 p).any fun original =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == original.quotation)

private def economicActivity (e : Edition) (law plan : FactStatus) :=
  (economicAutonomy.modelAt e).map fun m =>
    m.expected.2.2 .established (fun id => if id == economicAutonomy.organization then .established else .negated)
      (fun condition statute scope =>
        if condition == economicAutonomy.compatibleLaw && statute == economicAutonomy.law &&
          scope == economicAutonomy.relevance then law else .negated)
      (fun condition guidance planId issuer =>
        if condition == economicAutonomy.planDirection && guidance == economicAutonomy.guidance &&
          planId == economicAutonomy.guidancePlan && issuer == economicAutonomy.guidanceIssuer then plan else .negated)

#guard economicActivity .enacted1982 .established .undetermined == some .undetermined
#guard economicActivity .amended1993 .established .undetermined == some .established
#guard economicActivity .amended2018 .undetermined .established == some .undetermined
#guard (economicAutonomy.termOccurrencesAt .enacted1982).any
  (fun e => e.declaresTerm && e.spelling == "集体经济组织")
#guard (democraticGovernance.termOccurrencesAt .amended2018).any
  (fun e => !e.declaresTerm && e.spelling == "民主管理")

private def governance (edition : Edition) (which : Option Lean.Name) (basis workers : FactStatus) :=
  (governanceForSyntax edition which).toOption.map fun run =>
    run .established (fun id => if id == economicAutonomy.organization then .established
      else if id == democraticGovernance.workers then workers else .negated)
      (fun statute law => if (law == democraticGovernance.oldLaw && statute == democraticGovernance.oldStatute) ||
          (law == democraticGovernance.newLaw && statute == democraticGovernance.newStatute)
        then basis else .negated)
      (fun act obj role => if obj == democraticGovernance.personnel && role == democraticGovernance.personnelRole &&
          [democraticGovernance.elect, democraticGovernance.remove].contains act then .established
        else if act == democraticGovernance.majorQuestion && obj == democraticGovernance.majorQuestion &&
          role == democraticGovernance.major then .established else .negated)

#guard governance .enacted1982 none .negated .established ==
  some (.negated, .established, .established, .established)
#guard governance .amended1993 none .undetermined .negated ==
  some (.established, .undetermined, .undetermined, .undetermined)
#guard governance .amended1993 (some `personnelOnly) .undetermined .negated ==
  some (.established, .undetermined, .undetermined, .established)
#guard governance .enacted1982 (some `personnelOnly) .established .established == none
#guard governance .amended2018 (some `unknown) .established .established == none

private def removeSlot (slot : Lean.Name) (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let newLabel := match label with
      | .terminal cat token =>
        if cat.anchor.any (·.slot == slot) then
          .terminal { cat with tokenLayout := .token, anchor := none } token else label
      | _ => label
    RoseTree.node newLabel children

#guard ((democraticGovernance.retainedSyntax .amended2018).join).any fun original =>
  let bad := removeSlot `newLaw original
  (original.components.map (·.text)) == (bad.components.map (·.text)) &&
  (democraticGovernance.retainedSource.evaluate .amended2018 bad).isNone

private def redirectPersonnelTarget (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let text := String.join (children.flatMap fun (part : ClauseTree ReviewTypeBinding) =>
      part.components.map (·.text))
    let note := label.cat.note.getD { description := "" }
    let updated := if note.syntaxRef == some `personnelOperations then
      some { note with syntaxRef := none }
      else if text == "决定经营管理的重大问题" then some { note with syntaxRef := some `personnelOperations }
      else label.cat.note
    let result := match label with
      | .phrase category kind => .phrase { category with note := updated } kind
      | _ => label
    RoseTree.node result children

#guard ((democraticGovernance.retainedSyntax .amended2018).join).any fun original =>
  let redirected := redirectPersonnelTarget original
  (original.components.map (·.text)) == (redirected.components.map (·.text)) &&
  redirected.syntaxReferenceProblems.isEmpty &&
  match governanceForSyntaxTree redirected (some `personnelOnly) with
  | .error .invalidCandidateTree => true
  | _ => false

#guard (governanceForSyntax .amended2018 none).toOption.any (fun query =>
  query .established
    (fun id => if id == economicAutonomy.organization then .established else .negated)
    (fun _ _ => .established)
    (fun act target kind =>
      if act == democraticGovernance.elect && target == democraticGovernance.majorQuestion then .established
      else if act == democraticGovernance.remove && target == democraticGovernance.personnel &&
          kind == democraticGovernance.personnelRole then .undetermined else .negated)
    == (.established, .negated, .undetermined, .negated))
#guard ((economicAutonomy.retainedSyntax .enacted1982).join).any fun original =>
  let damaged := removeSlot `guidance original
  (original.components.map (·.text)) == (damaged.components.map (·.text)) &&
  (economicAutonomy.retainedSource.evaluate .enacted1982 damaged).isNone
