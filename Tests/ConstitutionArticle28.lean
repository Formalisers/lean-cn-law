import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«028-PublicOrder»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.PublicOrder

private def sentences := article28.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

#guard (maintainPublicOrder.modelAt .amended1993).any (fun m =>
  m.expected.2.1 (.established, .negated, .established, .negated, .negated) == .established)
#guard (maintainPublicOrder.modelAt .amended1999).any (fun m =>
  m.expected.2.1 (.established, .negated, .established, .negated, .established) == .negated)
#guard (maintainPublicOrder.modelAt .amended2018).any (fun m =>
  m.expected.2.1 (.established, .negated, .negated, .established, .undetermined) == .undetermined)
#guard (maintainPublicOrder.modelAt .amended2018).any (fun m =>
  m.expected.2.1 (.established, .negated, .negated, .established, .established) == .established)
#guard (maintainPublicOrder.modelAt .amended2018).any (fun m =>
  m.expected.2.2.1 (.established, .established, .negated, .negated, .undetermined) == .undetermined &&
  m.expected.2.2.2.1 (.established, .undetermined) == .undetermined)

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    let rs := sentences.filter (fun row => row.source.provision.edition == ref.key)
    (sourceAt? ref 28 1).any fun src =>
      !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

#guard (sentences.filter fun row => ["1999-03-15", "2004-03-14", "2018-03-11"].contains
  row.source.provision.edition).all fun row =>
  row.tree.subtrees.any (fun node => node.children.map (String.join ∘ Tree.tokens) ==
    ["叛国和其他危害国家安全的", "犯罪活动"])

private def securityQuery (e : Edition) (named : ObjectId) (criminalStatus sanctionCrime : FactStatus) :=
  (maintainPublicOrder.modelAt e).map fun m =>
    m.expected.2.2.2.2 .established maintainPublicOrder.state (fun id =>
      if id == maintainPublicOrder.modernClass then criminalStatus
      else if id == named then .established else .negated) sanctionCrime

#guard (securityQuery .amended1993 maintainPublicOrder.historicalClass .negated .negated).any
  (fun r => r.1 == .established)
#guard (securityQuery .amended1999 maintainPublicOrder.historicalClass .established .negated).any
  (fun r => r.1 == .negated)
#guard (securityQuery .amended2018 maintainPublicOrder.treason .undetermined .negated).any
  (fun r => r.1 == .undetermined)
#guard (securityQuery .amended2018 maintainPublicOrder.publicOrderHarm .negated .undetermined).any
  (fun r => r.2.1 == .undetermined && r.2.2.1.all (·.2 == .negated))
#guard (securityQuery .amended2018 maintainPublicOrder.convicted .negated .undetermined).any
  (fun r => r.2.2.1 == [(maintainPublicOrder.punish, .established),
                     (maintainPublicOrder.rehabilitate, .established)])

#guard (securityQuery .amended2018 maintainPublicOrder.publicOrderHarm .negated .undetermined).any
  (fun r => r.2.2.2 == (.duty, maintainPublicOrder.maintain, maintainPublicOrder.order, .established))

private def eraseCrimeModel (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal cat token =>
        if cat.anchor.any (·.slot == `modernClass) then
          .terminal { cat with tokenLayout := .token, anchor := none } token else label
      | _ => label
    RoseTree.node result children
#guard ((maintainPublicOrder.retainedSyntax .amended1999).join).any fun tree =>
  let bad := eraseCrimeModel tree
  (tree.components.map (·.text)) == (bad.components.map (·.text)) &&
  (maintainPublicOrder.retainedSource.evaluate .amended1999 bad).isNone
#guard !(maintainPublicOrder.termOccurrencesAt .amended1993).any (·.spelling == "国家安全")
#guard (maintainPublicOrder.termOccurrencesAt .amended1999).any (fun t =>
  !t.declaresTerm && t.spelling == "国家安全")

private def caseId : ObjectId := ⟨"case.reviewed-record"⟩
private def misalignedCase : ObjectId := ⟨"case.other-record"⟩
private def namedPerson : ObjectId := ⟨"case.person"⟩

private def reviewedCase (classified : ObjectId) (conviction : FactStatus) :=
  orderDutiesOn .amended2018 .established maintainPublicOrder.state caseId namedPerson
    (fun incident cls => if incident == caseId &&
      [maintainPublicOrder.publicOrderHarm, maintainPublicOrder.securityHarm, maintainPublicOrder.modernActivity].contains cls
      then .established else .negated)
    (fun incident act target =>
      if incident == classified &&
        ((act == maintainPublicOrder.publicOrderHarm && target == maintainPublicOrder.publicSecurity) ||
         (act == maintainPublicOrder.securityHarm && target == maintainPublicOrder.nationalSecurity))
      then .established else .negated)
    (fun incident => if incident == caseId then conviction else .negated)
    (fun _ _ => .undetermined)

#guard (reviewedCase caseId .established).any (fun row =>
  row.1 == .established && row.2.1 == .established && row.2.2.1.all (·.2 == .undetermined))
#guard (reviewedCase caseId .undetermined).any (fun row =>
  row.1 == .undetermined && row.2.1 == .undetermined)
#guard (reviewedCase misalignedCase .established).any (fun row =>
  row.1 == .negated && row.2.1 == .negated)
