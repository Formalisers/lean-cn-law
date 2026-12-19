import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.Land

private def rows := article10.reviewProjection.sentences
#guard rows.length == 35
#guard (rows.filter (·.source.provision.paragraph == "4")).length == 11
#guard (rows.filter (·.legacyDeclarationKey == `transferLandUse)).length == 5
#guard (rows.filter (·.legacyDeclarationKey == `transferLandUse)).all
  (·.source.provision.paragraph == "4")

#guard urbanLand.model.expected.applies .established .undetermined == .undetermined
#guard collectiveLand.model.expected.rural (.established, .negated, .established, .negated) == .established
#guard collectiveLand.model.expected.rural (.established, .negated, .established, .established) == .negated
#guard collectiveLand.model.expected.rural (.established, .established, .negated, .undetermined) == .undetermined
#guard collectiveLand.model.expected.listed (.established, .negated, .established, .negated) == .established

-- The returned statuses are power under this paragraph and the accompanying
-- compensation duty stated here, not actual compensation or duties under other laws.
#guard (acquireLand.modelAt .amended1999).any (fun m =>
  m.expected (.established, .established, .established, .established, .negated, .established)
    == (.negated, .negated))
#guard (acquireLand.modelAt .amended1999).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .established)
    == (.established, .negated))
#guard (acquireLand.modelAt .amended2004).any (fun m =>
  m.expected (.established, .established, .established, .established, .negated, .established)
    == (.established, .established))
#guard (acquireLand.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .established)
    == (.established, .established))
#guard (acquireLand.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .undetermined, .negated, .established, .established)
    == (.undetermined, .undetermined))
#guard (acquireLand.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .negated)
    == (.established, .negated))

private def rentalOnly : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus ×
    FactStatus × FactStatus × FactStatus × FactStatus :=
  (.established, .negated, .established, .negated, .negated, .established, .negated, .undetermined, .established)
#guard (prohibitLandTransfer.modelAt .enacted1982).any
  (fun m => m.expected.activeStatus rentalOnly == .established)
#guard (prohibitLandTransfer.modelAt .amended1988).any
  (fun m => m.expected.activeStatus rentalOnly == .negated)
#guard (prohibitLandTransfer.modelAt .amended2018).any (fun m =>
  m.expected.activeStatus
    (.established, .established, .negated, .negated, .negated, .negated, .established, .undetermined, .established)
    == .undetermined)

#guard transferLandUse.model.expected.rule.effect == .permission
#guard transferLandUse.model.expected.rule.activeStatus (.established, .negated, .established) == .negated
#guard transferLandUse.model.expected.rule.activeStatus (.established, .established, .undetermined) == .undetermined
#guard useLandReasonably.model.expected.rule.effect == .duty
#guard useLandReasonably.model.expected.rule.activeStatus (.established, .negated, .established, .established)
  == .established

#guard [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018].all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2, 3, 4, 5].all fun p =>
      let rs := rows.filter (fun row =>
        row.source.provision.edition == ref.key && row.source.provision.paragraph == toString p)
      (sourceAt? ref 10 p).any fun src =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

private def rewriteRequisition (tree : ClauseTree ReviewTypeBinding) (move : Bool) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let label := match tag with
      | .terminal category token =>
        if token.text == "征用" then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else if move && token.text == "征收" then
          let wrong : Anchor := ⟨`requisition, .coordination⟩
          .terminal { category with tokenLayout := .anchored wrong, anchor := some wrong } token
        else tag
      | _ => tag
    RoseTree.node label children

private def rejectsMissingOrMovedRequisition (e : Edition) (move : Bool) : Bool :=
  ((acquireLand.retainedSyntax e).join).any fun input =>
    let bad := rewriteRequisition input move
    (bad.components.map (·.text)) == (input.components.map (·.text)) &&
    (acquireLand.retainedSource.evaluate e bad).isNone

#guard rejectsMissingOrMovedRequisition .amended1999 false
#guard rejectsMissingOrMovedRequisition .amended2004 false
#guard rejectsMissingOrMovedRequisition .amended2004 true
#guard ((acquireLand.retainedSyntax .amended2004).join).any fun tree =>
  ((rewriteRequisition tree true).boundWordValueAt ⟨`requisition, .coordination⟩
    "征用" acquireLand.requisition).isNone
#guard acquireLand.requisition == acquireLand.earlierRequisition

#guard urbanLand.ownershipFor .established
  (fun key => if key == urbanLand.city || key == urbanLand.land then .established else .negated) ==
  (.established, some urbanLand.state)
#guard urbanLand.ownershipFor .established
  (fun key => if key == urbanLand.land then .established else .undetermined) == (.undetermined, none)
#guard [collectiveLand.ruralArea, collectiveLand.suburbanArea].all fun area =>
  let classify := fun key =>
    if key == collectiveLand.ruralLand || key == area then .established else .negated
  collectiveLand.ruralOwnershipFor .established classify (fun _ => .negated) == .established &&
  collectiveLand.ruralOwnershipFor .established classify (fun _ => .established) == .negated &&
  collectiveLand.ruralOwnershipFor .established classify (fun _ => .undetermined) == .undetermined
#guard [collectiveLand.homestead, collectiveLand.reservedPlot, collectiveLand.reservedHill].all fun kind =>
  collectiveLand.listedOwnershipFor .established
    (fun key => if key == kind then .established else .negated) == .established
#guard (acquireLand.modelAt .amended2004).any (fun m =>
  m.expected (.established, .established, .established, .established, .negated, .negated)
    == (.established, .negated))
#guard (acquireLand.modelAt .amended2004).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .undetermined)
    == (.established, .undetermined))

#guard transferLandUse.landUse != urbanLand.land
#guard transferLandUse.transferStatus .established
  (fun action target =>
    if action == transferLandUse.action && target == transferLandUse.landUse
    then .established else .negated)
  (fun key => if key == transferLandUse.legalBasis then .established else .undetermined)
  == .established
#guard transferLandUse.transferStatus .established
  (fun _ target => if target == urbanLand.land then .established else .negated)
  (fun _ => .established) == .negated
#guard transferLandUse.transferStatus .established
  (fun _ _ => .established) (fun _ => .undetermined) == .undetermined

#guard [useLandReasonably.organization, useLandReasonably.person].all fun subject =>
  useLandReasonably.dutyFor .established
    (fun key => if key == subject then .established else .negated)
    (fun action target => if action == useLandReasonably.uses && target == urbanLand.land
      then .established else .undetermined) ==
    (.established, some (.duty, useLandReasonably.useAction, useLandReasonably.reasonable, urbanLand.land))
#guard useLandReasonably.dutyFor .established (fun _ => .established)
  (fun _ _ => .undetermined) == (.undetermined, none)

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  let spell := fun node => String.join ((PhraseStructure.Tree.terminals node).map (·.2))
  row.tree.subtrees.any (fun node => spell node == whole &&
    parts.all (fun part => node.children.any (fun child => spell child == part)))

#guard (rows.filter (·.legacyDeclarationKey == `prohibitLandTransfer)).all fun row =>
  childrenHave row "以其他形式非法转让" ["以其他形式", "非法", "转让"]
#guard (rows.filter (fun row => row.legacyDeclarationKey == `acquireLand &&
  row.source.quotation.endsWith "并给予补偿。")).all fun row =>
  childrenHave row "征收或者征用并给予补偿" ["征收或者征用", "并", "给予补偿"]
#guard transferLandUse.termEntries.any (fun occurrence =>
  occurrence.declaresTerm && occurrence.spelling == "土地的使用权" &&
    occurrence.source.provision.edition == "1988-04-12" &&
    !(occurrence.recordedWindows.any (fun window => window.1 == "1982-12-04")))

#guard collectiveLand.ruralHolding .established
  (fun key => if key == collectiveLand.ruralLand || key == collectiveLand.ruralArea
    then .established else .negated) (fun _ => .undetermined) == (.undetermined, none)
#guard collectiveLand.listedHolding .established
  (fun key => if key == collectiveLand.homestead then .established else .negated) ==
    (.established, some collectiveLand.collectiveOwner)

private def suburbanLandEvidence (id : CnLaw.Objects.ObjectId) : FactStatus :=
  if id == collectiveLand.ruralLand || id == collectiveLand.suburbanArea then .established else .negated

#guard urbanLand.urbanHoldingCharacter.subject == urbanLand.state
#guard collectiveLand.suburbIdentity.subject == collectiveLand.suburbanArea
#guard collectiveLand.suburbIdentity.property == urbanLand.city
#guard collectiveLand.suburbanArea != urbanLand.city
#guard collectiveLand.ruralOwnershipFromLegalEvidence .established suburbanLandEvidence
  (fun _ _ => .undetermined) (fun _ => .established) == .undetermined
#guard collectiveLand.ruralOwnershipFromLegalEvidence .established suburbanLandEvidence
  (fun statute rule =>
    if statute == collectiveLand.exceptionLaw && rule == collectiveLand.exceptionProvision
    then .established else .negated)
  (fun id => if id == collectiveLand.stateOwnershipException then .established else .negated) == .negated
#guard collectiveLand.listedHoldingCharacter == collectiveLand.ruralHoldingCharacter

private def hasCompensationAction (edition : Edition) : Bool :=
  ((acquireLand.retainedSyntax edition).join).any fun tree =>
    ((tree.boundWordValueAt ⟨`provideCompensation, .predicate⟩ "给予" acquireLand.provideCompensation).join).isSome

#guard [Edition.enacted1982, .amended1988, .amended1993, .amended1999].all
  (fun e => !hasCompensationAction e)
#guard [Edition.amended2004, .amended2018].all hasCompensationAction
#guard transferLandUse.landUseCharacter.subject == transferLandUse.landUse
#guard transferLandUse.landUseCharacter.property.1 == urbanLand.land
#guard transferLandUse.landUse != urbanLand.land
#guard transferLandUse.transferBasisCharacter.subject == transferLandUse.legalBasis

private def transferWithSource (object law provision : CnLaw.Objects.ObjectId)
    (effect : Organization.FactStatus) :=
  transferLandUse.transferStatusFromSource .established
    (fun action target =>
      if action == transferLandUse.action && target == object then .established else .negated)
    (fun statute rule =>
      if statute == law && rule == provision then effect else .undetermined)

#guard transferWithSource transferLandUse.landUse transferLandUse.transferLaw
  transferLandUse.legalBasis .established == .established
#guard transferWithSource transferLandUse.landUse transferLandUse.transferLaw
  transferLandUse.legalBasis .negated == .negated
#guard transferWithSource transferLandUse.landUse transferLandUse.transferLaw
  transferLandUse.legalBasis .undetermined == .undetermined
#guard transferWithSource transferLandUse.landUse ⟨"case.unrelated-statute"⟩
  transferLandUse.legalBasis .established == .undetermined
#guard transferWithSource transferLandUse.landUse transferLandUse.transferLaw
  ⟨"case.unrelated-provision"⟩ .established == .undetermined
#guard transferWithSource urbanLand.land transferLandUse.transferLaw
  transferLandUse.legalBasis .established == .negated

#guard [Edition.amended2004, .amended2018].all (fun edition =>
  (acquireLand.modelAt edition).any fun m =>
    [(FactStatus.established, FactStatus.negated), (.negated, .established)].all fun (taking, requisition) =>
      m.expected (.established, .negated, .established, taking, requisition, .established) ==
        (.negated, .negated) &&
      m.expected (.established, .established, .established, taking, requisition, .undetermined) ==
        (.established, .undetermined))
