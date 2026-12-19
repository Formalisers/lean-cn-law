import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«011-NonPublicEconomy»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.LegalModel CnLaw.Objects CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.NonPublicEconomy

private def sentences := article11.reviewProjection.sentences
#guard sentences.length == 24
private def rights := sentences.filter (·.legacyDeclarationKey == `protectRights)
#guard rights.length == 6
#guard rights.map (·.source.provision.paragraph) == ["1", "1", "1", "2", "2", "2"]

#guard individualSupplement.model.expected.supplement (.established, .established, .undetermined)
  == .undetermined
#guard marketComponent.model.expected.component (.established, .negated, .negated, .established, .established)
  == .established
#guard marketComponent.model.expected.component (.established, .established, .negated, .negated, .negated)
  == .negated
#guard marketComponent.model.expected.component (.established, .negated, .negated, .undetermined, .established)
  == .undetermined

#guard (protectRights.modelAt .enacted1982).any (fun m =>
  m.expected.1.activeStatus (.established, .negated, .established, .negated, .established) == .negated)
#guard (protectRights.modelAt .amended1999).any (fun m =>
  m.expected.1.activeStatus (.established, .negated, .established, .negated, .established) == .established)
#guard (protectRights.modelAt .amended1999).any (fun m =>
  m.expected.1.activeStatus (.established, .negated, .negated, .established, .established) == .negated)
#guard (protectRights.modelAt .amended2004).any (fun m =>
  m.expected.1.activeStatus (.established, .negated, .negated, .established, .established) == .established)
#guard (protectRights.modelAt .amended2018).any (fun m =>
  m.expected.1.activeStatus (.established, .established, .negated, .negated, .undetermined) == .undetermined)

-- The historical subject choice and each protected object's own evidence
-- are read from the selected tree, not from generic unlinked inputs.
#guard (protectRights.modelAt .amended1999).any (fun m =>
  m.expected.2 .established protectRights.state
    (fun id => if id == permitPrivateEconomy.privateEconomy then .established else .negated)
    (fun law target => if law == protectRights.lawfulness && target == protectRights.right
      then .established else .undetermined)
  == [(.duty, protectRights.right, .established), (.duty, protectRights.interest, .undetermined)])
#guard (protectRights.modelAt .enacted1982).any (fun m =>
  (m.expected.2 .established protectRights.state
    (fun id => if id == permitPrivateEconomy.privateEconomy then .established else .negated)
    (fun _ _ => .established)).all (·.2.2 == .negated))

#guard permitPrivateEconomy.model.expected.permission.effect == .permission
#guard permitPrivateEconomy.model.expected.permission.activeStatus
  (.established, .established, .established, .negated, .established) == .established
#guard permitPrivateEconomy.model.expected.permission.activeStatus
  (.established, .established, .undetermined, .established, .negated) == .undetermined
#guard protectAndAdministerPrivate.model.expected.protection.activeStatus
  (.established, .established, .negated) == .negated
#guard protectAndAdministerPrivate.model.expected.administration .established .established == .established

-- Check against the pinned edition source, not against the same tree twice.
#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2, 3].all fun p =>
      let rs := sentences.filter (fun row =>
        row.source.provision.edition == ref.key && row.source.provision.paragraph == toString p)
      match sourceAt? ref 11 p with
      | none => rs.isEmpty
      | some src => !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

private def competenceExamples (e : Edition) (supervise manage : FactStatus) (development : FactStatus := .established) :
    List (List (NKind × ObjectId × FactStatus) × List (NKind × ObjectId × FactStatus)) :=
  if !(editionFamily.reference? e).any (fun ref => sentences.any (fun row =>
    row.legacyDeclarationKey == `promoteAndSupervise && row.source.provision.edition == ref.key)) then [] else
    let authored := promoteAndSupervise.syntax
    let result := (authored.layout.tree? (authored.components.map (·.text))).bind fun tree =>
      promoteAndSupervise.model.expected.evaluate tree
      .established promoteAndSupervise.state
      (fun id => if id == marketComponent.nonPublicEconomy then .established else .negated)
      (fun id target => if id == marketComponent.nonPublicEconomy && target == promoteAndSupervise.development
        then development else .negated)
      (fun implementation act basis =>
        if implementation != promoteAndSupervise.implementation || basis != promoteAndSupervise.legalBasis then .negated
        else if act == promoteAndSupervise.supervise then supervise else manage)
    result.toList

#guard (competenceExamples .amended1999 .established .established).isEmpty
#guard (competenceExamples .amended2004 .negated .established).any (fun (promote, supervise) =>
  promote == [(.duty, promoteAndSupervise.encourage, .established),
              (.duty, promoteAndSupervise.support, .established),
              (.duty, promoteAndSupervise.guide, .established)] &&
  supervise == [(.duty, promoteAndSupervise.supervise, .negated), (.duty, promoteAndSupervise.manage, .established)])
#guard (competenceExamples .amended2018 .established .undetermined).any (fun (promote, supervise) =>
  promote.all (·.2.2 == .established) &&
  supervise == [(.duty, promoteAndSupervise.supervise, .established), (.duty, promoteAndSupervise.manage, .undetermined)])

private def withoutLegalMarker (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let label := match tag with
      | .terminal category token =>
        if token.text == "法" then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else tag
      | _ => tag
    RoseTree.node label children

#guard
  let tree := promoteAndSupervise.syntax
  let bad := withoutLegalMarker tree
  (bad.components.map (·.text)) == (tree.components.map (·.text)) &&
  (bad.layout.tree? (bad.components.map (·.text))).any (fun shifted =>
    (promoteAndSupervise.model.expected.evaluate shifted .established promoteAndSupervise.state
      (fun _ => .established) (fun _ _ => .established) (fun _ _ _ => .established)).isNone)

#guard individualSupplement.termEntries.any (fun e => e.declaresTerm && e.spelling == "个体经济" &&
  e.source.provision.edition == "1982-12-04")
#guard permitPrivateEconomy.termEntries.any (fun e => e.declaresTerm && e.spelling == "私营经济" &&
  e.source.provision.edition == "1988-04-12")
#guard marketComponent.termEntries.any (fun e => e.declaresTerm && e.spelling == "非公有制经济" &&
  e.source.provision.edition == "1999-03-15")
#guard marketComponent.termEntries.any (fun e => !e.declaresTerm && e.spelling == "社会主义市场经济" &&
  e.source.provision.edition == "1999-03-15")
#guard marketComponent.marketEconomy ==
  CnLaw.Semantics.Constitution.EconomicOrder.establishSystem.market


#guard administerIndividual.model.expected.actions .established administerIndividual.state
    (fun id => if id == individualSupplement.individualEconomy then .established else .negated)
    (fun action means => if means != administerIndividual.administrativeMeans then .negated
      else if action == administerIndividual.helpIndividual then .undetermined else .established)
  == [(administerIndividual.guideIndividual, .established),
      (administerIndividual.helpIndividual, .undetermined),
      (administerIndividual.superviseIndividual, .established)]
#guard administerIndividual.termEntries.any (fun e =>
  e.declaresTerm && e.spelling == "行政管理" && e.source.provision.edition == "1982-12-04")

#guard individualSupplement.supplementTarget.subject == individualSupplement.individualEconomy
#guard individualSupplement.supplementWithSource .established (fun _ => .established)
  (fun _ _ _ => .undetermined) == .undetermined
#guard individualSupplement.supplementWithSource .established (fun _ => .established)
  (fun statute rule scope =>
    if statute == individualSupplement.individualScopeLaw &&
      rule == individualSupplement.individualScopePrescription && scope == individualSupplement.individualScope
    then .established else .negated) == .established
#guard [permitPrivateEconomy.existence, permitPrivateEconomy.development].all (fun branch =>
  permitPrivateEconomy.permissionFromSource permitPrivateEconomy.permittingState .established
    (fun key => if key == permitPrivateEconomy.privateEconomy then .established else .negated)
    (fun _ _ _ => .established)
    (fun key => if key == branch then .established else .negated) == .established)
#guard permitPrivateEconomy.permissionFromSource permitPrivateEconomy.permittingState .established
  (fun _ => .established) (fun _ _ _ => .undetermined) (fun _ => .established) == .undetermined

#guard marketComponent.componentTarget.subject == marketComponent.marketEconomy
#guard marketComponent.componentTarget.property.2.1 != individualSupplement.supplementRelation
#guard marketComponent.componentFromSource .established
  (fun head character =>
    if head == marketComponent.nonPublicEconomy && character == marketComponent.nonPublicCharacter
      then .established else .negated)
  (fun statute provision scope =>
    if statute == marketComponent.marketScopeLaw && provision == marketComponent.marketScopeProvision &&
        scope == marketComponent.marketScope then .established else .negated) == .established
#guard marketComponent.componentFromSource .established
  (fun head character =>
    if head == marketComponent.listedPrivateHead && character == marketComponent.listedPrivateCharacter
      then .established else .negated)
  (fun _ _ _ => .undetermined) == .undetermined
#guard marketComponent.componentFromSource .established
  (fun head character =>
    if head == marketComponent.listedPrivateHead && character == marketComponent.listedIndividualCharacter
      then .established else .negated)
  (fun _ _ _ => .established) == .negated

-- Later inclusion of other non-public economies must not change rights in the earlier edition.
private def otherRightsAt (edition : Edition) (rightsStatus interestsStatus : FactStatus) :=
  (protectRights.modelAt edition).map fun m =>
    m.expected.2 .established protectRights.state
      (fun id => if id == marketComponent.nonPublicEconomy then .established else .negated)
      (fun law target => if law != protectRights.lawfulness then .negated
        else if target == protectRights.right then rightsStatus
        else if target == protectRights.interest then interestsStatus else .negated)

#guard otherRightsAt .amended1999 .established .established
  == some [(.duty, protectRights.right, .negated), (.duty, protectRights.interest, .negated)]
#guard otherRightsAt .amended2004 .negated .undetermined
  == some [(.duty, protectRights.right, .negated), (.duty, protectRights.interest, .undetermined)]
#guard otherRightsAt .amended2018 .undetermined .established
  == some [(.duty, protectRights.right, .undetermined), (.duty, protectRights.interest, .established)]

#guard administerIndividual.meansKind.subject == administerIndividual.administrativeMeans
#guard (administerIndividual.actions .established administerIndividual.state (fun _ => .established)
  (fun _ means => if means == administerIndividual.publicAdministration then .established else .undetermined)).all
  (fun (_, status) => status == .undetermined)
#guard privateSupplement.supplementRelation.subject == permitPrivateEconomy.privateEconomy
#guard privateSupplement.supplementRelation.property.1 != permitPrivateEconomy.privateEconomy
#guard privateSupplement.supplementFromSource .established
  (fun subject character =>
    if subject == permitPrivateEconomy.privateEconomy && character == permitPrivateEconomy.privateCharacter
      then .established else .negated) == .established
#guard privateSupplement.supplementFromSource .established
  (fun subject character =>
    if subject == individualSupplement.individualEconomy && character == individualSupplement.individualCharacter
      then .established else .negated) == .negated
#guard privateSupplement.supplementFromSource .undetermined (fun _ _ => .established) == .undetermined

#guard protectAndAdministerPrivate.protectedObjects .established protectAndAdministerPrivate.state
  (fun id nature => if id == permitPrivateEconomy.privateEconomy && nature == permitPrivateEconomy.privateCharacter
    then .established else .negated)
  (fun _ key => if key == protectAndAdministerPrivate.right then .negated else .undetermined)
  == [(.duty, protectAndAdministerPrivate.right, .negated), (.duty, protectAndAdministerPrivate.interest, .undetermined)]
#guard protectAndAdministerPrivate.regulation .established protectAndAdministerPrivate.state
  (fun id _ => if id == permitPrivateEconomy.privateEconomy then .established else .negated)
  (fun implementation key => if implementation != protectAndAdministerPrivate.implementation then .negated
    else if key == protectAndAdministerPrivate.supervise then .undetermined else .established)
  == [(protectAndAdministerPrivate.guide, .established), (protectAndAdministerPrivate.supervise, .undetermined),
      (protectAndAdministerPrivate.manage, .established)]
#guard (protectAndAdministerPrivate.regulation .established protectAndAdministerPrivate.state
  (fun id _ => if id == individualSupplement.individualEconomy then .established else .negated)
  (fun _ _ => .established)).all (·.2 == .negated)
#guard (administerIndividualAndPrivate.regulation .established administerIndividualAndPrivate.state
  (fun id nature => if id == individualSupplement.individualEconomy && nature == individualSupplement.individualCharacter
    then .established else .negated)
  (fun implementation key => if implementation == administerIndividualAndPrivate.implementation
    then if key == protectAndAdministerPrivate.manage then .undetermined else .established else .negated))
  == [(protectAndAdministerPrivate.guide, .established), (protectAndAdministerPrivate.supervise, .established),
      (protectAndAdministerPrivate.manage, .undetermined)]
#guard (administerIndividualAndPrivate.regulation .established administerIndividualAndPrivate.state
  (fun id _ => if id == marketComponent.nonPublicEconomy then .established else .negated)
  (fun _ _ => .established)).all (·.2 == .negated)


-- Unknown development scope affects every promotion duty, not either regulatory duty.
#guard (competenceExamples .amended2018 .established .established .undetermined).any (fun (promotion, regulation) =>
  promotion.all (·.2.2 == .undetermined) && regulation.all (·.2.2 == .established))

-- The two supervision actions must each read their own legal evidence.
#guard [CnLaw.Organization.FactStatus.established, .negated, .undetermined].all (fun a =>
  [CnLaw.Organization.FactStatus.established, .negated, .undetermined].all (fun b =>
    (competenceExamples .amended2018 a b .established).any (fun (promotion, regulation) =>
      promotion.all (·.2.2 == .established) && regulation.map (·.2.2) == [a, b])))
