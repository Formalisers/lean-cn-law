import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«018-ForeignInvestment»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.ForeignInvestment

private def sentences := article18.reviewProjection.sentences
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12

private def permit := permitInvestment.model.expected.permit
#guard permit.effect == .permission
#guard permit.activeStatus
  (.established, .established, .negated, .negated, .established, .established,
    .established, .established, .negated, .negated, .negated) == .established
#guard permit.activeStatus
  (.established, .established, .established, .negated, .negated, .established,
    .negated, .undetermined, .established, .negated, .established) == .established
#guard permit.activeStatus
  (.established, .undetermined, .established, .negated, .negated, .established,
    .established, .established, .negated, .negated, .negated) == .undetermined
#guard permit.activeStatus
  (.established, .established, .established, .negated, .negated, .undetermined,
    .established, .established, .negated, .negated, .negated) == .undetermined
#guard permit.activeStatus
  (.established, .established, .established, .negated, .negated, .established,
    .established, .negated, .negated, .negated, .negated) == .negated

private def scope := entitiesComply.model.expected.scope
private def protection := protectEntities.model.expected.protection
#guard scope (.established, .negated, .negated, .established) == .established
#guard scope (.negated, .negated, .established, .established) == .negated
#guard scope (.undetermined, .established, .negated, .negated) == .undetermined
#guard entitiesComply.model.expected.rule.effect == .duty
#guard protection.effect == .right
#guard protection.activeStatus (.established, (.established, .negated, .negated, .established), .established)
  == .established
#guard protection.activeStatus (.established, (.established, .negated, .negated, .negated), .established)
  == .negated
#guard protection.activeStatus (.established, (.established, .established, .negated, .negated), .undetermined)
  == .undetermined

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2].all fun p =>
      let rs := sentences.filter (fun r =>
        r.source.provision.edition == ref.key && r.source.provision.paragraph == toString p)
      (sourceAt? ref 18 p).any fun source =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == source.quotation)

private def investmentAndCooperation (location investLaw cooperationLaw : FactStatus) :=
  permitInvestment.model.expected.permissionFor .established
    (fun id => if id == permitInvestment.foreignRelation || id == permitInvestment.investorPerson
      then .established else .negated)
    (fun act basis => if basis != permitInvestment.investmentLegalBasis then .negated
       else if act == permitInvestment.investment then investLaw else cooperationLaw)
    (fun act => if act == permitInvestment.investment || act == permitInvestment.cooperation
      then .established else .negated)
    (fun id => if id == permitInvestment.investmentLocation then location
      else if id == permitInvestment.domesticOrganization then .established else .negated)

#guard investmentAndCooperation .negated .established .established ==
  [(.permission, permitInvestment.investment, .negated),
   (.permission, permitInvestment.cooperation, .established)]
#guard investmentAndCooperation .established .undetermined .established ==
  [(.permission, permitInvestment.investment, .undetermined),
   (.permission, permitInvestment.cooperation, .established)]
#guard investmentAndCooperation .established .established .undetermined ==
  [(.permission, permitInvestment.investment, .established),
   (.permission, permitInvestment.cooperation, .undetermined)]

private def protectionOfOrganization (loc organization : FactStatus) :=
  protectEntities.model.expected.protectionFor .established
    (fun id => if id == entitiesComply.domesticPresence then loc
      else if id == entitiesComply.otherForeignEconomicOrg then organization else .negated)
    (fun key target => if key != protectEntities.lawfulness then .negated
      else if target == protectEntities.lawfulRight then .established else .undetermined)

#guard protectionOfOrganization .negated .established ==
  [(.right, protectEntities.lawfulRight, .negated), (.right, protectEntities.lawfulInterest, .negated)]
#guard protectionOfOrganization .established .established ==
  [(.right, protectEntities.lawfulRight, .established), (.right, protectEntities.lawfulInterest, .undetermined)]
#guard protectionOfOrganization .established .negated ==
  [(.right, protectEntities.lawfulRight, .negated), (.right, protectEntities.lawfulInterest, .negated)]

#guard permitInvestment.termEntries.any (fun e =>
  e.declaresTerm && e.spelling == "经济合作" && e.source.provision.edition == "1982-12-04")

#guard [entitiesComply.foreignEnterprise, entitiesComply.otherForeignEconomicOrg,
  entitiesComply.jointVenture].all fun category =>
  entitiesComply.model.expected.complianceDuty .established
    (fun id => if id == entitiesComply.domesticPresence || id == category then .established else .negated)
  == some (.duty, .established)
#guard entitiesComply.model.expected.complianceDuty .established
    (fun id => if id == entitiesComply.domesticPresence || id == permitInvestment.investorPerson
      then .established else .negated)
  == some (.duty, .negated)

private def atText (tree : Tree) (path : List Nat) :=
  (tree.atPath? path).map (String.join ∘ Tree.tokens)

#guard (sentences.filter (·.legacyDeclarationKey == `permitInvestment)).all fun row =>
  row.sharedAdjunctAttachments.map (fun edge =>
    (atText row.tree edge.source, atText row.tree edge.target, edge.distribution)) ==
  [(some "依照中华人民共和国法律的规定", some "在中国投资", .distributive),
   (some "依照中华人民共和国法律的规定",
    some "同中国的企业或者其他经济组织进行各种形式的经济合作", .distributive)]

#guard (sentences.filter (·.legacyDeclarationKey == `entitiesComply)).all fun row =>
  row.tree.subtrees.any (fun node => node.children.map (String.join ∘ Tree.tokens) ==
    ["在中国境内的", "外国企业和其他外国经济组织以及中外合资经营的企业"])

private def scopedPermission (partnerLawfulness : FactStatus) :=
  permitInvestment.permissionOn .established
    (fun key => if key == permitInvestment.foreignRelation || key == permitInvestment.investorPerson
      then .established else .negated)
    (fun act issuer statute basis =>
      if issuer == permitInvestment.lawIssuer && statute == permitInvestment.statute &&
        basis == permitInvestment.investmentLegalBasis then
        if act == permitInvestment.investment then .established else partnerLawfulness
      else .negated)
    (fun _ => .established)
    (fun _ => .negated)
    (fun country key aspect =>
      if country == permitInvestment.partnerCountry && key == permitInvestment.domesticOrganization &&
        [permitInvestment.cooperationForm, permitInvestment.domesticEconomicDomain].contains aspect
      then .established else .negated)

#guard scopedPermission .established ==
  [(.permission, permitInvestment.investment, .negated), (.permission, permitInvestment.cooperation, .established)]
#guard scopedPermission .undetermined ==
  [(.permission, permitInvestment.investment, .negated), (.permission, permitInvestment.cooperation, .undetermined)]

private def jointHolder : ObjectId := ⟨"facts.joint-holder"⟩
private def foreignPerson : ObjectId := ⟨"facts.foreign-person"⟩
private def located (id : ObjectId) (whereId : OrgId) (kind : ObjectId) :=
  if id == jointHolder && whereId == entitiesComply.territory && kind == entitiesComply.domesticPresence
  then FactStatus.established else .negated
private def jointClassification (operation : FactStatus) (id kind facet : ObjectId) : FactStatus :=
  if id != jointHolder || kind != entitiesComply.jointVenture then .negated
  else if facet == entitiesComply.counterpartCountries || facet == entitiesComply.jointCapital then .established
  else if facet == entitiesComply.jointOperation then operation else .negated

#guard entitiesComply.complianceOn .established jointHolder located (jointClassification .established)
  (fun _ _ _ _ => .undetermined) == (.duty, .established, .undetermined)
#guard entitiesComply.complianceOn .established jointHolder located (jointClassification .undetermined)
  (fun _ _ _ _ => .established) == (.duty, .undetermined, .undetermined)
#guard protectEntities.protectionOn .established jointHolder located (jointClassification .established)
  (fun id target condition country statute =>
    if id == jointHolder && target == protectEntities.lawfulRight && country == protectEntities.protectingState &&
      condition == protectEntities.lawfulness && statute == protectEntities.statute then .established else .undetermined)
  == [(.right, protectEntities.lawfulRight, .established), (.right, protectEntities.lawfulInterest, .undetermined)]
#guard (protectEntities.protectionOn .established foreignPerson located (jointClassification .established)
  (fun _ _ _ _ _ => .established)).all (·.2.2 == .negated)
