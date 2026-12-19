import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«009-NaturalResources»
import CnLaw.Generated.Constitution.RetainedParagraphs

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.NaturalResources

private def rows := article9.reviewProjection.sentences
#guard rows.length == 18
#guard (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard (rows.filter (·.source.provision.paragraph == "1")).length == 6
#guard (rows.filter (·.source.provision.paragraph == "2")).length == 12

private def ownership := resourceOwnership.model.expected.ownership
#guard ownership (.established, .established, .established) == (.negated, .established)
#guard ownership (.established, .established, .negated) == (.established, .negated)
#guard ownership (.established, .established, .undetermined) == (.undetermined, .undetermined)
#guard ownership (.established, .negated, .undetermined) == (.established, .negated)
#guard ownership (.negated, .established, .established) == (.negated, .negated)

private def reasonableUse := protectResources.model.expected.reasonableUse
private def preserve := protectResources.model.expected.preserve
#guard reasonableUse.effect == .duty
#guard reasonableUse.activeStatus (.established, .undetermined) == .undetermined
#guard preserve.effect == .duty
#guard preserve.activeStatus (.established, .established, .negated, .established) == .established
#guard preserve.activeStatus (.established, .negated, .established, .established) == .established
#guard preserve.activeStatus (.established, .negated, .established, .negated) == .negated

private def rule := prohibitEncroachment.model.expected.rule
#guard rule.effect == .prohibition
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .established)
  == .established
#guard rule.activeStatus (.established, .negated, .established, .negated, .established, .established)
  == .established
#guard rule.activeStatus (.undetermined, .established, .negated, .established, .negated, .established)
  == .undetermined
#guard rule.activeStatus (.established, .established, .negated, .negated, .negated, .established)
  == .negated

#guard protectResources.model.expected.resources == resourceOwnership.model.expected.resources
#guard prohibitEncroachment.model.expected.resources == resourceOwnership.model.expected.resources

#guard [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018].all
  (fun edition => (editionFamily.reference? edition).any fun ref =>
    [1, 2].all fun p =>
      let selected := rows.filter (fun row =>
        row.source.provision.edition == ref.key && row.source.provision.paragraph == toString p)
      (sourceAt? ref 9 p).any fun source =>
        !selected.isEmpty && String.join (selected.map (·.source.quotation)) == source.quotation)
#guard resourceOwnership.defaultOwner.subject == resourceOwnership.state
#guard resourceOwnership.defaultOwner.property ==
  CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.ownershipByAll
#guard (resourceOwnership.termEntries.filter (·.declaresTerm)).any (·.spelling == "自然资源")

#guard [resourceOwnership.forest, resourceOwnership.mountain, resourceOwnership.grassland,
  resourceOwnership.wasteland, resourceOwnership.tidalFlat].all fun kind =>
    resourceOwnership.ownershipFor
      (fun key => if key == resourceOwnership.resources || key == kind then .established else .negated)
      (fun key => if key == resourceOwnership.collectiveOwnerMode then .established else .undetermined)
      == (.negated, .established)
#guard [resourceOwnership.mineralDeposit, resourceOwnership.waters].all fun kind =>
    resourceOwnership.ownershipFor
      (fun key => if key == resourceOwnership.resources || key == kind then .established else .negated)
      (fun _ => .established) == (.established, .negated)
#guard resourceOwnership.ownershipFor
  (fun key => if key == resourceOwnership.resources || key == resourceOwnership.forest
    then .established else .negated)
  (fun _ => .undetermined) == (.undetermined, .undetermined)
#guard resourceOwnership.ownershipFor
  (fun key => if key == resourceOwnership.resources then .established else .negated)
  (fun _ => .negated) == (.established, .negated)

#guard protectResources.reasonableUseFor .established (fun key =>
  if key == resourceOwnership.resources then .established else .undetermined) == .established
#guard [protectResources.animal, protectResources.plant].all (fun kind =>
  protectResources.preserveFor .established
    (fun key => if key == kind then .established else .negated)
    (fun key => if key == protectResources.precious then .established else .undetermined)
    == .established)
#guard protectResources.preserveFor .established
  (fun key => if key == protectResources.plant then .established else .negated)
  (fun _ => .undetermined) == .undetermined
#guard protectResources.preserveFor .established
  (fun _ => .negated) (fun _ => .established) == .negated

#guard [prohibitEncroachment.organization, prohibitEncroachment.person].all fun actor =>
  [prohibitEncroachment.encroach, prohibitEncroachment.damage].all fun mode =>
    prohibitEncroachment.prohibitionFor .established
      (fun key => if key == actor then .established else .negated)
      (fun key => if key == resourceOwnership.resources then .established else .undetermined)
      (fun act target =>
        if act == mode && target == resourceOwnership.resources then .established else .negated)
      == .established
#guard prohibitEncroachment.prohibitionFor .established
  (fun key => if key == prohibitEncroachment.person then .established else .negated)
  (fun _ => .undetermined) (fun _ _ => .established) == .undetermined
#guard prohibitEncroachment.prohibitionFor .established (fun _ => .negated)
  (fun _ => .established) (fun _ _ => .established) == .negated

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  let spell := fun node => String.join ((PhraseStructure.Tree.terminals node).map (·.2))
  row.tree.subtrees.any (fun node => spell node == whole &&
    parts.all (fun part => node.children.any (fun child => spell child == part)))
#guard (rows.filter (·.source.provision.paragraph == "1")).all fun row =>
  childrenHave row "由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂"
    ["由法律规定属于集体所有的", "森林和山岭、草原、荒地、滩涂"]
#guard (rows.filter (·.source.quotation.startsWith "国家保障")).all fun row =>
  childrenHave row "珍贵的动物和植物" ["珍贵的", "动物和植物"]
#guard (rows.filter (·.source.quotation.startsWith "禁止")).all fun row =>
  childrenHave row "用任何手段侵占或者破坏自然资源" ["用任何手段", "侵占或者破坏", "自然资源"]

private def forestEvidence (key : CnLaw.Objects.ObjectId) :=
  if key == resourceOwnership.resources || key == resourceOwnership.forest
  then FactStatus.established else .negated

#guard resourceOwnership.ownershipForLegalBasis forestEvidence
  (fun _ _ => .undetermined) (fun _ => .established) == (.undetermined, .undetermined)
#guard resourceOwnership.ownershipForLegalBasis forestEvidence
  (fun law relation =>
    if law == resourceOwnership.collectiveLaw && relation == resourceOwnership.collectivePrescription
    then .established else .negated)
  (fun key => if key == resourceOwnership.collectiveOwnerMode then .established else .negated) ==
  (.negated, .established)

#guard protectResources.protectedResourceCharacter.property ==
  resourceOwnership.resourceCharacter.property
#guard prohibitEncroachment.prohibitedResourceCharacter.property ==
  resourceOwnership.resourceCharacter.property
#guard protectResources.reasonableUseTarget.subject == resourceOwnership.resources
#guard prohibitEncroachment.prohibitedMeans.property ==
  [prohibitEncroachment.encroach, prohibitEncroachment.damage]

-- 法定依据和集体所有证据不得相互替代。
#guard resourceOwnership.ownershipForLegalBasis forestEvidence
  (fun _ relation =>
    if relation == resourceOwnership.defaultRelation then .established else .negated)
  (fun _ => .established) == (.established, .negated)
#guard resourceOwnership.ownershipForLegalBasis forestEvidence
  (fun _ _ => .established) (fun _ => .undetermined) == (.undetermined, .undetermined)

#guard prohibitEncroachment.prohibitedMeans.subject == prohibitEncroachment.meansScope
#guard ([(prohibitEncroachment.encroach, prohibitEncroachment.damage),
          (prohibitEncroachment.damage, prohibitEncroachment.encroach)].all fun (active, other) =>
  prohibitEncroachment.prohibitionFor .established
    (fun key => if key == prohibitEncroachment.organization then .established else .negated)
    (fun key => if key == prohibitEncroachment.resources then .established else .negated)
    (fun act place =>
      if place == prohibitEncroachment.resources && act == active then .established
      else if act == other then .negated else .undetermined) == .established)

#guard resourceOwnership.defaultOwnershipExplanation.subject ==
  (resourceOwnership.state, resourceOwnership.stateOwnerMode)
#guard resourceOwnership.defaultOwnershipExplanation.property == resourceOwnership.ownershipByAll
#guard resourceOwnership.defaultOwnershipCharacter.subject == resourceOwnership.state
#guard resourceOwnership.defaultOwnershipCharacter.property.2.1 == resourceOwnership.stateOwnerMode
#guard resourceOwnership.defaultOwnershipCharacter.property.2.2.2 == resourceOwnership.ownershipByAll
