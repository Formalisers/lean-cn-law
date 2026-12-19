import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Syntax.SharedAdjunct

open CnLaw CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CollectiveEconomy
open CnLaw.Generated.Constitution.RetainedParagraphs

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def rows := article8.reviewProjection.sentences
private def textOfRight := boundedRuralRights.model.reading.source.quotation
private def paragraphOne (edition : String) := rows.filter fun row =>
  row.source.provision.edition == edition && row.source.provision.paragraph == "1"

#guard rows.length == 27
#guard editions.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    [1, 2, 3].all fun p =>
      let selected := rows.filter fun row => row.source.provision.edition == ref.key &&
        row.source.provision.paragraph == toString p
      (sourceAt? ref 8 p).any fun s =>
        !selected.isEmpty && String.join (selected.map (·.source.quotation)) == s.quotation

#guard ((paragraphOne "1993-03-29")[1]?).any fun row =>
  row.source.quotation == textOfRight && row.legacyDeclarationKey == `boundedRuralRights
#guard ((paragraphOne "1999-03-15")[2]?).any fun row =>
  row.source.quotation == textOfRight && row.legacyDeclarationKey == `boundedRuralRights
#guard ((paragraphOne "1999-03-15")[1]?).any fun row =>
  row.source.quotation != textOfRight && row.legacyDeclarationKey == `ruralCooperatives
#guard ((paragraphOne "1993-03-29")[1]?).map (·.key) !=
  ((paragraphOne "1999-03-15")[2]?).map (·.key)
#guard (fullStopSentenceAt? ⟨"cn_01_001", "1999-03-15"⟩ 8 1 1).any
  (·.quotation != textOfRight)
#guard (uniqueSentenceSource? ⟨"cn_01_001", "1999-03-15"⟩ 8 textOfRight).any
  (·.provision.paragraph == "1")

private def rightsRows := rows.filter (·.source.quotation == textOfRight)
#guard rightsRows.length == 6
#guard rightsRows.all fun row =>
  let edges := row.sharedAdjunctAttachments
  edges.length == 2 && (edges.map (·.target)).eraseDups.length == 2 &&
  edges.all (·.distribution == .distributive)

private def rule := boundedRuralRights.model.expected.rule
#guard rule.activeStatus (.established, .established, .negated, .established) == .negated
#guard rule.activeStatus (.established, .undetermined, .established, .established) == .undetermined
#guard match rule.conclusion (.established, .established, .established, .established) with
  | .ok .right => true
  | _ => false

#guard (ruralCooperatives.modelAt .enacted1982).any (fun m => m.expected.1.length == 2)
#guard (ruralCooperatives.modelAt .amended1993).any (fun m => m.expected.1.length == 1)
#guard (ruralCooperatives.modelAt .amended1999).any (fun m => m.expected.1.isEmpty)
#guard (ruralCooperatives.modelAt .enacted1982).any fun m =>
  let (_, _, _, _, _, scope) := m.expected
  scope.isNone
#guard [Edition.amended1993, .amended1999, .amended2004, .amended2018].all fun edition =>
  (ruralCooperatives.modelAt edition).any fun m =>
    let (_, _, _, _, _, scope) := m.expected
    scope == some ruralCooperatives.ruralContext
#guard ((paragraphOne "1993-03-29")[0]?).any fun row =>
  row.tree.subtrees.any fun node =>
    node.children.map (fun child => String.join ((PhraseStructure.Tree.terminals child).map (·.2))) ==
      ["农村中的", "家庭联产承包为主的责任制和", "生产、供销、信用、消费等各种形式的合作经济"]
#guard (ruralCooperatives.termOccurrencesAt .amended1993).any (fun e =>
  e.declaresTerm && e.spelling == "家庭联产承包为主的责任制")
#guard !(ruralCooperatives.termOccurrencesAt .amended2018).any (fun e =>
  e.declaresTerm && e.spelling == "家庭联产承包为主的责任制")


#guard ruralOperatingSystem.operatingSystem.participants true == .inl ruralOperatingSystem.actor
#guard ruralOperatingSystem.operatingSystem.participants false == .inr ruralOperatingSystem.system
#guard ruralOperatingSystem.operatingSystem.property ==
  (ruralOperatingSystem.implement,
    (ruralOperatingSystem.householdOperation, ruralOperatingSystem.basis), ruralOperatingSystem.integration)
#guard boundedRuralRights.participatingOrganization == ruralOperatingSystem.actor
#guard (boundedRuralRights.termEntries.filter (·.declaresTerm)).any (fun e =>
  e.spelling == "农村集体经济组织" && e.source.provision.edition == "1982-12-04")

#guard [(boundedRuralRights.operate, boundedRuralRights.land),
        (boundedRuralRights.operate, boundedRuralRights.hill),
        (boundedRuralRights.operate, boundedRuralRights.sideline),
        (boundedRuralRights.raise, boundedRuralRights.livestock)].all fun (action, target) =>
  boundedRuralRights.rightFor .established
    (fun holder relation organization =>
      if (holder, relation, organization) ==
          (boundedRuralRights.holder, boundedRuralRights.participates, boundedRuralRights.participatingOrganization)
      then .established else .undetermined)
    (fun scope a t =>
      if scope == boundedRuralRights.statutoryScope && a == action && t == target
      then .established else .undetermined)
    action target == .established
#guard boundedRuralRights.rightFor .established (fun _ _ _ => .established) (fun _ _ _ => .established)
  boundedRuralRights.raise boundedRuralRights.land == .negated
#guard boundedRuralRights.rightFor .established (fun _ _ _ => .established) (fun _ _ _ => .undetermined)
  boundedRuralRights.operate boundedRuralRights.land == .undetermined
#guard boundedRuralRights.rightFor .established (fun _ _ _ => .established) (fun _ _ _ => .undetermined)
  boundedRuralRights.raise boundedRuralRights.livestock == .undetermined
#guard boundedRuralRights.rightFor .established (fun _ _ _ => .undetermined) (fun _ _ _ => .established)
  boundedRuralRights.raise boundedRuralRights.livestock == .undetermined

#guard editions.all fun e =>
  (ruralCooperatives.modelAt e).any (fun m =>
    let (_, _, _, category, openExamples, _) := m.expected
    category == CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.collectiveOwnership &&
    openExamples)
#guard (urbanCooperatives.ownershipFor false (fun key =>
  if key == urbanCooperatives.form then .established else .undetermined)) ==
    (.established, some urbanCooperatives.category)
#guard urbanCooperatives.ownershipFor true (fun _ => .undetermined) == (.undetermined, none)
#guard urbanCooperatives.ownershipFor false (fun _ => .negated) == (.negated, none)

#guard protectAndSupport.protectionFor .established
  (fun group => if group == protectAndSupport.organizations then .established else .undetermined)
  (fun scope goods =>
    if scope == protectAndSupport.lawful && goods == protectAndSupport.rights
    then .established else .undetermined) ==
    [(protectAndSupport.protect, protectAndSupport.rights, .established),
     (protectAndSupport.protect, protectAndSupport.interests, .undetermined)]
#guard protectAndSupport.developmentSupport.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
    [(Sum.inl protectAndSupport.state, Sum.inr protectAndSupport.development, protectAndSupport.encourage),
     (Sum.inl protectAndSupport.state, Sum.inr protectAndSupport.development, protectAndSupport.guide),
     (Sum.inl protectAndSupport.state, Sum.inr protectAndSupport.development, protectAndSupport.assist)]

#guard ruralOperatingSystem.organizationCharacter.subject == ruralOperatingSystem.actor
#guard ruralOperatingSystem.householdContractParts.subject == ruralOperatingSystem.householdOperation
#guard ruralOperatingSystem.operationTiers.subject == ruralOperatingSystem.system
#guard ruralOperatingSystem.operationTiers.property.2.1 == 2
#guard ruralOperatingSystem.operationTiers.property.2.2 ==
  [ruralOperatingSystem.unifiedOperation, ruralOperatingSystem.separateOperation]
#guard ruralOperatingSystem.unifiedOperation != ruralOperatingSystem.separateOperation

#guard boundedRuralRights.participantOrganizationCharacter.property ==
  ruralOperatingSystem.organizationCharacter.property
#guard boundedRuralRights.scopeBasis.subject == boundedRuralRights.statutoryScope
#guard boundedRuralRights.sidelineCharacter.subject == boundedRuralRights.sideline
#guard boundedRuralRights.rightForScopeSource .established (fun _ _ _ => .established)
  (fun _ _ => .undetermined) (fun _ _ _ => .established)
  boundedRuralRights.operate boundedRuralRights.sideline == .undetermined
#guard boundedRuralRights.rightForScopeSource .established (fun _ _ _ => .established)
  (fun statute provision =>
    if statute == boundedRuralRights.scopeLaw && provision == boundedRuralRights.scopePrescription
    then .established else .negated)
  (fun _ _ _ => .established) boundedRuralRights.raise boundedRuralRights.livestock == .established

private def ruralHistoricalSlots (edition : Edition) (isCommune isLinkedContract : Bool) : Bool :=
  ((ruralCooperatives.retainedSyntax edition).join).any fun tree =>
    ((ruralCooperatives.communeScopeAtNode tree).join.isSome == isCommune) &&
    ((ruralCooperatives.outputLinkAtNode tree).join.isSome == isLinkedContract) &&
    ((ruralCooperatives.historicContractingAtNode tree).join.isSome == isLinkedContract) &&
    ((ruralCooperatives.priorityAtNode tree).join.isSome == isLinkedContract) &&
    ((ruralCooperatives.waysAtNode tree).join == some ruralCooperatives.ways)

#guard ruralHistoricalSlots .enacted1982 true false
#guard ruralHistoricalSlots .amended1988 true false
#guard ruralHistoricalSlots .amended1993 false true
#guard [Edition.amended1999, .amended2004, .amended2018].all fun e =>
  ruralHistoricalSlots e false false

#guard urbanCooperatives.classifiedFormCharacter.subject == urbanCooperatives.form
#guard urbanCooperatives.classifiedOwnershipCharacter.subject == urbanCooperatives.category
#guard urbanCooperatives.ownershipForIndustryScope false (fun _ => .established)
  (fun _ _ => .established) == (.established, some urbanCooperatives.category)
#guard urbanCooperatives.ownershipForIndustryScope false (fun _ => .established)
  (fun aspect _ => if aspect == urbanCooperatives.urbanCooperation then .undetermined else .established) ==
  (.undetermined, none)
#guard protectAndSupport.protectedOrganizationCharacter.subject == protectAndSupport.organizations
#guard protectAndSupport.developmentCharacter.subject == protectAndSupport.development
#guard protectAndSupport.developmentCharacter.property.1 ==
  protectAndSupport.protectedOrganizationCharacter.property.2.1

private def limitedActions :=
  [(boundedRuralRights.operate, boundedRuralRights.land),
   (boundedRuralRights.operate, boundedRuralRights.hill),
   (boundedRuralRights.operate, boundedRuralRights.sideline),
   (boundedRuralRights.raise, boundedRuralRights.livestock)]
private def onlyScopeFor (record request : CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId)
    (lawStatus scopeStatus : Organization.FactStatus) :=
  boundedRuralRights.rightForScopeSource .established (fun _ _ _ => .established)
    (fun law prescription =>
      if (law, prescription) == boundedRuralRights.scopeBasis.property then lawStatus else .negated)
    (fun scope act target =>
      if scope == boundedRuralRights.scopeBasis.subject && (act, target) == record then scopeStatus
      else .undetermined)
    request.1 request.2
#guard limitedActions.all (fun activity =>
  onlyScopeFor activity activity .established .established == .established &&
  onlyScopeFor activity activity .undetermined .established == .undetermined &&
  onlyScopeFor activity activity .established .negated == .negated)
#guard limitedActions.all (fun fact => limitedActions.all (fun requested =>
  fact == requested || onlyScopeFor fact requested .established .established == .undetermined))
