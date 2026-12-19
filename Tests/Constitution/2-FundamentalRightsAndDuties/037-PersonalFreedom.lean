import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

open CnLaw CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.PersonalFreedom
open CnLaw.Semantics.OrganizationAuthority

private def sentences := article37.reviewProjection.sentences

private def editions :=
  ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14", "2018-03-11"]

private def firstQuotation := "中华人民共和国公民的人身自由不受侵犯。"
private def secondQuotation :=
  "任何公民，非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行，不受逮捕。"
private def thirdQuotation :=
  "禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由，禁止非法搜查公民的身体。"

#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups == editions
#guard editions.all fun edition =>
  (sentences.filter (·.source.provision.edition == edition)).map
      (fun row => (row.source.provision.paragraph, row.source.quotation)) ==
    [("1", firstQuotation), ("2", secondQuotation), ("3", thirdQuotation)]
#guard sentences.all fun row =>
  String.join row.tree.tokens == row.source.quotation

private def spanText (row : SentenceProjection) (bounds : Nat × Nat) : String :=
  ((row.source.quotation.drop bounds.1).take (bounds.2 - bounds.1)).toString

private def hasSpan (row : SentenceProjection) (text : String) : Bool :=
  row.tree.constituentSpans.any fun part => spanText row part.span == text

private def siblings (row : SentenceProjection) (a b : String) : Bool :=
  (row.tree.constituentSpans.filter (fun part => spanText row part.span == a)).any fun left =>
    left.parent.isSome &&
      (row.tree.constituentSpans.filter (fun part => spanText row part.span == b)).any fun right =>
        left.parent == right.parent

private def firstRows := sentences.filter (·.source.quotation == firstQuotation)

-- 「中华人民共和国公民的人身自由」是主语；「不受侵犯」是谓语。
#guard firstRows.all fun row =>
  hasSpan row "中华人民共和国公民" &&
  hasSpan row "人身自由" &&
  siblings row "中华人民共和国公民的" "人身自由" &&
  siblings row "中华人民共和国公民的人身自由" "不受侵犯" &&
  siblings row "人身" "自由"

private def secondRows := sentences.filter (·.source.quotation == secondQuotation)

-- 三条授权路径是人民检察院批准、人民检察院决定、人民法院决定；
-- 公安机关执行与授权路径同在「非经」条件层；「不受逮捕」是主句。
#guard secondRows.all fun row =>
  hasSpan row "人民检察院批准或者决定" &&
  hasSpan row "人民法院决定" &&
  hasSpan row "非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行" &&
  hasSpan row "并由公安机关执行" &&
  siblings row "人民检察院批准或者决定" "人民法院决定" &&
  siblings row "非经" "人民检察院批准或者决定或者人民法院决定" &&
  siblings row "人民检察院批准或者决定或者人民法院决定" "并由公安机关执行" &&
  siblings row "任何公民"
    "非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行，不受逮捕" &&
  siblings row "批准" "决定"

-- This clause has one checked tree retained unchanged in all six editions.
#guard arrestProtection.syntax.subtrees.any fun part =>
  match part.value.cat.link with
  | some (.conditional, some 0, some 2) =>
    part.children.map (fun child => String.join ((ClauseTree.components child).map (·.text))) ==
      ["非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行", "，", "不受逮捕"]
  | _ => false

-- 第三款两个禁止分句并列；第一分句内部「非法拘禁」与「以其他方法非法剥夺或者限制」
-- 并列；「剥夺」与「限制」并列；「其他方法」的窄域读法作为句法候选保留。
private def thirdRows := sentences.filter (·.source.quotation == thirdQuotation)

#guard thirdRows.all fun row =>
  hasSpan row "禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由" &&
  hasSpan row "禁止非法搜查公民的身体" &&
  siblings row "禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由"
    "禁止非法搜查公民的身体" &&
  siblings row "非法拘禁" "以其他方法非法剥夺或者限制公民的人身自由" &&
  siblings row "剥夺" "限制" &&
  row.tree.subtrees.any fun part =>
    part.value.cat.review.any fun review =>
      review.scope.any fun entry => entry.1 == "句法候选（非默认）"

private def firstSentence := personalFreedomInviolable.model.expected
#guard firstSentence.personalFreedom ==
  (⟨"cn.constitution.art37.personalFreedom"⟩ : CnLaw.Objects.ObjectId)
#guard firstSentence.entitlement.effect ==
  (.right, firstSentence.personalFreedom)
#guard firstSentence.entitlement.activeStatus (.established, .established) == .established
#guard firstSentence.entitlement.activeStatus (.established, .negated) == .negated
#guard firstSentence.entitlement.activeStatus (.negated, .established) == .negated
#guard firstSentence.entitlement.activeStatus (.established, .undetermined) == .undetermined

private def secondSentence := arrestProtection.model.expected
#guard secondSentence.quantified == .universal
#guard secondSentence.procuratorateOrganization == peopleProcuratorateType
#guard secondSentence.courtOrganization == peopleCourtType
#guard secondSentence.publicSecurityOrganization == publicSecurityType
#guard secondSentence.procuratorateApproval ==
  (⟨"cn.constitution.art37.procuratorateApproval"⟩ : CnLaw.Objects.ObjectId)
#guard secondSentence.procuratorateDecision ==
  (⟨"cn.constitution.art37.procuratorateDecision"⟩ : CnLaw.Objects.ObjectId)
#guard secondSentence.courtDecision ==
  (⟨"cn.constitution.art37.courtDecision"⟩ : CnLaw.Objects.ObjectId)
#guard secondSentence.publicSecurityExecution ==
  (⟨"cn.constitution.art37.publicSecurityExecution"⟩ : CnLaw.Objects.ObjectId)
#guard secondSentence.arrest ==
  (⟨"cn.constitution.art37.arrest"⟩ : CnLaw.Objects.ObjectId)
#guard arrestProtection.authorizationRoutes ==
  [secondSentence.procuratorateApproval, secondSentence.procuratorateDecision,
    secondSentence.courtDecision]
#guard arrestRuleFromTree.toOption.any (fun rule => rule.effect == (.prohibition, secondSentence.arrest))

-- Each occurrence must resolve the Article 33 definition, not the spelling.
#guard firstSentence.citizenForFreedom.effect == .definition
#guard secondSentence.citizenForArrest.activeStatus
  (.established, .established, .undetermined) == .undetermined
#guard secondSentence.citizenForArrest.activeStatus
  (.established, .established, .established) == .established
#guard prohibitDetentionAndSearch.model.expected.citizenForDeprivation.effect == .definition
#guard prohibitDetentionAndSearch.model.expected.citizenForSearch.effect == .definition

private def arrestRule := arrestRuleFromTree.toOption.map (·.activeStatus)
#guard arrestRule.any fun active => active
  (.established, .established, .established, .negated, .negated, .negated, .negated)
  == .established
#guard arrestRule.any fun active => active
  (.established, .established, .established, .established, .negated, .negated, .established)
  == .negated
#guard arrestRule.any fun active => active
  (.established, .established, .established, .negated, .established, .negated, .established)
  == .negated
#guard arrestRule.any fun active => active
  (.established, .established, .established, .negated, .negated, .established, .established)
  == .negated
#guard arrestRule.any fun active => active
  (.established, .established, .established, .negated, .negated, .negated, .undetermined)
  == .established
#guard arrestRule.any fun active => active
  (.established, .established, .established, .established, .negated, .negated, .negated)
  == .established
#guard arrestRule.any fun active => active
  (.established, .established, .established, .established, .negated, .negated, .undetermined)
  == .undetermined
#guard arrestRule.any fun active => active
  (.established, .negated, .established, .negated, .negated, .negated, .negated)
  == .negated
#guard arrestRule.any fun active => active
  (.established, .established, .undetermined, .negated, .negated, .negated, .negated)
  == .undetermined
#guard arrestRule.any fun active => active
  (.negated, .established, .established, .negated, .negated, .negated, .negated)
  == .negated

-- The old explicit equation is an independent oracle only in the test.
-- Compare all 81 procedural assignments, including contradictory and absent evidence.
private def statuses : List FactStatus := [.established, .negated, .undetermined]
#guard arrestRule.any fun active =>
  statuses.all fun a => statuses.all fun b => statuses.all fun c => statuses.all fun execution =>
    active (.established, .established, .established, a, b, c, execution) ==
      ((a.or (b.or c)).and execution).not

-- Remove the condition marker from the realized tree but keep every original word.
private def removeConditionGrouping (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding)
    (target : ConditionGrouping) : ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  tree.fold fun label changed =>
    let update := fun cat : ClauseCategory CnLaw.LegalModel.ReviewTypeBinding =>
      { cat with note := cat.note.map fun note =>
        if note.conditionGrouping == some target then { note with conditionGrouping := none }
        else note }
    match label with
    | .terminal cat word => RoseTree.node (.terminal (update cat) word) changed
    | .phrase cat kind => RoseTree.node (.phrase (update cat) kind) changed
    | .trace name cat => RoseTree.node (.trace name (update cat)) changed
    | .bind name cat => RoseTree.node (.bind name (update cat)) changed

private def probeFact (key : Lean.Name) : Option (Unit → FactStatus) :=
  if [`procuratorateApproval, `procuratorateDecision, `courtDecision,
      `publicSecurityExecution].contains key then some (fun _ => .established) else none

private def missingArrestGrouping := removeConditionGrouping arrestProtection.syntax .unlessAll
#guard (missingArrestGrouping.components.map (·.text)) == (arrestProtection.syntax.components.map (·.text))
#guard match missingArrestGrouping.compileCondition probeFact with
  | .error .ungroupedOperands => true
  | _ => false

private def thirdSentence := prohibitDetentionAndSearch.model.expected
#guard thirdSentence.personalFreedom == firstSentence.personalFreedom
#guard thirdSentence.detentionModality == .prohibition
#guard thirdSentence.searchModality == .prohibition
#guard thirdSentence.freedomDeprivationBan.effect ==
  (.prohibition, thirdSentence.personalFreedom)
#guard thirdSentence.bodySearchBan.effect ==
  (.prohibition, thirdSentence.body)

private def freedomBan := thirdSentence.freedomDeprivationBan
#guard freedomBan.activeStatus
  (.established, .established, .established, .established, .negated, .negated, .negated, .negated)
  == .established
#guard freedomBan.activeStatus
  (.established, .established, .negated, .negated, .established, .established, .negated, .established)
  == .established
#guard freedomBan.activeStatus
  (.established, .established, .negated, .negated, .established, .negated, .established, .established)
  == .established
#guard freedomBan.activeStatus
  (.established, .established, .negated, .negated, .negated, .negated, .negated, .negated)
  == .negated
#guard freedomBan.activeStatus
  (.established, .established, .negated, .negated, .established, .undetermined, .negated, .established)
  == .undetermined
#guard freedomBan.activeStatus
  (.established, .negated, .established, .established, .negated, .negated, .negated, .negated)
  == .established
#guard freedomBan.activeStatus
  (.established, .undetermined, .established, .established, .negated, .negated, .negated, .negated)
  == .established
#guard freedomBan.activeStatus
  (.established, .negated, .negated, .negated, .established, .established, .negated, .established)
  == .negated
#guard freedomBan.activeStatus
  (.established, .undetermined, .negated, .negated, .established, .negated, .established, .established)
  == .undetermined
#guard freedomBan.activeStatus
  (.negated, .established, .established, .established, .negated, .negated, .negated, .negated)
  == .negated

private def searchBan := thirdSentence.bodySearchBan
#guard searchBan.activeStatus (.established, .established, .established, .established)
  == .established
#guard searchBan.activeStatus (.established, .established, .established, .negated)
  == .negated
#guard searchBan.activeStatus (.established, .established, .undetermined, .established)
  == .undetermined
#guard searchBan.activeStatus (.established, .negated, .established, .established)
  == .negated


-- Given the same facts, the materialized reading changes the result. A failed
-- choice cannot silently return the default rule.
#guard (freedomRuleForSyntax none).toOption.any fun rule =>
  rule.activeStatus
    (.established, .established, .negated, .negated, .negated, .negated, .established, .established) == .negated
#guard (freedomRuleForSyntax (some `onlyDeprivation)).toOption.any fun rule =>
  rule.activeStatus
    (.established, .established, .negated, .negated, .negated, .negated, .established, .established) == .established
#guard match freedomRuleForSyntax (some `absent) with
  | .error .unknownCandidate => true
  | _ => false

#guard sentences.all (fun row =>
  ((CnLaw.Semantics.Constitution.editionFamily.namedReferences.find?
      (·.reference.key == row.source.provision.edition)) >>= fun version =>
    CnLaw.Generated.Constitution.RetainedParagraphs.sourceAt? version.reference 37
      row.source.provision.paragraph.toNat!).any (·.quotation == row.source.quotation))

#guard personalFreedomInviolable.termEntries.any (fun row => row.declaresTerm && row.spelling == "人身自由")
#guard prohibitDetentionAndSearch.termEntries.any (fun row => !row.declaresTerm && row.spelling == "人身自由")
#guard arrestProtection.termEntries.any (fun row => !row.declaresTerm && row.spelling == "公民")

#guard (arrestStatusFromNationality .established .established .established .established
  .negated .negated .negated .negated).toOption == some .established
#guard (arrestStatusFromNationality .established .established .undetermined .established
  .negated .negated .negated .negated).toOption == some .undetermined
#guard (arrestStatusFromNationality .established .established .established .established
  .established .negated .negated .undetermined).toOption == some .undetermined

-- Sibling legal inputs do not substitute for unknown legality of a concrete act.
#guard (article37ConductStatusForEvidence .established .established
  (fun key => if key == thirdSentence.searchAction then .established
    else if key == prohibitDetentionAndSearch.unlawfulSearch then .undetermined
    else .negated)).toOption == some (.negated, .undetermined)
#guard (article37ConductStatusForEvidence .established .established
  (fun key => if key == thirdSentence.restrictionAction ||
    key == prohibitDetentionAndSearch.unlawfulOther then .established else .negated)).toOption ==
    some (.negated, .negated)
#guard (article37ConductStatusForEvidence .established .established
  (fun key => if key == thirdSentence.restrictionAction ||
    key == prohibitDetentionAndSearch.unlawfulOther then .established else .negated)
  (some `onlyDeprivation)).toOption == some (.established, .negated)

-- Each action must read its own identity and the correct legality evidence.
private def conductCases : List (CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId × Bool) :=
  [(thirdSentence.detentionAction, prohibitDetentionAndSearch.unlawfulDetention, false),
   (thirdSentence.deprivationAction, prohibitDetentionAndSearch.unlawfulOther, false),
   (thirdSentence.restrictionAction, prohibitDetentionAndSearch.unlawfulOther, false),
   (thirdSentence.searchAction, prohibitDetentionAndSearch.unlawfulSearch, true)]

private def conductStatuses : List FactStatus := [.established, .negated, .undetermined]
#guard (conductCases.map (·.1)).eraseDups.length == 4
#guard [prohibitDetentionAndSearch.unlawfulDetention, prohibitDetentionAndSearch.unlawfulOther,
    prohibitDetentionAndSearch.unlawfulSearch].eraseDups.length == 3
#guard conductCases.all (fun (action, legality, isSearch) =>
  conductStatuses.all (fun act =>
    conductStatuses.all (fun legal =>
      let status := act.and legal
      let result := if isSearch then (.negated, status) else (status, .negated)
      (article37ConductStatusForEvidence .established .established (fun key =>
        if key == action then act else if key == legality then legal
        else if key == prohibitDetentionAndSearch.otherMeans then .established
        else .negated)).toOption == some result)))

private def detentionVersusDeprivation (action : CnLaw.Objects.ObjectId) (method : FactStatus) :=
  (article37ConductStatusForEvidence .established .established (fun key =>
    if key == action || key == prohibitDetentionAndSearch.unlawfulDetention ||
      key == prohibitDetentionAndSearch.unlawfulOther then .established
    else if key == prohibitDetentionAndSearch.otherMeans then method
    else .negated)).toOption

#guard [.negated, .undetermined].all (fun method =>
  detentionVersusDeprivation thirdSentence.detentionAction method == some (.established, .negated) &&
  detentionVersusDeprivation thirdSentence.deprivationAction method == some (method, .negated))

#guard personalFreedomInviolable.protectedSphere.subject == personalFreedomInviolable.personalFreedom
#guard prohibitDetentionAndSearch.libertyScope.subject == personalFreedomInviolable.personalFreedom
#guard prohibitDetentionAndSearch.libertyScope.property == personalFreedomInviolable.personalSphere
