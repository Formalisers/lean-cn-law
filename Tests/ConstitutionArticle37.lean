import CnLaw.Semantics.Constitution.FundamentalRightsAndDuties.PersonalFreedom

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
  siblings row "中华人民共和国公民" "人身自由" &&
  siblings row "人身自由" "不受侵犯" &&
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
#guard secondSentence.arrestProhibition.effect ==
  (.prohibition, secondSentence.arrest)

private def arrestRule := secondSentence.arrestProhibition
#guard arrestRule.activeStatus
  (.established, .established, .established, .negated, .negated, .negated, .negated)
  == .established
#guard arrestRule.activeStatus
  (.established, .established, .established, .established, .negated, .negated, .established)
  == .negated
#guard arrestRule.activeStatus
  (.established, .established, .established, .negated, .established, .negated, .established)
  == .negated
#guard arrestRule.activeStatus
  (.established, .established, .established, .negated, .negated, .established, .established)
  == .negated
#guard arrestRule.activeStatus
  (.established, .established, .established, .negated, .negated, .negated, .undetermined)
  == .established
#guard arrestRule.activeStatus
  (.established, .established, .established, .established, .negated, .negated, .negated)
  == .established
#guard arrestRule.activeStatus
  (.established, .established, .established, .established, .negated, .negated, .undetermined)
  == .undetermined
#guard arrestRule.activeStatus
  (.established, .negated, .established, .negated, .negated, .negated, .negated)
  == .negated
#guard arrestRule.activeStatus
  (.established, .established, .undetermined, .negated, .negated, .negated, .negated)
  == .undetermined
#guard arrestRule.activeStatus
  (.negated, .established, .established, .negated, .negated, .negated, .negated)
  == .negated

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
