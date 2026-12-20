import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-
# 中华人民共和国民法典：遗失物招领公告与一年归国家期间衔接（第314—318条）

法源：中华人民共和国民法典（2020年5月28日通过，2021年1月1日起施行；全国骨架
law_id `cn_03_001`，`CnLawNational.S.CivilCommercial.S001`）。公开官方来源：国家法律法规数据库
https://flk.npc.gov.cn/ ，核对日期 2026-12-15；条文原文经北大法宝 MCP 于 2026-12-20 复核（现行有效）。

本模块依次核验：
- 第314条：拾得遗失物返还义务，以及及时通知权利人或送交公安等有关部门；
- 第315条：有关部门收到遗失物，知道权利人的及时通知领取；不知道的及时发布招领公告；
- 第316条：送交/领取前妥善保管义务，以及故意或重大过失致毁损灭失的民事责任；
- 第317条：领取时支付必要费用、悬赏承诺，以及拾得人侵占后的请求权丧失；
- 第318条：自发布招领公告之日起一年内无人认领的，遗失物归国家所有。

共用口径：事实用三值 `FactStatus` 表示。第318条“一年”期间依第201条（开始的当日不计入）、
第202条（到期月对应日为最后一日，无对应日的以月末日为最后一日）与第203条（最后一日为法定
休假日时顺延至休假日结束的次日）按真实公历计算：期间最后一日 = 公告日起算一年的对应日
（闰年 2 月 29 日等无对应月日的，取该月末日，即 `Ymd.addYearsClamped?`）；法定休假日顺延以
外部提供的 `DaySchedule` 核定，无记载日按 fail-closed 返回 `.undetermined`，绝不静默忽略。
公告未发布时不推定第318条归国家效果成立。

未建模边界：不判断“遗失物”“拾得”“侵占”的实体认定，不判断费用金额与悬赏有效性，
不处理漂流物/埋藏物/隐藏物参照（第319条）及其他动产归属规则。既有 `LostPropertyAcquisition`
模块继续保留其第311、312、317、318条模型，本模块不修改既有文件。
待法学复核：知道权利人但通知后不领取时，第315条未设公告义务、第318条一年期间缺少起算点的
衔接线索（a75d8abe7b76）。
-/
namespace CnLaw.Semantics.LostPropertyClaim
open CnLaw CnLaw.Organization
open CnLaw.TimePeriod (Ymd DaySchedule DayClass adjustForHoliday)

@[legal_source] def art314 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 314, "1"⟩
  quotation := "拾得遗失物，应当返还权利人。拾得人应当及时通知权利人领取，或者送交公安等有关部门。"

@[legal_source] def art315 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 315, "1"⟩
  quotation := "有关部门收到遗失物，知道权利人的，应当及时通知其领取；不知道的，应当及时发布招领公告。"

@[legal_source] def art316 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 316, "1"⟩
  quotation := "拾得人在遗失物送交有关部门前，有关部门在遗失物被领取前，应当妥善保管遗失物。因故意或者重大过失致使遗失物毁损、灭失的，应当承担民事责任。"

@[legal_source] def art317p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 317, "1"⟩
  quotation := "权利人领取遗失物时，应当向拾得人或者有关部门支付保管遗失物等支出的必要费用。"

@[legal_source] def art317p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 317, "2"⟩
  quotation := "权利人悬赏寻找遗失物的，领取遗失物时应当按照承诺履行义务。"

@[legal_source] def art317p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 317, "3"⟩
  quotation := "拾得人侵占遗失物的，无权请求保管遗失物等支出的费用，也无权请求权利人按照承诺履行义务。"

@[legal_source] def art318 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 318, "1"⟩
  quotation := "遗失物自发布招领公告之日起一年内无人认领的，归国家所有。"

@[legal_source] def art201p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 201, "1"⟩
  quotation := "按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。"

@[legal_source] def art202 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 202, "1"⟩
  quotation := "按照年、月计算期间的，到期月的对应日为期间的最后一日；没有对应日的，月末日为期间的最后一日。"

@[legal_source] def art203p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2021-01-01", 203, "1"⟩
  quotation := "期间的最后一日是法定休假日的，以法定休假日结束的次日为期间的最后一日。"

/-- 遗失物处理统一事实。日期以公历日序编号表示（`Ymd.ofDay?` 的 `YYYYMMDD` 键，由入参核定有效；
以 `toOrdinal` 精确比较先后，自然月、闰年与对应日由第201、202、203条公历口径处理）。
`deptNotifiedDay` 记录通知领取的日期，供类推起算候选使用；`queryDay` 为查询时点。
事实外部一致性由输入核定。 -/
@[legal_model] structure LostPropertyFacts where
  found : FactStatus
  returnedToOwner : FactStatus
  finderNotifiedOwner : FactStatus
  deliveredToDept : FactStatus
  receivedByDept : FactStatus
  deptKnowsOwner : FactStatus
  deptNotifiedOwner : FactStatus
  deptNotifiedDay : Option Nat
  ownerClaimedAfterNotice : FactStatus
  noticePublished : FactStatus
  noticeDay : Option Nat
  claimed : FactStatus
  claimDay : Option Nat
  queryDay : Nat
  custodyStage : FactStatus
  properlyKept : FactStatus
  intentOrGrossNegligence : FactStatus
  damagedOrLost : FactStatus
  ownerCollects : FactStatus
  rewardPromised : FactStatus
  finderEmbezzled : FactStatus

/-! ## 第314条：返还与通知/送交义务 -/

@[legal_model] structure Art314Outcome where
  returnDuty : FactStatus
  returnBreach : FactStatus
  noticeOrDeliveryDutyActive : FactStatus
  noticeOrDeliverySatisfied : FactStatus
  noticeOrDeliveryBreach : FactStatus

@[legal_model] def art314Duties (c : LostPropertyFacts) : Art314Outcome :=
  let alternative := FactStatus.or c.finderNotifiedOwner c.deliveredToDept
  let satisfied := FactStatus.and c.found alternative
  { returnDuty := c.found
    returnBreach := FactStatus.and c.found (FactStatus.not c.returnedToOwner)
    noticeOrDeliveryDutyActive := c.found
    noticeOrDeliverySatisfied := satisfied
    noticeOrDeliveryBreach := FactStatus.and c.found (FactStatus.not alternative) }

@[legal_model] def art314Binding : LegalModel (LostPropertyFacts → Art314Outcome) :=
  ⟨{ source := art314, methods := [.literal]
     conclusion := "拾得遗失物先负返还义务，并须在及时通知权利人与送交公安等有关部门之间择一履行。"
     scopeNote := "仅判断第314条义务与违反状态，不判断通知是否到达或部门是否实际接收。"
     externalFacts := ["是否拾得遗失物、是否已返还、是否及时通知或送交有关部门。"] },
   art314Duties⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art314_iff (c : LostPropertyFacts) :
    ((art314Duties c).returnDuty = .established ↔ c.found = .established) ∧
    ((art314Duties c).returnBreach = .established ↔
      c.found = .established ∧ c.returnedToOwner = .negated) := by
  cases hf : c.found <;> cases hr : c.returnedToOwner <;>
    simp [art314Duties, hf, hr, FactStatus.and, FactStatus.not]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art314_noticeOrDelivery_iff (c : LostPropertyFacts) :
    (art314Duties c).noticeOrDeliveryBreach = .established ↔
      c.found = .established ∧ c.finderNotifiedOwner = .negated ∧
        c.deliveredToDept = .negated := by
  cases hf : c.found <;> cases hn : c.finderNotifiedOwner <;>
    cases hd : c.deliveredToDept <;>
    simp [art314Duties, hf, hn, hd, FactStatus.and, FactStatus.or, FactStatus.not]

/-! ## 第315条：知道权利人通知领取，不知道发布招领公告 -/

@[legal_model] structure Art315Outcome where
  knownBranch : FactStatus
  unknownBranch : FactStatus
  notifyDuty : FactStatus
  announceDuty : FactStatus
  notifyBreach : FactStatus
  announceBreach : FactStatus

@[legal_model] def art315Duties (c : LostPropertyFacts) : Art315Outcome :=
  let knownBranch := FactStatus.and c.receivedByDept c.deptKnowsOwner
  let unknownBranch := FactStatus.and c.receivedByDept (FactStatus.not c.deptKnowsOwner)
  { knownBranch := knownBranch
    unknownBranch := unknownBranch
    notifyDuty := knownBranch
    announceDuty := unknownBranch
    notifyBreach := FactStatus.and knownBranch (FactStatus.not c.deptNotifiedOwner)
    announceBreach := FactStatus.and unknownBranch (FactStatus.not c.noticePublished) }

@[legal_model] def art315Binding : LegalModel (LostPropertyFacts → Art315Outcome) :=
  ⟨{ source := art315, methods := [.literal, .systematic]
     conclusion := "部门收到遗失物后以是否知道权利人为分支：知道则负及时通知领取义务；不知道则负及时发布招领公告义务。"
     scopeNote := "第315条文义未对“知道但通知后不领取”另设公告义务；通知后不领取的处理留待体系衔接判断，不在本模型中补充法定前置条件。"
     assumptions := ["知道与不知道二分支以三值事实表示；未知时两分支均保留未定。"]
     externalFacts := ["是否收到遗失物、是否知道权利人、是否通知领取及是否发布招领公告。"] },
   art315Duties⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art315_iff (c : LostPropertyFacts) :
    ((art315Duties c).notifyDuty = .established ↔
      c.receivedByDept = .established ∧ c.deptKnowsOwner = .established) ∧
    ((art315Duties c).announceDuty = .established ↔
      c.receivedByDept = .established ∧ c.deptKnowsOwner = .negated) := by
  cases hr : c.receivedByDept <;> cases hk : c.deptKnowsOwner <;>
    simp [art315Duties, hr, hk, FactStatus.and, FactStatus.not]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art315_notifyBreach_iff (c : LostPropertyFacts) :
    (art315Duties c).notifyBreach = .established ↔
      c.receivedByDept = .established ∧ c.deptKnowsOwner = .established ∧
        c.deptNotifiedOwner = .negated := by
  cases hr : c.receivedByDept <;> cases hk : c.deptKnowsOwner <;>
    cases hn : c.deptNotifiedOwner <;>
    simp [art315Duties, hr, hk, hn, FactStatus.and, FactStatus.not]

/-! ## 第316条：保管义务与故意/重大过失民事责任 -/

@[legal_model] structure Art316Outcome where
  custodyDuty : FactStatus
  custodyBreach : FactStatus
  faultLiability : FactStatus

@[legal_model] def art316Custody (c : LostPropertyFacts) : Art316Outcome :=
  { custodyDuty := c.custodyStage
    custodyBreach := FactStatus.and c.custodyStage (FactStatus.not c.properlyKept)
    faultLiability := FactStatus.and
      (FactStatus.and c.custodyStage c.intentOrGrossNegligence) c.damagedOrLost }

@[legal_model] def art316Binding : LegalModel (LostPropertyFacts → Art316Outcome) :=
  ⟨{ source := art316, methods := [.literal]
     conclusion := "送交前由拾得人、领取前由部门负责妥善保管；因故意或重大过失致毁损、灭失的承担民事责任。"
     scopeNote := "仅判断保管义务与过错责任触发，不判断免责事由、损害范围或赔偿数额。"
     externalFacts := ["是否处于送交前/领取前保管阶段、是否妥善保管、故意或重大过失及毁损灭失事实。"] },
   art316Custody⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art316_iff (c : LostPropertyFacts) :
    (art316Custody c).faultLiability = .established ↔
      c.custodyStage = .established ∧ c.intentOrGrossNegligence = .established ∧
        c.damagedOrLost = .established := by
  cases hs : c.custodyStage <;> cases hi : c.intentOrGrossNegligence <;>
    cases hd : c.damagedOrLost <;>
    simp [art316Custody, hs, hi, hd, FactStatus.and]

/-! ## 第317条：必要费用、悬赏承诺与侵占失权 -/

@[legal_model] structure Art317Outcome where
  necessaryExpensePayable : FactStatus
  rewardPayable : FactStatus
  embezzlementBar : FactStatus

@[legal_model] def art317Claims (c : LostPropertyFacts) : Art317Outcome :=
  { necessaryExpensePayable :=
      FactStatus.and c.ownerCollects (FactStatus.not c.finderEmbezzled)
    rewardPayable :=
      FactStatus.and (FactStatus.and c.ownerCollects c.rewardPromised)
        (FactStatus.not c.finderEmbezzled)
    embezzlementBar := c.finderEmbezzled }

@[legal_model] def art317Binding : LegalModel (LostPropertyFacts → Art317Outcome) :=
  ⟨{ source := art317p1, methods := [.literal, .systematic]
     supporting :=
       [⟨art317p2, .relatedProvision, "有悬赏寻找时领取人还须按承诺履行义务。"⟩,
        ⟨art317p3, .relatedProvision, "拾得人侵占遗失物时丧失必要费用与悬赏履行请求权。"⟩]
     conclusion := "权利人领取时须支付必要费用；有悬赏承诺时按承诺履行；拾得人侵占则两项请求权均被阻断。"
     scopeNote := "仅判断两项给付请求是否成立，不核定必要费用数额、悬赏有效性或侵占的实体认定。"
     externalFacts := ["权利人是否领取、是否悬赏、拾得人是否侵占遗失物。"] },
   art317Claims⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art317_iff (c : LostPropertyFacts) :
    (art317Claims c).rewardPayable = .established ↔
      c.ownerCollects = .established ∧ c.rewardPromised = .established ∧
        c.finderEmbezzled = .negated := by
  cases ho : c.ownerCollects <;> cases hp : c.rewardPromised <;>
    cases he : c.finderEmbezzled <;>
    simp [art317Claims, ho, hp, he, FactStatus.and, FactStatus.not]

/-- 防误报；不作为缺陷入库；待法学复核。
拾得人侵占遗失物时，必要费用与悬赏承诺两项请求权均被阻断。 -/
theorem art317_embezzlement_bars_claims (c : LostPropertyFacts)
    (hEmbezzled : c.finderEmbezzled = .established) :
    (art317Claims c).necessaryExpensePayable = .negated ∧
      (art317Claims c).rewardPayable = .negated := by
  cases ho : c.ownerCollects <;> cases hp : c.rewardPromised <;>
    simp [art317Claims, hEmbezzled, ho, hp, FactStatus.and, FactStatus.not]

/-! ## 第318条：发布招领公告起一年内无人认领归国家所有 -/

/-- 期间最后一日：自公告日起算一年，按第201条当日不计入、第202条到期月对应日为最后一日
（无对应日取该月末日，即 `Ymd.addYearsClamped?`）。公告日无效时返回 `none`（fail-closed，
由调用方转为 `.undetermined`）。 -/
def yearEndOf? (pub : Nat) : Option Ymd :=
  match Ymd.ofDay? pub with
  | none => none
  | some d => d.addYearsClamped? 1

/-- 第203条假日顺延后的期间末日的公历日序：以外部 `DaySchedule` 核定末日是否法定休假日并
顺延至休假日结束次日；公告日无效或无记载日 fail-closed 为 `none`（不静默忽略、不擅自推定）。 -/
def adjustedEndOrdinal? (holidaySchedule : DaySchedule) (pub : Nat) : Option Nat :=
  match yearEndOf? pub with
  | none => none
  | some e =>
      match adjustForHoliday holidaySchedule e with
      | .determined e' => some e'.toOrdinal
      | .unknown _ => none

/-- 第318条期间末日确定状态：末日（含假日顺延）可由外部核定且公告日有效时为 `.established`；
否则 `.undetermined`。 -/
def periodEndOutcome (holidaySchedule : DaySchedule) (pub : Nat) : FactStatus :=
  match adjustedEndOrdinal? holidaySchedule pub with
  | some _ => .established
  | none => .undetermined

/-- 第318条归国家状态。`noticePublished = .negated` 表示没有招领公告，因而第318条
“自发布招领公告之日起”的期间没有起算点，不成立归国家效果。期间末日由
`yearEndOf?`（第201、202条对应日）与 `adjustedEndOrdinal?`（第203条假日顺延）按真实公历确定：
末日当日仍在一年内（不归一），末日次日及以后无人认领才归一；认领日不晚于末日的仍在期内。
公告日无效或末日无记载日时保持 `.undetermined`。 -/
@[legal_model] def escheatStatus (holidaySchedule : DaySchedule) (c : LostPropertyFacts) : FactStatus :=
  match c.noticePublished with
  | .negated => .negated
  | .undetermined => .undetermined
  | .established =>
      match c.noticeDay with
      | none => .undetermined
      | some pub =>
          match adjustedEndOrdinal? holidaySchedule pub with
          | none => .undetermined
          | some endOrd =>
              match Ymd.ofDay? c.queryDay with
              | none => .undetermined
              | some q =>
                  if q.toOrdinal ≤ endOrd then .negated
                  else
                    match c.claimDay with
                    | some claimedDay =>
                        match c.claimed, Ymd.ofDay? claimedDay with
                        | .established, some cl =>
                            if cl.toOrdinal ≤ endOrd then .negated else .established
                        | _, _ => .undetermined
                    | none =>
                        match c.claimed with
                        | .negated => .established
                        | _ => .undetermined

@[legal_model] def escheatBinding : LegalModel (DaySchedule → LostPropertyFacts → FactStatus) :=
  ⟨{ source := art318, methods := [.literal, .systematic]
     supporting :=
       [⟨art201p1, .relatedProvision, "一年期间开始的当日不计入，自次日起算。"⟩,
        ⟨art202, .relatedProvision, "到期月对应日为期间最后一日；无对应日的以月末日为最后一日。"⟩,
        ⟨art203p1, .relatedProvision, "最后一日为法定休假日的，顺延至休假日结束的次日。"⟩]
     conclusion := "一年期间以发布招领公告之日为起算点；满一年无人认领且不存在期内认领时归国家所有。期间最后一日按第201、202条取公告日起算一年的对应日（无对应日取月末日），并按第203条以法定休假日历顺延。"
     scopeNote := "仅判断第318条归国家状态，不推定实际权属交付；未发布招领公告时期间无起算点，保留待法学复核。期间末日依真实公历对应日而非固定日数近似，法定休假日由外部 `DaySchedule` 核定，无记载日 fail-closed 为待定。"
     assumptions := ["公告发布日、查询日与认领日以 `YYYYMMDD` 日序编号表示并由入参核定有效；期间末日依 `Ymd.addYearsClamped?` 取对应日，闰年 2 月 29 日无对应日时取 2 月末日；假日顺延以外部 `DaySchedule` 核定，未记载即待定。"]
     externalFacts := ["是否发布招领公告、公告发布日、认领事实与认领日、查询时点，以及末日对应的法定休假日历。"] },
   escheatStatus⟩

/-! ## 知道权利人不领取时的公告与起算衔接 -/

/-- 知道权利人、已通知、不领取且未主动发布公告时的衔接状态标记：第315条无公告义务，
第318条期间因公告缺失而无起算点。标记本身不是缺陷定性。本函数不读取任何期间末日或日历，
与是否主动公告、是否另设起点互相独立。 -/
@[legal_model] def knownNonclaimGap (c : LostPropertyFacts) : FactStatus :=
  FactStatus.and
    (FactStatus.and
      (FactStatus.and c.receivedByDept c.deptKnowsOwner)
      (FactStatus.and c.deptNotifiedOwner (FactStatus.not c.ownerClaimedAfterNotice)))
    (FactStatus.not c.noticePublished)

@[legal_model] def knownNonclaimGapBinding : LegalModel (LostPropertyFacts → FactStatus) :=
  ⟨{ source := art315, methods := [.literal, .systematic]
     supporting := [⟨art318, .relatedProvision, "第318条把一年期间起算点限定为发布招领公告之日。"⟩]
     conclusion := "知道权利人时第315条只设及时通知领取义务，未规定通知后不领取仍应发布招领公告；第318条期间须以公告发布为起算点，因此知道且不领取而未公告时期间无法起算。"
     scopeNote := "仅标记本模块已建模条文的衔接状态，不排除有关部门主动公告或配套规范另有安排，不擅自定性。"
     externalFacts := ["是否收到遗失物、是否知道权利人、是否通知、权利人是否领取及是否实际发布公告。"] },
   knownNonclaimGap⟩

/-- 类推解释下的归国家状态：以部门通知领取之日为一年期间起算点，其余结构与第318条
文义模型一致（同样取真实公历对应日，而非固定日数）。该起算点尚无明文依据，仅供候选解释
对照，不进入现行规则集。 -/
@[legal_auxiliary "类推候选解释的对照函数，不进入现行规则集"]
def analogEscheatStatus (c : LostPropertyFacts) : FactStatus :=
  match c.deptNotifiedDay with
  | none => .undetermined
  | some start =>
      match Ymd.ofDay? start with
      | none => .undetermined
      | some sd =>
          match sd.addYearsClamped? 1 with
          | none => .undetermined
          | some ye =>
              match Ymd.ofDay? c.queryDay with
              | none => .undetermined
              | some q =>
                  if q.toOrdinal ≤ ye.toOrdinal then .negated
                  else
                    match c.claimDay with
                    | some claimedDay =>
                        match c.claimed, Ymd.ofDay? claimedDay with
                        | .established, some cl =>
                            if cl.toOrdinal ≤ ye.toOrdinal then .negated else .established
                        | _, _ => .undetermined
                    | none =>
                        match c.claimed with
                        | .negated => .established
                        | _ => .undetermined

/-- 类推解释下的衔接空白：字面空白在类推通知日起算的一年期间届满且无人认领时消解；
期间未满或认领事实未定时仍保留待定空白。仅用于候选解释对照。 -/
@[legal_auxiliary "类推候选解释的对照函数，不进入现行规则集"]
def analogKnownGap (c : LostPropertyFacts) : FactStatus :=
  FactStatus.and (knownNonclaimGap c) (FactStatus.not (analogEscheatStatus c))

/-- 防误报；不作为缺陷入库；待法学复核。
知道权利人并已通知但不领取、未发布公告时，第315条公告义务不成立，衔接标记成立，
第318条归国家效果因缺少公告起算点而不成立。 -/
theorem knownNonclaim_gap (holidaySchedule : DaySchedule) (c : LostPropertyFacts)
    (hReceived : c.receivedByDept = .established)
    (hKnows : c.deptKnowsOwner = .established)
    (hNotified : c.deptNotifiedOwner = .established)
    (hNotClaimed : c.ownerClaimedAfterNotice = .negated)
    (hNoNotice : c.noticePublished = .negated) :
    (art315Duties c).notifyDuty = .established ∧
      (art315Duties c).announceDuty = .negated ∧
      knownNonclaimGap c = .established ∧
      escheatStatus holidaySchedule c = .negated := by
  unfold art315Duties knownNonclaimGap escheatStatus
  simp [hReceived, hKnows, hNotified, hNotClaimed, hNoNotice,
    FactStatus.and, FactStatus.not]

/-- 防误报；不作为缺陷入库；待法学复核。
若有关部门在知道权利人且不领取时主动发布招领公告，第318条期间即可起算；当查询日已越过
按第201、202、203条确定的真实末日且无人认领时归国家。主动公告是可选的独立路径，不与
“知道且通知后不领取必须公告”的义务混同。 -/
theorem voluntary_notice_cures_clock (holidaySchedule : DaySchedule)
    (c : LostPropertyFacts) (pub endOrd : Nat) (q : Ymd)
    (hReceived : c.receivedByDept = .established)
    (hKnows : c.deptKnowsOwner = .established)
    (hNotified : c.deptNotifiedOwner = .established)
    (hNotClaimed : c.ownerClaimedAfterNotice = .negated)
    (hPublished : c.noticePublished = .established)
    (hDay : c.noticeDay = some pub)
    (hEnd : adjustedEndOrdinal? holidaySchedule pub = some endOrd)
    (hQuery : Ymd.ofDay? c.queryDay = some q)
    (hPast : endOrd < q.toOrdinal)
    (hClaimed : c.claimed = .negated)
    (hClaimDay : c.claimDay = none) :
    knownNonclaimGap c = .negated ∧ escheatStatus holidaySchedule c = .established := by
  have hgt : ¬ (q.toOrdinal ≤ endOrd) := by omega
  unfold knownNonclaimGap escheatStatus
  simp [hReceived, hKnows, hNotified, hNotClaimed, hPublished, hDay, hEnd, hQuery,
    hgt, hClaimed, hClaimDay, FactStatus.and, FactStatus.not]

/-! ## 第318条历法年：真实公历对应日，非固定日数 -/

/-- 防误报；不作为缺陷入库；待法学复核。
一年期间最后一日按第201、202条取公告日起算一年的对应日：公告日为有效公历日时，`yearEndOf?`
返回 `Ymd.addYearsClamped?`（无对应月日取月末日）。 -/
theorem yearEndOf?_spec (pub : Nat) (d : Ymd) (hd : Ymd.ofDay? pub = some d) :
    yearEndOf? pub = d.addYearsClamped? 1 := by
  unfold yearEndOf?
  rw [hd]

/-- 防误报；不作为缺陷入库；待法学复核。
固定日数近似确被真实历法取代：公告日 2023-03-01 的一年对应日为 2024-03-01，二者公历日序
相差 366 日（并非 365 日）。 -/
theorem yearEnd_2023_03_01_is_366_days :
    Ymd.ofDay? 20230301 = some ⟨2023, 3, 1⟩ ∧
      yearEndOf? 20230301 = some ⟨2024, 3, 1⟩ ∧
      (⟨2024, 3, 1⟩ : Ymd).toOrdinal = (⟨2023, 3, 1⟩ : Ymd).toOrdinal + 366 := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
无对应月日取月末日：2019-02-29（非法日，作为闰年对应日规则的代表由有效闰日 `2020-02-29`
一年后落到 `2021-02-28`）——公告日为闰年 2 月 29 日时，次年无 2 月 29 日，末日取 2 月末日。 -/
theorem yearEnd_feb29_clamps_to_month_end :
    (⟨2024, 2, 29⟩ : Ymd).addYearsClamped? 1 = some ⟨2025, 2, 28⟩ ∧
      yearEndOf? 20240229 = some ⟨2025, 2, 28⟩ := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
**外部校日不能改变内部比较。** 在法定假日历对期间末日无记载（按第203条 fail-closed 为
`.undetermined`）时，2023-03-01 公告的期间末日无法确定，`escheatStatus` 必为待定，绝不
按 `公告日+365`（=2024-02-29）私自判为归国家。 -/
theorem escheat_undeclared_holiday_is_undetermined (c : LostPropertyFacts)
    (hPub : c.noticeDay = some 20230301)
    (hNoData : adjustForHoliday (fun _ => DayClass.unknown) ⟨2024, 3, 1⟩ =
      .unknown .missingHolidayData)
    (hNotNeg : c.noticePublished ≠ .negated) :
    escheatStatus (fun _ => DayClass.unknown) c = .undetermined := by
  have hye : yearEndOf? 20230301 = some ⟨2024, 3, 1⟩ := by decide
  unfold escheatStatus adjustedEndOrdinal?
  simp [hPub, hye, hNoData]
  cases hpn : c.noticePublished with
  | negated => exact absurd hpn hNotNeg
  | undetermined => rfl
  | established => rfl

/-- 防误报；不作为缺陷入库；待法学复核。
**对应日当日仍在期内。** 2023-03-01 公告、2024-03-01（第366日）为一年期间末日，末日当日
仍在一年的期间内，即使无人认领也不归国家：`escheatStatus` 为否定。 -/
theorem escheat_corresponding_day_still_within (c : LostPropertyFacts)
    (hPub : c.noticeDay = some 20230301)
    (hQuery : Ymd.ofDay? c.queryDay = some ⟨2024, 3, 1⟩)
    (hPublished : c.noticePublished = .established) :
    escheatStatus (fun _ => DayClass.workday) c = .negated := by
  have hend : adjustedEndOrdinal? (fun _ => DayClass.workday) 20230301 =
      some (⟨2024, 3, 1⟩ : Ymd).toOrdinal := by decide
  unfold escheatStatus
  simp [hPublished, hPub, hend, hQuery]

/-- 防误报；不作为缺陷入库；待法学复核。
**末日的次日归一。** 同一 2023-03-01 公告，查询日为 2024-03-02（末日次日）、无人认领时，
第318条归国家效果成立。 -/
theorem escheat_day_after_escheats (c : LostPropertyFacts)
    (hPub : c.noticeDay = some 20230301)
    (hQuery : Ymd.ofDay? c.queryDay = some ⟨2024, 3, 2⟩)
    (hPublished : c.noticePublished = .established)
    (hClaimed : c.claimed = .negated) (hClaimDay : c.claimDay = none) :
    escheatStatus (fun _ => DayClass.workday) c = .established := by
  have hend : adjustedEndOrdinal? (fun _ => DayClass.workday) 20230301 =
      some (⟨2024, 3, 1⟩ : Ymd).toOrdinal := by decide
  have hgt : ¬ ((⟨2024, 3, 2⟩ : Ymd).toOrdinal ≤ (⟨2024, 3, 1⟩ : Ymd).toOrdinal) := by decide
  unfold escheatStatus
  simp [hPublished, hPub, hend, hQuery, hgt, hClaimed, hClaimDay]

/-- 防误报；不作为缺陷入库；待法学复核。
**2023-03-01 公告的三段式复查。** 末日对应日 2024-03-01（第366日）当日仍在期内不归一；
末日次日 2024-03-02 无人认领归一；末日前一日 2024-02-29 认领仍在期内不归一。 -/
theorem escheat_2023_03_01_boundaries :
    let base : LostPropertyFacts :=
      ⟨.established, .established, .established, .established, .established, .established,
        .established, some 20230301, .negated, .established, some 20230301, .negated, none,
        20240301, .established, .established, .negated, .negated, .established, .negated, .negated⟩
    let sched : DaySchedule := fun _ => DayClass.workday
    escheatStatus sched base = .negated ∧
    escheatStatus sched { base with queryDay := 20240302 } = .established ∧
    escheatStatus sched { base with queryDay := 20240302, claimed := .established, claimDay := some 20240229 } = .negated ∧
    escheatStatus sched { base with queryDay := 20240302, claimed := .established, claimDay := some 20240301 } = .negated ∧
    escheatStatus sched { base with queryDay := 20240302, claimed := .established, claimDay := some 20240302 } = .established := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
未发布招领公告时，第318条期间从未起算，归国家状态为否定。 -/
theorem escheat_no_notice (holidaySchedule : DaySchedule) (c : LostPropertyFacts)
    (hNoNotice : c.noticePublished = .negated) :
    escheatStatus holidaySchedule c = .negated := by
  unfold escheatStatus
  simp [hNoNotice]

/-- 防误报；不作为缺陷入库；待法学复核。
已发布招领公告但公告发布日未核定时，第318条期间无法起算，归国家状态保持待定。 -/
theorem escheat_pending (holidaySchedule : DaySchedule) (c : LostPropertyFacts)
    (hPublished : c.noticePublished = .established)
    (hNoDay : c.noticeDay = none) :
    escheatStatus holidaySchedule c = .undetermined := by
  unfold escheatStatus
  simp [hPublished, hNoDay]


/-! ## 候选解释登记：全部 unverified，不进入现行规则集 -/

@[legal_model] def literalKnownGapCandidate : Interpretation.Candidate LostPropertyFacts :=
  { id := "civil-lost-property-known-gap"
    provisionId := "cn_03_001:2021-01-01:318.1"
    methods := [.literal, .systematic]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国民法典第315、318条文义"
               effectiveDate := some 20210101
               scopeNote := "仅检验第315、318条已建模衔接，不排除其他规定。" }
    status := .unverified
    applies := fun c => c.receivedByDept = .established ∧ c.deptKnowsOwner = .established ∧
      c.deptNotifiedOwner = .established ∧ c.ownerClaimedAfterNotice = .negated ∧
      c.noticePublished = .negated
    holds := fun c => knownNonclaimGap c = .established }

@[legal_model] def notificationAnalogCandidate : Interpretation.Candidate LostPropertyFacts :=
  { id := "civil-lost-property-notification-analog"
    provisionId := "cn_03_001:2021-01-01:318.1"
    methods := [.purposive, .systematic]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "待核证的“通知后起算/视为公告”类推解释假设"
               scopeNote := "第318条明文起算点为公告发布日；本候选以通知领取日作为类推起算点，尚无明文依据，仅供复核。" }
    status := .unverified
    applies := fun c => c.receivedByDept = .established ∧ c.deptKnowsOwner = .established ∧
      c.deptNotifiedOwner = .established ∧ c.ownerClaimedAfterNotice = .negated ∧
      c.noticePublished = .negated ∧ c.deptNotifiedDay ≠ none
    holds := fun c => analogKnownGap c = .established }

/-- 主动公告候选：在知道权利人、已通知、不领取的字面事实域上，部门是否主动发布公告本身
仍可独立取值；“公告已发布且满一年归一”只是可选路径的描述，不由本候选强行断言当前解释。
真正进入现行规则集的是第318条文义模型 `escheatStatus`，并非本候选。 -/
@[legal_model] def voluntaryNoticeCandidate : Interpretation.Candidate LostPropertyFacts :=
  { id := "civil-lost-property-voluntary-notice"
    provisionId := "cn_03_001:2021-01-01:315.1"
    methods := [.literal, .systematic]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国民法典第315条不禁止知道权利人时主动发布招领公告"
               effectiveDate := some 20210101
               scopeNote := "只说明主动公告可使第318条期间起算，不表示本法为知道情形设定了公告义务，也不自行认定当前解释。" }
    status := .unverified
    applies := fun c => c.receivedByDept = .established ∧ c.deptKnowsOwner = .established ∧
      c.deptNotifiedOwner = .established ∧ c.ownerClaimedAfterNotice = .negated
    holds := fun c => c.noticePublished = .established }

@[legal_model] def lostPropertyCandidates :
    List (Interpretation.Candidate LostPropertyFacts) :=
  [literalKnownGapCandidate, notificationAnalogCandidate, voluntaryNoticeCandidate]

@[legal_model] def lostPropertyCandidateBinding :
    LegalModel (Unit → List (Interpretation.Candidate LostPropertyFacts)) :=
  ⟨{ source := art315, methods := [.literal, .systematic, .purposive]
     supporting := [⟨art318, .relatedProvision, "第318条以招领公告发布日为一年期间起算点。"⟩]
     conclusion := "知道权利人不领取时公告程序与第318条起算点存在字面衔接空白，候选解释包括承认空白、类推通知后起算及有关部门主动公告三种路径；三者定位与作用互不相同（承认字面空白、另设类推起点、主动公告的另一路径），均未获有权确认，均不进入现行规则集。"
     scopeNote := "候选全部 unverified，不进入现行规则集；主动公告与另设起点分列，不混同为现行解释，不擅自认定立法缺陷或解释空白。"
     externalFacts := ["有关部门是否实际主动公告、是否有其他规范或有权解释，均未在本模块内核定。"] },
   fun _ => lostPropertyCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。
三项候选解释均未进入现行规则集。 -/
theorem lostPropertyCandidates_unverified :
    lostPropertyCandidates.all (fun cand => cand.isCurrent = false) = true := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
在同一“知道权利人、已通知、不领取、未公告且通知日已知”事实下，字面空白与类推通知后起算
两候选对一年期间届满后的衔接空白给出相反判断：字面口径仍无起算点，类推口径按通知日真实
对应日已可归国家。 -/
theorem lostPropertyCandidates_disagree :
    Interpretation.DisagreeOn
      (fun c : LostPropertyFacts => c.receivedByDept = .established ∧
        c.deptKnowsOwner = .established ∧ c.deptNotifiedOwner = .established ∧
        c.deptNotifiedDay ≠ none ∧
        c.ownerClaimedAfterNotice = .negated ∧ c.noticePublished = .negated)
      literalKnownGapCandidate.holds notificationAnalogCandidate.holds := by
  refine ⟨⟨.established, .negated, .negated, .negated, .established, .established,
      .established, some 20230101, .negated, .negated, none, .negated, none, 20240103,
      .established, .established, .negated, .negated, .negated, .negated, .negated⟩, ?_, ?_⟩
  · decide
  · left
    constructor
    · simp only [literalKnownGapCandidate, knownNonclaimGap]
      decide
    · simp only [notificationAnalogCandidate, analogKnownGap, analogEscheatStatus,
        knownNonclaimGap]
      decide

end CnLaw.Semantics.LostPropertyClaim
