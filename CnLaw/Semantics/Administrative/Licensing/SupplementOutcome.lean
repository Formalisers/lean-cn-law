import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政许可法》第 32 条：补正逾期或补正后仍不齐的受理处理

全国骨架现行文本（`cn_04_043`，2019-04-23 施行，核对日期 2026-12-15）。
公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/

本模块核对统一缺陷线索 `a7ae4c60bb87` 所涉第 32 条补正逾期或补正后仍不齐的
受理处理空白，并建模紧邻的第 82 条期限计算规则以及第 32 条第 2 款书面凭证义务。
注意：任务提供的全国骨架文本第 32 条仅保留引言和末款，印刷分项（一）至（六）
缺漏；本模块不编造缺失引文，只以任务文本可逐字核对的引言、末款和线索摘要所述
分支类别建立模型，缺失分项的独立结构核对留待法学与语料复核。
- 第 32 条引言：行政机关对申请人提出的行政许可申请应根据下列情况分别作出处理。
- 第 32 条第 2 款：受理或不予受理应出具加盖专用印章和注明日期的书面凭证。
- 第 82 条：本法规定的行政机关实施行政许可的期限以工作日计算，不含法定节假日。

共用口径：工作日以自然数工作日序号表示，不含法定节假日；收到日与观察日按闭区间
比较，五日期限末日为收件日加五，观察日超过该日为逾期。缺失日期或事实保留未定。
既有 `Licensing/Intake.lean` 为旧式模块，本模块不修改该文件，聚焦补正后的受理处理出口。
候选解释均为待法学复核的未定性线索，不进入现行规则集。
-/

namespace CnLaw.Semantics.Licensing.SupplementOutcome
open CnLaw CnLaw.Organization CnLaw.Interpretation

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem ofBool_decide_est (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases h : p <;> simp [FactStatus.ofBool, h]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> simp [FactStatus.ofBool]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_est_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 82 条：工作日期限计算 -/

@[legal_source] def art82 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 82, "1"⟩
  quotation := "本法规定的行政机关实施行政许可的期限以工作日计算，不含法定节假日。"

/-- 以工作日序号比较期限：start 与 finish 均已换算为不含法定节假日的工作日序号。 -/
@[legal_model] def withinWorkingDays (limit : Nat)
    (start finish : Option Nat) : FactStatus :=
  match start, finish with
  | some s, some f =>
      .ofBool (decide (s ≤ f ∧ f ≤ s + limit))
  | _, _ => .undetermined

@[legal_model] def workdayModel :
    LegalModel (Nat → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := art82
     methods := [.literal]
     conclusion := "行政许可期限以工作日计算，不含法定节假日；输入的工作日序号已排除节假日。"
     scopeNote := "仅核对工作日序号下的期限端点，不判断具体节假日日历及期限起算规则。"
     assumptions := ["start 与 finish 为按工作日折算后的自然数序号，起止端点均计入。"]
     externalFacts := ["起算工作日、届满工作日及实际事件日。"] },
   withinWorkingDays⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem withinWorkingDays_iff (limit s f : Nat) :
    withinWorkingDays limit (some s) (some f) = .established ↔
      s ≤ f ∧ f ≤ s + limit := by
  simp only [withinWorkingDays]
  exact ofBool_decide_est _

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem withinWorkingDays_unknown (limit : Nat) (s : Option Nat) :
    withinWorkingDays limit s none = .undetermined ∧
    withinWorkingDays limit none (some 1) = .undetermined := by
  cases s <;> simp [withinWorkingDays]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem withinWorkingDays_boundary :
    withinWorkingDays 5 (some 10) (some 15) = .established ∧
    withinWorkingDays 5 (some 10) (some 16) = .negated := by
  decide

/-! ## 第 32 条第 2 款：受理或不予受理的书面凭证 -/

@[legal_source] def art32p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 32, "2"⟩
  quotation := "行政机关受理或者不予受理行政许可申请，应当出具加盖本行政机关专用印章和注明日期的书面凭证。"

/-- 作出受理或不予受理处理时应出具书面凭证；未作决定时不由此款直接触发。 -/
@[legal_model] def receiptChain (decisionMade receiptIssued : FactStatus) : FactStatus :=
  decisionMade.not.or receiptIssued

@[legal_model] def receiptModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32p2
     methods := [.literal]
     conclusion := "受理或者不予受理均应出具加盖专用印章并注明日期的书面凭证；处理尚未作出时不直接触发。"
     scopeNote := "仅核对书面凭证义务触发，不判断凭证形式瑕疵的具体后果。"
     externalFacts := ["是否已作出受理或不予受理处理、是否已出具书面凭证。"] },
   receiptChain⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem receiptChain_iff (d r : FactStatus) :
    receiptChain d r = .established ↔
      d = .negated ∨ r = .established := by
  unfold receiptChain
  rw [or_est_iff, not_est_iff]

/-! ## 第 32 条引言：补正逾期或补正后仍不齐的处理出口 -/

@[legal_source] def art32p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 32, "1"⟩
  quotation := "行政机关对申请人提出的行政许可申请，应当根据下列情况分别作出处理："

/-- 申请人、收件与补正事实；noticeGiven 表示是否已一次告知全部补正内容。 -/
@[legal_model] structure SupplementCase where
  /-- 申请事项属于本行政机关职权范围。 -/
  withinAuthority : FactStatus
  /-- 申请材料齐全、符合法定形式。 -/
  completeOnFiling : FactStatus
  /-- 是否已当场或五日内一次告知需要补正的全部内容。 -/
  noticeGiven : FactStatus
  /-- 收件日、观察日、补正告知日的工作日序号。 -/
  receivedDay : Option Nat
  observedDay : Option Nat
  noticeDay : Option Nat
  /-- 行政机关指定的补正期限已经届满。 -/
  supplementWindowClosed : FactStatus
  /-- 已按照要求提交全部补正申请材料（含补正后仍不齐的情形否）。 -/
  supplementComplete : FactStatus

/-- 是否在五工作日内告知全部补正内容；未告知为否定，日期缺失保留未定。 -/
@[legal_model] def noticeTimely (c : SupplementCase) : FactStatus :=
  match c.noticeGiven with
  | .established => withinWorkingDays 5 c.receivedDay c.noticeDay
  | .negated => .negated
  | .undetermined => .undetermined

/-- 截至观察日是否已逾期未告知或逾期才告知；未告知时以收到日后第五工作日届满为界。 -/
@[legal_model] def noticeMissed (c : SupplementCase) : FactStatus :=
  match c.noticeGiven, c.receivedDay, c.observedDay, c.noticeDay with
  | .negated, some r, some o, _ => .ofBool (decide (r + 5 < o))
  | .established, some r, some o, some n =>
      if r ≤ n ∧ n ≤ o then .ofBool (decide (r + 5 < n)) else .undetermined
  | _, _, _, _ => .undetermined

/-- 材料齐全或已按要求补齐且属于职权范围时的受理义务。 -/
@[legal_model] def acceptDuty (c : SupplementCase) : FactStatus :=
  c.withinAuthority.and
    (c.completeOnFiling.or ((noticeTimely c).and c.supplementComplete))

/-- 逾期不告知时自收到申请材料之日起即为受理的拟制受理。 -/
@[legal_model] def deemedAcceptance (c : SupplementCase) : FactStatus :=
  FactStatus.all [c.withinAuthority, c.completeOnFiling.not, noticeMissed c]

/-- 不属于本行政机关职权范围时的不予受理处理。 -/
@[legal_model] def refusalDuty (c : SupplementCase) : FactStatus :=
  c.withinAuthority.not

/-- 已告知补正、补正期限届满但补正材料仍不齐或逾期未补正的状态。 -/
@[legal_model] def gapPosition (c : SupplementCase) : FactStatus :=
  FactStatus.all [c.withinAuthority, c.completeOnFiling.not, noticeTimely c,
    c.supplementWindowClosed, c.supplementComplete.not, (noticeMissed c).not]

/-- 单次申请在本条各种处理路径下的输出。 -/
@[legal_model] structure SupplementOutcome where
  accept : FactStatus
  deemedAccept : FactStatus
  refuse : FactStatus
  gap : FactStatus

@[legal_model] def outcomeOf (c : SupplementCase) : SupplementOutcome :=
  { accept := acceptDuty c
    deemedAccept := deemedAcceptance c
    refuse := refusalDuty c
    gap := gapPosition c }

@[legal_model] def supplementOutcomeModel :
    LegalModel (SupplementCase → SupplementOutcome) :=
  ⟨{ source := art32p1
     methods := [.literal, .systematic]
     supporting := [⟨art82, .relatedProvision, "第 82 条规定本条期限以工作日计算，不含法定节假日。"⟩,
       ⟨art32p2, .relatedProvision, "第 32 条第 2 款要求受理或不予受理时出具书面凭证。"⟩]
     conclusion := "对职权范围内材料不齐的申请先告知补正，按期补齐则受理，逾期不告知则拟制受理；不属于职权的不予受理。补正期限届满仍不齐或逾期不补正时，本条文义未给出受理或不予受理的出口。"
     scopeNote := "仅核对第 32 条列明处理路径及补正失败位置的规范状态，不判断应采何种补充处理，不认定立法瑕疵或解释空白。"
     assumptions := ["以工作日序号表示期限，第五工作日届满前仍可告知，收件日与观察日先后由外部核定。"]
     externalFacts := ["是否属于本行政机关职权、材料是否齐全、是否一次告知、补正期限是否届满及申请人是否按要求提交全部补正材料。"] },
   outcomeOf⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem noticeTimely_iff (c : SupplementCase) (r n : Nat)
    (hg : c.noticeGiven = .established)
    (hr : c.receivedDay = some r) (hn : c.noticeDay = some n) :
    noticeTimely c = .established ↔ r ≤ n ∧ n ≤ r + 5 := by
  unfold noticeTimely
  rw [hg]
  unfold withinWorkingDays
  rw [hr, hn]
  exact ofBool_decide_est _

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem noticeMissed_silence_iff (c : SupplementCase) (r o : Nat)
    (hg : c.noticeGiven = .negated)
    (hr : c.receivedDay = some r) (ho : c.observedDay = some o) :
    noticeMissed c = .established ↔ r + 5 < o := by
  unfold noticeMissed
  rw [hg, hr, ho]
  exact ofBool_decide_est _

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem acceptDuty_iff (c : SupplementCase) :
    acceptDuty c = .established ↔
      c.withinAuthority = .established ∧
        (c.completeOnFiling = .established ∨
          (noticeTimely c = .established ∧ c.supplementComplete = .established)) := by
  unfold acceptDuty
  simp only [FactStatus.and_eq_established_iff, or_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem deemedAcceptance_iff (c : SupplementCase) :
    deemedAcceptance c = .established ↔
      c.withinAuthority = .established ∧ c.completeOnFiling = .negated ∧
        noticeMissed c = .established := by
  unfold deemedAcceptance
  simp [FactStatus.all_eq_established_iff, not_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem refusalDuty_iff (c : SupplementCase) :
    refusalDuty c = .established ↔ c.withinAuthority = .negated := by
  unfold refusalDuty
  exact not_est_iff _

/-- 补正期限届满后仍不齐或逾期未补正时，受理、拟制受理与不予受理三种明文出口均不成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem gap_no_statutory_outcome (c : SupplementCase)
    (h : gapPosition c = .established) :
    acceptDuty c = .negated ∧ deemedAcceptance c = .negated ∧
      refusalDuty c = .negated := by
  unfold gapPosition at h
  rw [FactStatus.all_eq_established_iff] at h
  have hcomp := h c.withinAuthority (by simp)
  have hnotComplete := h c.completeOnFiling.not (by simp)
  have htimely := h (noticeTimely c) (by simp)
  have hclosed := h c.supplementWindowClosed (by simp)
  have hnotSupplement := h c.supplementComplete.not (by simp)
  have hnotMissed := h (noticeMissed c).not (by simp)
  have hcNeg : c.completeOnFiling = .negated := (not_est_iff _).mp hnotComplete
  have hsNeg : c.supplementComplete = .negated := (not_est_iff _).mp hnotSupplement
  have hmNeg : noticeMissed c = .negated := (not_est_iff _).mp hnotMissed
  constructor
  · unfold acceptDuty
    rw [hcomp, hcNeg, hsNeg, htimely]
    rfl
  · constructor
    · unfold deemedAcceptance
      rw [hcomp, hcNeg, hmNeg]
      simp [FactStatus.all, FactStatus.and, FactStatus.not]
    · unfold refusalDuty
      rw [hcomp]
      rfl

/-- 合成补正失败样本：属于职权、材料不齐、已按期告知、补正期限届满但未按要求补齐。
防误报；不作为缺陷入库；待法学复核。 -/
theorem supplement_failure_no_outcome :
    let c : SupplementCase :=
      { withinAuthority := .established, completeOnFiling := .negated,
        noticeGiven := .established, receivedDay := some 10,
        observedDay := some 20, noticeDay := some 12,
        supplementWindowClosed := .established, supplementComplete := .negated }
    gapPosition c = .established ∧ acceptDuty c = .negated ∧
      deemedAcceptance c = .negated ∧ refusalDuty c = .negated := by
  simp [gapPosition, acceptDuty, deemedAcceptance, refusalDuty, noticeTimely,
    noticeMissed, withinWorkingDays, FactStatus.all, FactStatus.and, FactStatus.or,
    FactStatus.not, FactStatus.ofBool]

/-- 逾期未告知的拟制受理：收件日后第五工作日届满仍属未逾期，第六工作日构成逾期。
防误报；不作为缺陷入库；待法学复核。 -/
theorem silence_deemed_acceptance :
    let c1 : SupplementCase :=
      { withinAuthority := .established, completeOnFiling := .negated,
        noticeGiven := .negated, receivedDay := some 10,
        observedDay := some 15, noticeDay := none,
        supplementWindowClosed := .negated, supplementComplete := .negated }
    let c2 : SupplementCase := { c1 with observedDay := some 16 }
    deemedAcceptance c1 = .negated ∧ deemedAcceptance c2 = .established := by
  simp [deemedAcceptance, noticeMissed, FactStatus.all, FactStatus.and,
    FactStatus.not, FactStatus.ofBool]

/-! 并列候选解释：均标记为 `unverified`，仅作线索复核对照。 -/

/-- 字面处理出口读法：补正期限届满仍不齐或逾期不补正时无明文受理处理。 -/
@[legal_model] def literalGapCandidate : Interpretation.Candidate SupplementCase where
  id := "licensing-32-post-supplement-gap"
  provisionId := "cn_04_043#art32"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国行政许可法第 32 条"
             effectiveDate := some 20190423
             scopeNote := "按第 32 条列明处理路径，补正失败位置不触发受理、拟制受理或不予受理。" }
  status := .unverified
  applies := fun c => c.withinAuthority = .established
  holds := fun c => gapPosition c = .established

/-- 体系完整读法：假定列明框架覆盖所有申请，补正失败时仍存在某种法定处理。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_model] def impliedDispositionCandidate : Interpretation.Candidate SupplementCase where
  id := "licensing-32-implied-disposition"
  provisionId := "cn_04_043#art32"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第 32 条处理框架完备性假设"
             effectiveDate := some 20190423
             scopeNote := "假定至少有一个列明处理出口成立；条文本身未明定补正失败的出口。" }
  status := .unverified
  applies := fun c => c.withinAuthority = .established
  holds := fun c =>
    (acceptDuty c).or ((deemedAcceptance c).or (refusalDuty c)) = .established

@[legal_model] def supplementCandidates (_ : Unit) : List (Interpretation.Candidate SupplementCase) :=
  [literalGapCandidate, impliedDispositionCandidate]

@[legal_model] def supplementCandidatesModel :
    LegalModel (Unit → List (Interpretation.Candidate SupplementCase)) :=
  ⟨{ source := art32p1
     methods := [.literal, .systematic]
     supporting := [⟨art82, .relatedProvision, "本条期限以工作日计算。"⟩]
     conclusion := "就补正期限届满仍不齐或逾期未补正时的法定处理并列无明文出口与体系完整存在处理两项待复核解释。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。"
     externalFacts := ["职权范围、材料是否齐全、是否一次告知、补正期限及补正提交事实。"] },
   supplementCandidates⟩

private theorem supplementGapWitness_gap :
    let c : SupplementCase :=
      { withinAuthority := .established, completeOnFiling := .negated,
        noticeGiven := .established, receivedDay := some 10,
        observedDay := some 20, noticeDay := some 12,
        supplementWindowClosed := .established, supplementComplete := .negated }
    gapPosition c = .established := by
  simp [gapPosition, noticeTimely, noticeMissed, withinWorkingDays, FactStatus.all,
    FactStatus.and, FactStatus.not, FactStatus.ofBool]

/-- 在补正失败的合成场景上，字面出口读法与体系完整读法给出相反判定。
防误报；不作为缺陷入库；待法学复核。 -/
theorem supplement_readings_disagree :
    DisagreeOn
      (fun c : SupplementCase =>
        c.withinAuthority = .established ∧
        c.completeOnFiling = .negated ∧
        noticeTimely c = .established ∧
        c.supplementWindowClosed = .established ∧
        c.supplementComplete = .negated ∧
        noticeMissed c = .negated)
      (fun c => gapPosition c = .established)
      (fun c => (acceptDuty c).or ((deemedAcceptance c).or (refusalDuty c)) = .established) := by
  let c : SupplementCase :=
    { withinAuthority := .established, completeOnFiling := .negated,
      noticeGiven := .established, receivedDay := some 10,
      observedDay := some 20, noticeDay := some 12,
      supplementWindowClosed := .established, supplementComplete := .negated }
  refine ⟨c, ?_, Or.inl ⟨?_, ?_⟩⟩
  · simp [c, noticeTimely, noticeMissed, withinWorkingDays, FactStatus.ofBool]
  · simpa using supplementGapWitness_gap
  · intro h
    have hno := gap_no_statutory_outcome c (by simpa using supplementGapWitness_gap)
    simp [hno.1, hno.2.1, hno.2.2, FactStatus.or] at h

/-- 两项候选均不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem readingCandidates_pending :
    (supplementCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    literalGapCandidate.isCurrent = false ∧
    impliedDispositionCandidate.isCurrent = false := by
  simp [supplementCandidatesModel, supplementCandidates, literalGapCandidate, impliedDispositionCandidate,
    Interpretation.Candidate.isCurrent, Interpretation.CandidateStatus.inCurrentRuleSet]

end CnLaw.Semantics.Licensing.SupplementOutcome
