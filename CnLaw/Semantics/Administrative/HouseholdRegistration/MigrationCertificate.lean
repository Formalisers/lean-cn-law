import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国户口登记条例》迁移证件与迁入登记

全国骨架现行文本（`cn_04_001`，1958-01-09 施行，核对日期 2026-12-15）。
公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/

本模块核对统一缺陷线索 `e422be1afdcd` 所涉第 13 条迁移证遗失后的申报路径，
并建模紧邻的第 10 条迁出登记、第 11 条应征入伍迁出及第 13 条迁入申报：
- 第 10 条：迁出前申报迁出登记、领取迁移证件、注销户口；农村迁往城市须持
  录用、录取或准予迁入证明；迁往边防地区须经县、市、市辖区公安机关批准。
- 第 11 条：被征集服现役的公民凭入伍通知书申报迁出登记、注销户口，不发迁移证件。
- 第 13 条第 1 款：到达迁入地后，城市三日内、农村十日内，由本人或户主持
  迁移证件申报迁入登记并缴销迁移证件。
- 第 13 条第 2 款：没有迁移证件的公民仅列举复员转业退伍军人、回国华侨留学生、
  被释放人员三类可凭其他证件申报迁入登记；未明定普通迁移人证书遗失、毁损后的
  补办或替代申报路径。

共用口径：日期用自然数日序号，到达日与申报日按闭区间比较；无日期事实保留未定。
“三日内/十日内”按到达日至申报日的日序号差处理，具体期间起算与顺延规则另核。
候选解释均为待法学复核的未定性线索，不进入现行规则集。
-/

namespace CnLaw.Semantics.HouseholdRegistration
open CnLaw CnLaw.Organization CnLaw.Interpretation

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> simp [FactStatus.ofBool]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem decide_true_of (p : Prop) [Decidable p] (h : p) : decide p = true := by
  simpa using h

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem decide_false_of (p : Prop) [Decidable p] (h : ¬ p) : decide p = false := by
  simpa using h

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_est_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 10 条：迁出登记、证明与边防批准 -/

@[legal_source] def art10p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 10, "1"⟩
  quotation := "公民迁出本户口管辖区，由本人或者户主在迁出前向户口登记机关申报迁出登记，领取迁移证件，注销户口。"

@[legal_source] def art10p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 10, "2"⟩
  quotation := "公民由农村迁往城市，必须持有城市劳动部门的录用证明，学校的录取证明，或者城市户口登记机关的准予迁入的证明，向常住地户口登记机关申请办理迁出手续。"

@[legal_source] def art10p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 10, "3"⟩
  quotation := "公民迁往边防地区，必须经过常住地县、市、市辖区公安机关批准。"

@[legal_model] structure MoveOutFacts where
  /-- 迁出前已向户口登记机关申报迁出登记。 -/
  declaredMoveOut : FactStatus
  /-- 已领取迁移证件。 -/
  obtainedCertificate : FactStatus
  /-- 已注销户口。 -/
  cancelledHousehold : FactStatus
  /-- 属于由农村迁往城市。 -/
  ruralToUrban : FactStatus
  /-- 劳动部门录用证明、学校录取证明、准予迁入证明分别取证。 -/
  employmentProof : FactStatus
  schoolProof : FactStatus
  cityEntryApproval : FactStatus
  /-- 属于迁往边防地区。 -/
  borderArea : FactStatus
  /-- 经常住地县、市、市辖区公安机关批准。 -/
  borderApproval : FactStatus

@[legal_model] def ruralToUrbanProof (f : MoveOutFacts) : FactStatus :=
  f.employmentProof.or (f.schoolProof.or f.cityEntryApproval)

@[legal_model] def ruralToUrbanRequirement (f : MoveOutFacts) : FactStatus :=
  f.ruralToUrban.not.or (ruralToUrbanProof f)

@[legal_model] def borderRequirement (f : MoveOutFacts) : FactStatus :=
  f.borderArea.not.or f.borderApproval

@[legal_model] def moveOutChain (f : MoveOutFacts) : FactStatus :=
  FactStatus.all [f.declaredMoveOut, f.obtainedCertificate, f.cancelledHousehold,
    ruralToUrbanRequirement f, borderRequirement f]

@[legal_model] def moveOutModel : LegalModel (MoveOutFacts → FactStatus) :=
  ⟨{ source := art10p1
     methods := [.literal, .systematic]
     supporting := [⟨art10p2, .relatedProvision, "农村迁往城市的证明要求。"⟩,
       ⟨art10p3, .relatedProvision, "迁往边防地区的批准要求。"⟩]
     conclusion := "迁出登记、领取迁移证件、注销户口是基础要求；农村迁城与迁往边防另加证明或批准条件。"
     scopeNote := "仅核对第 10 条迁出条件，不判断机关受理及迁入地登记。"
     externalFacts := ["迁出申报、领取证件、注销户口、迁移方向、所持证明及边防批准。"] },
   moveOutChain⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem moveOutChain_iff (f : MoveOutFacts) :
    moveOutChain f = .established ↔
      f.declaredMoveOut = .established ∧ f.obtainedCertificate = .established ∧
      f.cancelledHousehold = .established ∧
      ruralToUrbanRequirement f = .established ∧
      borderRequirement f = .established := by
  unfold moveOutChain
  simp [FactStatus.all_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem ruralToUrbanRequirement_iff (f : MoveOutFacts) :
    ruralToUrbanRequirement f = .established ↔
      f.ruralToUrban = .negated ∨ f.employmentProof = .established ∨
        f.schoolProof = .established ∨ f.cityEntryApproval = .established := by
  unfold ruralToUrbanRequirement ruralToUrbanProof
  simp only [or_est_iff, not_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem borderRequirement_iff (f : MoveOutFacts) :
    borderRequirement f = .established ↔
      f.borderArea = .negated ∨ f.borderApproval = .established := by
  unfold borderRequirement
  rw [or_est_iff, not_est_iff]

/-! ## 第 11 条：应征入伍迁出与不发迁移证件 -/

@[legal_source] def art11 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 11, "1"⟩
  quotation := "被征集服现役的公民，在入伍前，由本人或者户主持应征公民入伍通知书向常住地户口登记机关申报迁出登记，注销户口，不发迁移证件。"

@[legal_model] def militaryMoveOut (conscripted notice declare cancel : FactStatus) : FactStatus :=
  FactStatus.all [conscripted, notice, declare, cancel]

@[legal_model] def militaryMoveOutModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art11
     methods := [.literal]
     conclusion := "应征入伍公民凭入伍通知书申报迁出登记并注销户口，本条规定不发迁移证件。"
     scopeNote := "仅核对第 11 条迁出条件，不判断军人户口登记的其他特别规定。"
     externalFacts := ["被征集服现役、持有入伍通知书、申报迁出登记及注销户口。"] },
   militaryMoveOut⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem militaryMoveOut_iff (c n d k : FactStatus) :
    militaryMoveOut c n d k = .established ↔
      c = .established ∧ n = .established ∧ d = .established ∧ k = .established := by
  unfold militaryMoveOut
  simp [FactStatus.all_eq_established_iff]

/-! ## 第 13 条第 1 款：迁入时限、证件与缴销 -/

@[legal_source] def art13p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 13, "1"⟩
  quotation := "公民迁移，从到达迁入地的时候起，城市在三日以内，农村在十日以内，由本人或者户主持迁移证件向户口登记机关申报迁入登记，缴销迁移证件。"

/-- 城市三日、农村十日；ruralArea 为真表示农村。缺到达日或申报日保留未定。 -/
@[legal_model] def migrationWindow (ruralArea : Bool)
    (arrival declare : Option Nat) : FactStatus :=
  match arrival, declare with
  | some a, some d =>
      .ofBool (decide (a ≤ d ∧ d ≤ a + (if ruralArea then 10 else 3)))
  | _, _ => .undetermined

@[legal_model] def migrationTimingModel :
    LegalModel (Bool → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := art13p1
     methods := [.literal]
     conclusion := "城市在到达后三日内、农村在到达后十日内申报迁入；到达日与申报日均按自然日序号刻画。"
     scopeNote := "仅核对申报期限端点，不判断期间起算、顺延及本人或户主身份。"
     assumptions := ["到达日与申报日为自然数日序号，起止端点均计入。"]
     externalFacts := ["城市或农村类别、实际到达日与申报日。"] },
   migrationWindow⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem migrationWindow_iff (rural : Bool) (a d : Nat) :
    migrationWindow rural (some a) (some d) = .established ↔
      a ≤ d ∧ d ≤ a + (if rural then 10 else 3) := by
  simp only [migrationWindow]
  by_cases h : a ≤ d ∧ d ≤ a + (if rural then 10 else 3)
  · rw [decide_true_of _ h]
    simp [FactStatus.ofBool, h]
  · rw [decide_false_of _ h]
    simp [FactStatus.ofBool, h]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem migrationWindow_boundary :
    migrationWindow false (some 50) (some 53) = .established ∧
    migrationWindow false (some 50) (some 54) = .negated ∧
    migrationWindow true (some 50) (some 60) = .established ∧
    migrationWindow true (some 50) (some 61) = .negated := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem migrationWindow_unknown (rural : Bool) (a : Option Nat) :
    migrationWindow rural a none = .undetermined ∧
    migrationWindow rural none (some 1) = .undetermined := by
  cases a <;> simp [migrationWindow]

/-! ## 第 13 条第 2 款：无迁移证件的三类凭证与遗失路径 -/

@[legal_source] def art13p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 13, "2"⟩
  quotation := "没有迁移证件的公民，凭下列证件到迁入地的户口登记机关申报迁入登记："

@[legal_source] def art13p2_1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 13, "2.1"⟩
  quotation := "（一）复员、转业和退伍的军人，凭县、市兵役机关或者团以上军事机关发给的证件；"

@[legal_source] def art13p2_2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 13, "2.2"⟩
  quotation := "（二）从国外回来的华侨和留学生，凭中华人民共和国护照或者入境证件；"

@[legal_source] def art13p2_3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 13, "2.3"⟩
  quotation := "（三）被人民法院、人民检察院或者公安机关释放的人，凭释放机关发给的证件。"

@[legal_model] structure MoveInFacts where
  /-- 持有迁移证件，或已依本条例外补办规则取得补发/替代证件。 -/
  hasMigrationCertificate : FactStatus
  /-- 已按第 13 条第 1 款缴销迁移证件。 -/
  surrenderedCertificate : FactStatus
  /-- 第 13 条第 2 款第一类：复员、转业或退伍军人及兵役机关证件。 -/
  demobilizedOrRetired : FactStatus
  militaryCertificate : FactStatus
  /-- 第 13 条第 2 款第二类：回国华侨或留学生及护照/入境证件。 -/
  returningOverseasOrStudent : FactStatus
  entryDocument : FactStatus
  /-- 第 13 条第 2 款第三类：被法院、检察院或公安机关释放及释放证件。 -/
  releasedByAuthority : FactStatus
  releaseDocument : FactStatus
  /-- 本条例之外存在可适用的迁移证遗失补办或替代规则。 -/
  supplementaryReissueRule : FactStatus
  /-- 已依该外部规则取得补发或替代迁移证件。 -/
  reissuedCertificate : FactStatus

@[legal_model] def listedDocumentBasis (f : MoveInFacts) : FactStatus :=
  (f.demobilizedOrRetired.and f.militaryCertificate).or
    ((f.returningOverseasOrStudent.and f.entryDocument).or
      (f.releasedByAuthority.and f.releaseDocument))

/-- 仅依本条例第 13 条文义可申报迁入的凭证基础。 -/
@[legal_model] def documentRouteLiteral (f : MoveInFacts) : FactStatus :=
  f.hasMigrationCertificate.or (listedDocumentBasis f)

/-- 加入外部补办或替代规则后的凭证基础（待复核候选读法）。 -/
@[legal_model] def documentRouteWithReissue (f : MoveInFacts) : FactStatus :=
  (documentRouteLiteral f).or (f.supplementaryReissueRule.and f.reissuedCertificate)

/-- 第 13 条第 1 款持迁移证件者缴销证件的义务链；无迁移证件者不由此款要求缴销。 -/
@[legal_model] def surrenderChain (f : MoveInFacts) : FactStatus :=
  (f.hasMigrationCertificate.not).or f.surrenderedCertificate

@[legal_model] def moveInDocumentModel : LegalModel (MoveInFacts → FactStatus) :=
  ⟨{ source := art13p2
     methods := [.literal, .systematic]
     supporting := [⟨art13p1, .relatedProvision, "第 13 条第 1 款要求持迁移证件申报并缴销。"⟩,
       ⟨art13p2_1, .relatedProvision, "第一类无迁移证件人员的凭证。"⟩,
       ⟨art13p2_2, .relatedProvision, "第二类无迁移证件人员的凭证。"⟩,
       ⟨art13p2_3, .relatedProvision, "第三类无迁移证件人员的凭证。"⟩]
     conclusion := "有迁移证件者可持证申报；没有迁移证件者，条例仅列举三类特定人员凭所列证件申报。"
     scopeNote := "仅核对条例明文列举的凭证基础，不判断遗失证件补办或行政机关裁量。"
     externalFacts := ["是否持有迁移证件、三类特定身份及对应证件。"] },
   documentRouteLiteral⟩

@[legal_model] def reissueReadingModel : LegalModel (MoveInFacts → FactStatus) :=
  ⟨{ source := art13p2
     methods := [.systematic, .purposive]
     supporting := [⟨art13p1, .relatedProvision, "迁移证件申报与缴销的一般要求。"⟩]
     conclusion := "将本条例外补办或替代证件规则纳入凭证基础，使普通迁移人遗失证件后可凭补发证件申报；此读法并无本条例明文依据。"
     scopeNote := "仅为待复核候选解释，不进入现行规则集，不认定立法瑕疵或解释空白。"
     externalFacts := ["是否存在外部补办规则及是否已取得补发或替代证件。"] },
   documentRouteWithReissue⟩

@[legal_model] def surrenderModel : LegalModel (MoveInFacts → FactStatus) :=
  ⟨{ source := art13p1
     methods := [.literal]
     conclusion := "持迁移证件申报迁入的，应缴销迁移证件；没有迁移证件的按第 2 款申报，不产生缴销原证件问题。"
     scopeNote := "仅核对缴销义务触发，不判断缴销程序细节。"
     externalFacts := ["是否持有迁移证件及是否已缴销。"] },
   surrenderChain⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem documentRouteLiteral_iff (f : MoveInFacts) :
    documentRouteLiteral f = .established ↔
      f.hasMigrationCertificate = .established ∨
      (f.demobilizedOrRetired = .established ∧ f.militaryCertificate = .established) ∨
      (f.returningOverseasOrStudent = .established ∧ f.entryDocument = .established) ∨
      (f.releasedByAuthority = .established ∧ f.releaseDocument = .established) := by
  unfold documentRouteLiteral listedDocumentBasis
  simp only [or_est_iff, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem documentRouteWithReissue_iff (f : MoveInFacts) :
    documentRouteWithReissue f = .established ↔
      documentRouteLiteral f = .established ∨
      (f.supplementaryReissueRule = .established ∧ f.reissuedCertificate = .established) := by
  unfold documentRouteWithReissue
  simp only [or_est_iff, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem surrenderChain_iff (f : MoveInFacts) :
    surrenderChain f = .established ↔
      f.hasMigrationCertificate = .negated ∨ f.surrenderedCertificate = .established := by
  unfold surrenderChain
  rw [or_est_iff, not_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem missingDocument_blocks_literal (f : MoveInFacts)
    (hcert : f.hasMigrationCertificate = .negated)
    (hlisted : listedDocumentBasis f = .negated) :
    documentRouteLiteral f = .negated := by
  unfold documentRouteLiteral
  rw [hcert, hlisted]
  rfl

/-! 遗失迁移证并取得外部补发证件的合成样本。 -/

@[legal_auxiliary "合成对照样本，不是独立法律规则"]
def lostCertificateWitness : MoveInFacts :=
  { hasMigrationCertificate := .negated, surrenderedCertificate := .negated,
    demobilizedOrRetired := .negated, militaryCertificate := .negated,
    returningOverseasOrStudent := .negated, entryDocument := .negated,
    releasedByAuthority := .negated, releaseDocument := .negated,
    supplementaryReissueRule := .established, reissuedCertificate := .established }

/-- 严格按条例文义，无迁移证件且不属于三类列举人员时没有本条例内申报凭证基础。
防误报；不作为缺陷入库；待法学复核。 -/
theorem literal_text_no_route :
    documentRouteLiteral lostCertificateWitness = .negated := by
  decide

/-- 外部补办规则读法与严格文义读法对普通遗失证件者能否申报迁入给出相反结果。
防误报；不作为缺陷入库；待法学复核。 -/
theorem reissue_readings_disagree :
    DisagreeOn
      (fun f : MoveInFacts =>
        f.hasMigrationCertificate = .negated ∧
        listedDocumentBasis f = .negated ∧
        f.supplementaryReissueRule = .established ∧
        f.reissuedCertificate = .established)
      (fun f => documentRouteLiteral f = .established)
      (fun f => documentRouteWithReissue f = .established) := by
  refine ⟨lostCertificateWitness, ?_, Or.inr ⟨?_, ?_⟩⟩
  · simp [lostCertificateWitness, listedDocumentBasis, FactStatus.or, FactStatus.and]
  · simp [documentRouteWithReissue, documentRouteLiteral, listedDocumentBasis,
      lostCertificateWitness, FactStatus.or, FactStatus.and]
  · intro h
    simp [documentRouteLiteral, listedDocumentBasis, lostCertificateWitness,
      FactStatus.or, FactStatus.and] at h

/-! 并列候选解释：均标记为 `unverified`，仅作线索复核对照。 -/

/-- 严格文义候选：以第 13 条明列凭证为全部申报基础。 -/
@[legal_model] def literalCandidate : Interpretation.Candidate MoveInFacts where
  id := "household-13-literal-documents"
  provisionId := "cn_04_001#art13"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国户口登记条例第 13 条"
             effectiveDate := some 19580109
             scopeNote := "仅按条文列举判断迁入申报凭证基础。" }
  status := .unverified
  applies := fun f => f.hasMigrationCertificate = .negated
  holds := fun f => documentRouteLiteral f = .established

/-- 补办衔接候选：条例外补办或替代规则可补足凭证基础（待复核）。 -/
@[legal_model] def reissueCandidate : Interpretation.Candidate MoveInFacts where
  id := "household-13-supplementary-reissue"
  provisionId := "cn_04_001#art13"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "户口登记条例第 13 条迁移证遗失补办衔接假设"
             effectiveDate := some 19580109
             scopeNote := "以行政补办或替代规则补足条例未列的普通遗失情形，条文本身并无明文。" }
  status := .unverified
  applies := fun f => f.hasMigrationCertificate = .negated
  holds := fun f => documentRouteWithReissue f = .established

@[legal_model] def interpretationCandidates (_ : Unit) : List (Interpretation.Candidate MoveInFacts) :=
  [literalCandidate, reissueCandidate]

@[legal_model] def interpretationCandidatesModel :
    LegalModel (Unit → List (Interpretation.Candidate MoveInFacts)) :=
  ⟨{ source := art13p2
     methods := [.literal, .systematic]
     supporting := [⟨art13p1, .relatedProvision, "第 13 条第 1 款要求持迁移证件申报迁入。"⟩]
     conclusion := "就普通迁移人遗失迁移证后的申报路径并列严格文义与外部补办衔接两项待复核解释。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。"
     externalFacts := ["是否持有迁移证件、是否属于三类列举人员及外部补办规则是否存在。"] },
   interpretationCandidates⟩

/-- 两项候选均不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem readingCandidates_pending :
    (interpretationCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    literalCandidate.isCurrent = false ∧ reissueCandidate.isCurrent = false := by
  simp [interpretationCandidatesModel, interpretationCandidates, literalCandidate, reissueCandidate,
    Interpretation.Candidate.isCurrent, Interpretation.CandidateStatus.inCurrentRuleSet]

end CnLaw.Semantics.HouseholdRegistration
