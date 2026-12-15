import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-
# 中华人民共和国水土保持法：监测上报义务与法律责任衔接（第41、43、45、47、56、58条）

法源：中华人民共和国水土保持法（2010年12月25日修订，2011年3月1日起施行；全国骨架
law_id `cn_07_009`，`CnLawNational.S.Ecology.S009`）。公开官方来源：国家法律法规数据库
https://flk.npc.gov.cn/ ，核对日期 2026-12-15。

本模块依次核验：
- 第41条第1款：可能造成严重水土流失的大中型生产建设项目，生产建设单位应自行或委托有资质机构监测并定期上报当地水行政主管部门；
- 第41条第2款：从事水土保持监测活动应遵守国家有关技术标准、规范和规程，保证监测质量；
- 第43条：县级以上人民政府水行政主管部门的监督检查职责；
- 第45条第2款：被检查单位或个人配合检查、如实报告、提供资料，不得拒绝或阻碍；
- 第47条：主管部门及其工作人员未依法履职时对责任人员的处分；
- 第56条：造成水土流失不治理的责令限期治理与逾期代为治理、费用负担；
- 第58条：造成水土流失危害的民事责任、治安管理处罚与刑事责任。

共用口径：全部要件以三值 `FactStatus` 表示；未知事实保留待定。第41条第1款的对象条件
“可能造成严重水土流失的大中型生产建设项目”作为两个外部核定事实，不自行设置阈值。

未建模边界：任务提供的法源文本中第48至55、57条的具体列举及第53条各项未完整列出，
本模块不从未列明条文推断具体处罚清单；不判断“严重水土流失”“危害”等技术认定，
不判断其他法律、行政法规、地方性法规或规章是否另设监测上报处罚，不判断治理费用数额。
待法学复核：第41条监测上报义务在本法已建模责任条款内无直接行政罚则的衔接线索
（7857013425d7）。
-/
namespace CnLaw.Semantics.SoilWaterConservation
open CnLaw CnLaw.Organization

/-- 防误报；不作为缺陷入库；待法学复核。证明辅助：三值否定成立等价于原状态为否定。 -/
@[legal_auxiliary "三值 FactStatus 的通用逻辑恒等式，不承载具体法律判断"]
theorem not_eq_established_iff (a : FactStatus) :
    FactStatus.not a = .established ↔ a = .negated := by
  cases a <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。证明辅助：三值析取成立等价于任一析取项成立。 -/
@[legal_auxiliary "三值 FactStatus 的通用逻辑恒等式，不承载具体法律判断"]
theorem or_eq_established_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。证明辅助：三值合取否定成立等价于任一合取项否定。 -/
@[legal_auxiliary "三值 FactStatus 的通用逻辑恒等式，不承载具体法律判断"]
theorem and_eq_negated_iff (a b : FactStatus) :
    FactStatus.and a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_source] def art41p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_009", "2011-03-01", 41, "1"⟩
  quotation := "对可能造成严重水土流失的大中型生产建设项目，生产建设单位应当自行或者委托具备水土保持监测资质的机构，对生产建设活动造成的水土流失进行监测，并将监测情况定期上报当地水行政主管部门。"

@[legal_source] def art41p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_009", "2011-03-01", 41, "2"⟩
  quotation := "从事水土保持监测活动应当遵守国家有关技术标准、规范和规程，保证监测质量。"

@[legal_source] def art43 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_009", "2011-03-01", 43, "1"⟩
  quotation := "县级以上人民政府水行政主管部门负责对水土保持情况进行监督检查。"

@[legal_source] def art45p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_009", "2011-03-01", 45, "2"⟩
  quotation := "被检查单位或者个人对水土保持监督检查工作应当给予配合，如实报告情况，提供有关文件、证照、资料；不得拒绝或者阻碍水政监督检查人员依法执行公务。"

@[legal_source] def art47 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_009", "2011-03-01", 47, "1"⟩
  quotation := "水行政主管部门或者其他依照本法规定行使监督管理权的部门，不依法作出行政许可决定或者办理批准文件的，发现违法行为或者接到对违法行为的举报不予查处的，或者有其他未依照本法规定履行职责的行为的，对直接负责的主管人员和其他直接责任人员依法给予处分。"

@[legal_source] def art56 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_009", "2011-03-01", 56, "1"⟩
  quotation := "违反本法规定，开办生产建设项目或者从事其他生产建设活动造成水土流失，不进行治理的，由县级以上人民政府水行政主管部门责令限期治理；逾期仍不治理的，县级以上人民政府水行政主管部门可以指定有治理能力的单位代为治理，所需费用由违法行为人承担。"

@[legal_source] def art58 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_009", "2011-03-01", 58, "1"⟩
  quotation := "违反本法规定，造成水土流失危害的，依法承担民事责任；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

/-- 统一事实输入：项目对象、监测/上报、检查配合、机关人员、危害与责任事实均外部核定。 -/
@[legal_model] structure MonitoringCase where
  largeMediumProject : FactStatus
  likelySeriousErosion : FactStatus
  selfMonitored : FactStatus
  entrustedQualified : FactStatus
  periodicReport : FactStatus
  monitoringActivity : FactStatus
  compliesTechnicalStandards : FactStatus
  inspected : FactStatus
  cooperatedInspection : FactStatus
  truthfulReport : FactStatus
  providedDocuments : FactStatus
  agencyStaff : FactStatus
  agencyStaffFailsDuty : FactStatus
  violatesLaw : FactStatus
  erosionHarmCaused : FactStatus
  treatedErosion : FactStatus
  treatmentDeadlineExpired : FactStatus
  publicSecurityViolation : FactStatus
  crimeCommitted : FactStatus

/-! ## 第41条第1款：监测与定期上报义务 -/

@[legal_model] structure MonitoringOutcome where
  dutyActive : FactStatus
  monitoringRouteSatisfied : FactStatus
  monitoringBreach : FactStatus
  reportBreach : FactStatus
  art41Breach : FactStatus

@[legal_model] def art41Monitoring (c : MonitoringCase) : MonitoringOutcome :=
  let duty := FactStatus.and c.largeMediumProject c.likelySeriousErosion
  let route := FactStatus.or c.selfMonitored c.entrustedQualified
  let monitoringBreach := FactStatus.and duty (FactStatus.not route)
  let reportBreach := FactStatus.and duty (FactStatus.not c.periodicReport)
  { dutyActive := duty
    monitoringRouteSatisfied := route
    monitoringBreach := monitoringBreach
    reportBreach := reportBreach
    art41Breach := FactStatus.or monitoringBreach reportBreach }

@[legal_model] def art41Binding : LegalModel (MonitoringCase → MonitoringOutcome) :=
  ⟨{ source := art41p1, methods := [.literal]
     conclusion := "可能造成严重水土流失的大中型生产建设项目触发监测与定期上报义务；监测可自行实施或委托具备资质的机构，上报对象为当地水行政主管部门。"
     scopeNote := "只判断第41条第1款义务与违反状态，不判断机构资质实体条件、监测技术方案或上报期限，不直接设定行政处罚。"
     externalFacts := ["项目是否大中型、是否可能造成严重水土流失、是否自行或委托有资质机构监测、是否定期上报。"] },
   art41Monitoring⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art41Breach_iff (c : MonitoringCase) :
    (art41Monitoring c).art41Breach = .established ↔
      (c.largeMediumProject = .established ∧ c.likelySeriousErosion = .established ∧
        c.selfMonitored = .negated ∧ c.entrustedQualified = .negated) ∨
      (c.largeMediumProject = .established ∧ c.likelySeriousErosion = .established ∧
        c.periodicReport = .negated) := by
  unfold art41Monitoring
  simp [FactStatus.and_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, or_eq_established_iff, and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。
监测与上报义务仅在对象条件成立时触发；任一合法监测路径满足即无监测违反。 -/
theorem art41_duty_boundaries (c : MonitoringCase) :
    ((art41Monitoring c).dutyActive = .established ↔
      c.largeMediumProject = .established ∧ c.likelySeriousErosion = .established) ∧
    ((art41Monitoring c).monitoringBreach = .established ↔
      c.largeMediumProject = .established ∧ c.likelySeriousErosion = .established ∧
        c.selfMonitored = .negated ∧ c.entrustedQualified = .negated) := by
  unfold art41Monitoring
  simp [FactStatus.and_eq_established_iff, FactStatus.or_eq_negated_iff,
    not_eq_established_iff, and_assoc]

/-! ## 第41条第2款：监测技术标准与质量 -/

@[legal_model] structure MonitoringQualityOutcome where
  standardsDutyActive : FactStatus
  qualityBreach : FactStatus

@[legal_model] def art41Quality (c : MonitoringCase) : MonitoringQualityOutcome :=
  { standardsDutyActive := c.monitoringActivity
    qualityBreach :=
      FactStatus.and c.monitoringActivity (FactStatus.not c.compliesTechnicalStandards) }

@[legal_model] def art41QualityBinding : LegalModel (MonitoringCase → MonitoringQualityOutcome) :=
  ⟨{ source := art41p2, methods := [.literal]
     conclusion := "凡从事水土保持监测活动均应遵守国家有关技术标准、规范和规程并保证监测质量。"
     scopeNote := "只判断技术标准遵守义务与违反状态，不判断具体标准内容、监测资质或数据真伪。"
     externalFacts := ["是否从事水土保持监测活动、是否符合国家有关技术标准规范和规程。"] },
   art41Quality⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art41Quality_iff (c : MonitoringCase) :
    (art41Quality c).qualityBreach = .established ↔
      c.monitoringActivity = .established ∧
        c.compliesTechnicalStandards = .negated := by
  unfold art41Quality
  simp [FactStatus.and_eq_established_iff, not_eq_established_iff]

/-! ## 第43条：监督检查主体 -/

@[legal_model] structure SupervisionCase where
  countyOrHigherWaterDept : FactStatus

@[legal_model] def supervisionAuthority (c : SupervisionCase) : FactStatus :=
  c.countyOrHigherWaterDept

@[legal_model] def supervisionAuthorityBinding : LegalModel (SupervisionCase → FactStatus) :=
  ⟨{ source := art43, methods := [.literal]
     conclusion := "县级以上人民政府水行政主管部门负责水土保持监督检查。"
     scopeNote := "只判断监督检查主体范围，不推出检查处罚权限或自动处罚后果。"
     externalFacts := ["具体机关是否县级以上人民政府水行政主管部门。"] },
   supervisionAuthority⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem supervisionAuthority_iff (c : SupervisionCase) :
    supervisionAuthority c = .established ↔
      c.countyOrHigherWaterDept = .established := by
  rfl

/-! ## 第45条第2款：配合监督检查义务 -/

@[legal_model] def inspectionCooperationBreach (c : MonitoringCase) : FactStatus :=
  let failure := FactStatus.or
    (FactStatus.not c.cooperatedInspection)
    (FactStatus.or (FactStatus.not c.truthfulReport) (FactStatus.not c.providedDocuments))
  FactStatus.and c.inspected failure

@[legal_model] def inspectionCooperationBinding : LegalModel (MonitoringCase → FactStatus) :=
  ⟨{ source := art45p2, methods := [.literal]
     conclusion := "被检查单位或个人应配合检查、如实报告、提供文件证照资料，不得拒绝或阻碍依法执行公务。"
     scopeNote := "只判断第45条第2款配合义务违反状态，不直接把该违反等同于第41条监测上报违反。"
     externalFacts := ["是否受到监督检查、是否配合、是否如实报告及提供资料。"] },
   inspectionCooperationBreach⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem inspectionCooperation_iff (c : MonitoringCase) :
    inspectionCooperationBreach c = .established ↔
      c.inspected = .established ∧
        (c.cooperatedInspection = .negated ∨ c.truthfulReport = .negated ∨
          c.providedDocuments = .negated) := by
  unfold inspectionCooperationBreach
  simp [FactStatus.and_eq_established_iff, or_eq_established_iff,
    not_eq_established_iff]

/-! ## 第47条：主管部门工作人员未履职的处分 -/

@[legal_model] def staffDisciplineDue (c : MonitoringCase) : FactStatus :=
  FactStatus.and c.agencyStaff c.agencyStaffFailsDuty

@[legal_model] def staffDisciplineBinding : LegalModel (MonitoringCase → FactStatus) :=
  ⟨{ source := art47, methods := [.literal]
     conclusion := "水行政主管部门或其他行使监督管理权部门未依法履职的，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "处分对象限于机关责任人员，不及于生产建设单位或普通被检查人。"
     externalFacts := ["主体是否为法定主管部门工作人员、是否存在未依法履职行为。"] },
   staffDisciplineDue⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem staffDiscipline_iff (c : MonitoringCase) :
    staffDisciplineDue c = .established ↔
      c.agencyStaff = .established ∧ c.agencyStaffFailsDuty = .established := by
  unfold staffDisciplineDue
  exact FactStatus.and_eq_established_iff c.agencyStaff c.agencyStaffFailsDuty

/-! ## 第56条：造成水土流失不治理的责令与代为治理 -/

@[legal_model] structure Art56Outcome where
  orderRemediationDue : FactStatus
  substitutePerformanceDue : FactStatus
  violatorBearsCost : FactStatus

@[legal_model] def art56Remedy (c : MonitoringCase) : Art56Outcome :=
  let orderDue := FactStatus.and c.erosionHarmCaused (FactStatus.not c.treatedErosion)
  let substituteDue := FactStatus.and
    (FactStatus.and orderDue c.treatmentDeadlineExpired)
    (FactStatus.not c.treatedErosion)
  { orderRemediationDue := orderDue
    substitutePerformanceDue := substituteDue
    violatorBearsCost := substituteDue }

@[legal_model] def art56Binding : LegalModel (MonitoringCase → Art56Outcome) :=
  ⟨{ source := art56, methods := [.literal]
     conclusion := "造成水土流失而不治理的，由县级以上水行政主管部门责令限期治理；逾期仍不治理可指定有治理能力单位代为治理，费用由违法行为人承担。"
     scopeNote := "只判断责令与代为治理触发状态，不判断治理标准、费用数额或具体治理单位。"
     externalFacts := ["是否造成水土流失、是否治理、限期是否届满、是否仍不治理。"] },
   art56Remedy⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art56_order_iff (c : MonitoringCase) :
    (art56Remedy c).orderRemediationDue = .established ↔
      c.erosionHarmCaused = .established ∧ c.treatedErosion = .negated := by
  unfold art56Remedy
  simp [FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
代为治理须在责令后逾期仍不治理时成立，且费用由违法行为人承担。 -/
theorem art56_substitute_iff (c : MonitoringCase) :
    (art56Remedy c).substitutePerformanceDue = .established ↔
      c.erosionHarmCaused = .established ∧ c.treatmentDeadlineExpired = .established ∧
        c.treatedErosion = .negated := by
  unfold art56Remedy
  simp [FactStatus.and_eq_established_iff, not_eq_established_iff, and_assoc]

/-! ## 第58条：危害后果的民事、治安与刑事责任 -/

@[legal_model] structure Art58Outcome where
  civilLiabilityDue : FactStatus
  publicSecuritySanctionDue : FactStatus
  criminalLiabilityDue : FactStatus

@[legal_model] def art58Liability (c : MonitoringCase) : Art58Outcome :=
  let harm := FactStatus.and c.violatesLaw c.erosionHarmCaused
  { civilLiabilityDue := harm
    publicSecuritySanctionDue := FactStatus.and harm c.publicSecurityViolation
    criminalLiabilityDue := FactStatus.and harm c.crimeCommitted }

@[legal_model] def art58Binding : LegalModel (MonitoringCase → Art58Outcome) :=
  ⟨{ source := art58, methods := [.literal]
     conclusion := "违反本法规定造成水土流失危害的承担民事责任；构成治安违法或犯罪的分别由公安机关处罚或追究刑事责任。"
     scopeNote := "只判断三类责任触发状态，不判断治安违法、犯罪构成或损害赔偿责任范围。"
     externalFacts := ["是否违反本法、是否造成水土流失危害、是否构成治安违法或犯罪。"] },
   art58Liability⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art58_civil_iff (c : MonitoringCase) :
    (art58Liability c).civilLiabilityDue = .established ↔
      c.violatesLaw = .established ∧ c.erosionHarmCaused = .established := by
  unfold art58Liability
  exact FactStatus.and_eq_established_iff c.violatesLaw c.erosionHarmCaused

/-! ## 第41条监测上报违反与已建模责任条款的衔接 -/

/-- 衔接标记：第41条监测或上报义务违反成立，但第47条机关人员处分与第56条责令治理
均未触发。该标记不是缺陷定性，仅表示在本模块已建模责任条款内无直接行政后果。 -/
@[legal_model] def art41AdministrativeGap (c : MonitoringCase) : FactStatus :=
  FactStatus.and (art41Monitoring c).art41Breach
    (FactStatus.and (FactStatus.not (staffDisciplineDue c))
      (FactStatus.not (art56Remedy c).orderRemediationDue))

@[legal_model] def art41AdministrativeGapBinding :
    LegalModel (MonitoringCase → FactStatus) :=
  ⟨{ source := art41p1, methods := [.literal, .systematic]
     supporting :=
       [⟨art41p2, .relatedProvision, "第41条第2款另设监测技术与质量义务，本身未附行政罚则。"⟩,
        ⟨art43, .relatedProvision, "第43条仅规定监督检查主体。"⟩,
        ⟨art45p2, .relatedProvision, "第45条第2款配合义务以受到监督检查为前提，与第41条监测上报义务不同。"⟩,
        ⟨art47, .relatedProvision, "第47条处分对象限于主管部门责任人员。"⟩,
        ⟨art56, .relatedProvision, "第56条责令治理以造成水土流失且不治理为要件。"⟩,
        ⟨art58, .relatedProvision, "第58条民事责任或其他责任以防碍及危害、治安违法或犯罪为前提。"⟩]
     conclusion := "第41条设定监测与定期上报义务；在本模块已建模的第43、45、47、56、58条中，单纯不监测或不上报本身不触发直接行政罚则，而第47、56、58条分别另有主体、危害或违法要件。"
     scopeNote := "仅判断本模块已建模条款的衔接状态，不宣称本法全部责任条款或配套法规均无处罚规定，不作立法缺陷、解释空白或有意留白定性。"
     externalFacts := ["是否存在其他未建模处罚条款、配套法规、地方性法规或规章，均待核实。"] },
   art41AdministrativeGap⟩

/-- 防误报；不作为缺陷入库；待法学复核。
单纯未监测、未上报且无危害、非机关人员、未受检查时，衔接标记成立，且第47、56、58条后果均不触发。 -/
theorem art41_gap_without_harm (c : MonitoringCase)
    (hLarge : c.largeMediumProject = .established)
    (hSerious : c.likelySeriousErosion = .established)
    (hNoSelf : c.selfMonitored = .negated)
    (hNoEntrust : c.entrustedQualified = .negated)
    (hNoStaff : c.agencyStaff = .negated)
    (hNoHarm : c.erosionHarmCaused = .negated) :
    (art41Monitoring c).art41Breach = .established ∧
      staffDisciplineDue c = .negated ∧
      (art56Remedy c).orderRemediationDue = .negated ∧
      (art58Liability c).civilLiabilityDue = .negated ∧
      art41AdministrativeGap c = .established := by
  have hBreach : (art41Monitoring c).art41Breach = .established :=
    (art41Breach_iff c).mpr (Or.inl ⟨hLarge, hSerious, hNoSelf, hNoEntrust⟩)
  have hStaff : staffDisciplineDue c = .negated := by
    unfold staffDisciplineDue
    simp [hNoStaff, FactStatus.and]
  have hOrder : (art56Remedy c).orderRemediationDue = .negated := by
    unfold art56Remedy
    simp [hNoHarm, FactStatus.and, FactStatus.not]
  have hCivil : (art58Liability c).civilLiabilityDue = .negated := by
    unfold art58Liability
    rw [hNoHarm]
    exact (and_eq_negated_iff c.violatesLaw .negated).mpr (Or.inr rfl)
  refine ⟨hBreach, hStaff, hOrder, hCivil, ?_⟩
  unfold art41AdministrativeGap
  rw [hBreach, hStaff, hOrder]
  rfl

/-- 防误报；不作为缺陷入库；待法学复核。
若生产建设活动造成水土流失且不治理，第56条责令治理触发，衔接标记不再成立。 -/
theorem harm_triggers_art56 (c : MonitoringCase)
    (hHarm : c.erosionHarmCaused = .established)
    (hNotTreated : c.treatedErosion = .negated) :
    (art56Remedy c).orderRemediationDue = .established :=
  (art56_order_iff c).mpr ⟨hHarm, hNotTreated⟩

/-- 防误报；不作为缺陷入库；待法学复核。
合成回归：改变项目条件、监测路径、上报、危害与机关人员身份，核对义务与各责任触发。 -/
theorem monitoringExamples :
    let base : MonitoringCase :=
      ⟨.established, .established, .negated, .negated, .negated, .established, .negated,
        .established, .negated, .negated, .negated, .negated, .negated, .negated,
        .negated, .negated, .negated, .negated, .negated⟩
    (art41Monitoring base).art41Breach = .established ∧
    (art41Monitoring { base with selfMonitored := .established, periodicReport := .established }).art41Breach = .negated ∧
    (art41Monitoring { base with entrustedQualified := .established, periodicReport := .established }).art41Breach = .negated ∧
    (art41Monitoring { base with periodicReport := .established }).art41Breach = .established ∧
    (art41Monitoring { base with likelySeriousErosion := .negated }).art41Breach = .negated ∧
    (art41Quality base).qualityBreach = .established ∧
    inspectionCooperationBreach base = .established ∧
    staffDisciplineDue base = .negated ∧
    (art56Remedy base).orderRemediationDue = .negated ∧
    art41AdministrativeGap base = .established := by
  decide

/-! ## 候选解释登记：全部 unverified，不进入现行规则集 -/

@[legal_model] def literalNoSanctionCandidate : Interpretation.Candidate MonitoringCase :=
  { id := "soil-water-art41-literal-gap"
    provisionId := "cn_07_009:2011-03-01:41.1"
    methods := [.literal, .systematic]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国水土保持法第41、43、45、47、56、58条文义与体系"
               effectiveDate := some 20110301
               scopeNote := "仅检验本模块已建模责任条款，不排除未建模条文或配套规范。" }
    status := .unverified
    applies := fun c => (art41Monitoring c).art41Breach = .established ∧
      c.erosionHarmCaused = .negated ∧ c.agencyStaff = .negated
    holds := fun c => art41AdministrativeGap c = .established }

@[legal_model] def companionPenaltySoilCandidate : Interpretation.Candidate MonitoringCase :=
  { id := "soil-water-art41-companion-penalty"
    provisionId := "cn_07_009:2011-03-01:41.1"
    methods := [.systematic]
    basis := { kind := .adminRegulation
               sourceTitle := "待检索核实的水土保持配套法规、规章或地方性法规"
               scopeNote := "尚未核实具体条文，不得据此宣称已有处罚依据。" }
    status := .unverified
    applies := fun c => (art41Monitoring c).art41Breach = .established ∧
      c.erosionHarmCaused = .negated ∧ c.agencyStaff = .negated
    holds := fun c => art41AdministrativeGap c = .negated }

@[legal_model] def soilWaterCandidates :
    List (Interpretation.Candidate MonitoringCase) :=
  [literalNoSanctionCandidate, companionPenaltySoilCandidate]

@[legal_model] def soilWaterCandidateBinding :
    LegalModel (Unit → List (Interpretation.Candidate MonitoringCase)) :=
  ⟨{ source := art41p1, methods := [.literal, .systematic]
     supporting :=
       [⟨art43, .relatedProvision, "监督检查主体规定本身不含处罚后果。"⟩,
        ⟨art45p2, .relatedProvision, "配合检查义务与被检查人监测上报义务不同。"⟩,
        ⟨art47, .relatedProvision, "处分对象限于机关责任人员。"⟩,
        ⟨art56, .relatedProvision, "责令治理以水土流失且不治理为要件。"⟩,
        ⟨art58, .relatedProvision, "其他责任以防碍及危害、治安违法或犯罪为前提。"⟩]
     conclusion := "第41条监测上报义务在本法已建模责任条款内缺少直接行政罚则，需并列考虑其他配套规范是否补充；不擅自定性。"
     scopeNote := "候选解释全部 unverified，不进入现行规则集，不作为缺陷入库。"
     externalFacts := ["其他法律、行政法规、地方性法规、规章及执法实践，均未在本模块内核定。"] },
   fun _ => soilWaterCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。
两项候选解释均未进入现行规则集。 -/
theorem soilWaterCandidates_unverified :
    soilWaterCandidates.all (fun cand => cand.isCurrent = false) = true := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
两项候选解释对单纯第41条违反且无危害情形给出相反的衔接判断。 -/
theorem soilWaterCandidates_disagree :
    Interpretation.DisagreeOn
      (fun c : MonitoringCase => (art41Monitoring c).art41Breach = .established ∧
        c.erosionHarmCaused = .negated ∧ c.agencyStaff = .negated)
      literalNoSanctionCandidate.holds companionPenaltySoilCandidate.holds := by
  refine ⟨⟨.established, .established, .negated, .negated, .negated, .established, .negated,
      .established, .negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated⟩, ?_, ?_⟩
  · decide
  · left
    constructor
    · simp only [literalNoSanctionCandidate, art41AdministrativeGap, art41Monitoring,
        staffDisciplineDue, art56Remedy]
      decide
    · simp only [companionPenaltySoilCandidate, art41AdministrativeGap, art41Monitoring,
        staffDisciplineDue, art56Remedy]
      decide

end CnLaw.Semantics.SoilWaterConservation
