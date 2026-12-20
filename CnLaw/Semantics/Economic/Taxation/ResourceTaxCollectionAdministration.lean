import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国资源税法》第9条至第12条 · 征收管理与纳税程序

2019-08-26 第十三届全国人民代表大会常务委员会第十二次会议通过，
自 2020-09-01 起施行，全法共 17 条。本专题只核第9—12条
（征收管理主体与部门配合、纳税义务发生时间、纳税地点、申报缴纳期限）；
第1—8条（纳税人、税目税率、计征方式、免减征，已由在审 PR #2630 与已合并 #2589 覆盖）、
第13—17条（法律责任、水资源税试点、中外合作开采、术语定义、施行废止）不在本专题范围。

原文逐字核对国家税务总局政策法规库（fgk.chinatax.gov.cn，文号 c5193040）、
内蒙古自治区税务局与上海市税务局现行全文，并与仓库固定逐条规范层镜像
CnLawNational.N.Economic.S056 / CnLawNational.S.Economic.S056（s_9—s_12 对应 i_16—i_21）
双向一致。镜像锚点 lexifina/china-law@8cfb75cfc5，施行日期 2020-09-01。
《资源税法》施行以来未修正，第9—12条无条号位移，无旧版条号陷阱。

三层查重：远程登记分片 cn_05_056 仅第4、5、6、7、8、16 条已登记；在审 feat PR #2630
覆盖第3—6、8、16 条（计征、免减征门控与定义阈值），已合并 #2589 覆盖第5、6、8 条
（自用例外、衰竭期界限、天然气减征与核算限制），均不触及第9—12条；
全量 PR 标题检索「资源税／纳税义务发生时间／水资源税」无本区间专题，
工作区无同名结论。本区间为未登记空白，按同法不同条款可并存先例独立建模。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第9条「资源税由税务机关依照本法和《税收征收管理法》的规定征收管理」为征收主体
   与转致适用（依本法和征管法），按主体相对性分列于部门配合义务；
   「税务机关与自然资源等相关部门应当建立工作配合机制」为羁束义务（应当），
   采恒等映射（义务触发成立 → established），不误用 .not 倒置为「无配合事实反而义务成立」。
2. 第10条两类纳税义务发生时间按交易类型分列（术语相对性）：销售应税产品为
   「收讫销售款或者取得索取销售款凭据的当日」（收讫款项与取得凭据两事实择一，
   established 主导 or，均否定则未锚定，任一未核定保持未定）；自用应税产品为
   「移送应税产品的当日」（恒等映射）。两类时点不归并为单一共享谓词，不臆断具体日历日。
3. 第11条纳税地点「开采地或者生产地」为择一（established 主导 or），
   两地事实均否定则地点未锚定，任一未核定保持未定；不建有限枚举规避检查。
4. 第12条申报层次分列：按月或按季申报与「不能按固定期限计算缴纳的，可以按次申报缴纳」
   是两类申报方式（前者法定档次择一、后者为裁量许可「可以」，恒等映射不编码为羁束义务）；
   第二款两类期限（月/季档次自期满十五日内、按次自纳税义务发生之日起十五日内）
   按起算锚点分列建模，均为羁束义务（应当），「十五日内」为外部期间参数不臆算自然日/工作日。
5. 范围外条款、外部核定事实（具体日历日期、期间性质、开采地/生产地实际归属、
   部门配合机制是否已实际建立）一律保持未定（undetermined），不编码为禁止或许可否定。

事实一律按 Organization.FactStatus 强克莱尼三值语义：negated 主导 and、
established 主导 or、not 保持 undetermined。「应当」（羁束义务）与「可以」（裁量许可）
分列，不得互相替换。版权防火墙：只引法定原文，不复制受版权保护的释义与评注。
-/

namespace CnLaw.Semantics.Economic.Taxation.ResourceTaxCollectionAdministration
open CnLaw CnLaw.Organization

-- ==================== 第9条 征收管理与部门配合 ====================

/-- 第9条第一款：资源税由税务机关依照本法和税收征收管理法征收管理。 -/
@[legal_source] def srcArt9p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2020-09-01", 9, "1"⟩
  quotation := "资源税由税务机关依照本法和《中华人民共和国税收征收管理法》的规定征收管理。"

/-- 第9条第二款：税务机关与自然资源等相关部门应当建立工作配合机制。 -/
@[legal_source] def srcArt9p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2020-09-01", 9, "2"⟩
  quotation := "税务机关与自然资源等相关部门应当建立工作配合机制，加强资源税征收管理。"

/-- 征收管理主体是否依法成立：以税务机关依法征收管理为触发（恒等映射，
    依本法和征管法为转致适用，不臆造征管法具体条款内容）。 -/
@[legal_model] def taxAuthorityCollection : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt9p1
     methods := [.literal, .systematic]
     conclusion := "资源税由税务机关依照本法和《税收征收管理法》的规定征收管理。"
     scopeNote := "输入 authorized 表示税务机关依法征收管理资源税的事实是否成立。established 表示征收管理主体与转致依据已锚定；negated 表示非征收管理事项、本项不适用；undetermined 表示授权事实未核定。征管法具体内容为外部核定，不臆造。" },
   fun authorized => authorized⟩

theorem taxAuthorityCollection_established_iff (a : FactStatus) :
    taxAuthorityCollection.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem taxAuthorityCollection_negated_stays :
    taxAuthorityCollection.expected .negated = .negated := by decide

theorem taxAuthorityCollection_undetermined_stays :
    taxAuthorityCollection.expected .undetermined = .undetermined := by decide

/-- 部门配合义务是否成立：「应当建立工作配合机制」为羁束义务，
    以义务触发事实成立为触发（恒等映射，不倒置）。 -/
@[legal_model] def departmentCooperationDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt9p2
     methods := [.literal]
     conclusion := "税务机关与自然资源等相关部门应当建立工作配合机制，加强资源税征收管理。"
     scopeNote := "输入 dutyTriggered 表示建立工作配合机制的羁束义务是否触发。established 表示义务成立；negated 表示本情形无此项义务；undetermined 表示义务是否触发未核定。义务主体为税务机关与自然资源等相关部门（术语相对性，不与其他法律的部门配合义务归并）。" },
   fun dutyTriggered => dutyTriggered⟩

theorem departmentCooperationDuty_established_iff (a : FactStatus) :
    departmentCooperationDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem departmentCooperationDuty_negated_stays :
    departmentCooperationDuty.expected .negated = .negated := by decide

theorem departmentCooperationDuty_undetermined_stays :
    departmentCooperationDuty.expected .undetermined = .undetermined := by decide

-- ==================== 第10条 纳税义务发生时间 ====================

/-- 第10条：销售应税产品收讫款项/取得凭据当日，自用移送当日。 -/
@[legal_source] def srcArt10 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2020-09-01", 10, "1"⟩
  quotation := "纳税人销售应税产品，纳税义务发生时间为收讫销售款或者取得索取销售款凭据的当日；自用应税产品的，纳税义务发生时间为移送应税产品的当日。"

/-- 销售应税产品纳税义务时点是否锚定：收讫销售款与取得索取凭据两事实择一
    （established 主导 or），均否定则未锚定，任一未核定保持未定。 -/
@[legal_model] def saleOccurrenceTiming : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt10
     methods := [.literal, .systematic]
     conclusion := "销售应税产品的纳税义务发生时间为收讫销售款或者取得索取销售款凭据的当日。"
     scopeNote := "输入 paymentReceived 表示是否收讫销售款，claimVoucherObtained 表示是否取得索取销售款凭据。两者择一即纳税义务时点已锚定（established 主导 or）；均否定时未锚定；任一未核定且无 established 时保持未定。与自用应税产品时点按交易类型分列，不臆断具体日历日期。" },
   fun paymentReceived claimVoucherObtained => paymentReceived.or claimVoucherObtained⟩

theorem saleOccurrenceTiming_established_if_either (p c : FactStatus) :
    saleOccurrenceTiming.expected p c = .established ↔ p = .established ∨ c = .established := by
  cases p <;> cases c <;> decide

theorem saleOccurrenceTiming_negated_only_both (p c : FactStatus) :
    saleOccurrenceTiming.expected p c = .negated ↔ p = .negated ∧ c = .negated := by
  cases p <;> cases c <;> decide

theorem saleOccurrenceTiming_undetermined_if_any (p c : FactStatus) :
    saleOccurrenceTiming.expected p c = .undetermined ↔
      (p = .undetermined ∨ c = .undetermined) ∧ p ≠ .established ∧ c ≠ .established := by
  cases p <;> cases c <;> decide

/-- 自用应税产品纳税义务时点是否锚定：以移送应税产品为触发（恒等映射）。 -/
@[legal_model] def selfUseOccurrenceTiming : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt10
     methods := [.literal]
     conclusion := "自用应税产品的纳税义务发生时间为移送应税产品的当日。"
     scopeNote := "输入 transferred 表示应税产品是否移送自用。established 表示移送时点已锚定；negated 表示非自用情形、本项不适用；undetermined 表示移送事实未核定。与销售时点按交易类型分列（术语相对性）。" },
   fun transferred => transferred⟩

theorem selfUseOccurrenceTiming_established_iff (a : FactStatus) :
    selfUseOccurrenceTiming.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem selfUseOccurrenceTiming_negated_stays :
    selfUseOccurrenceTiming.expected .negated = .negated := by decide

theorem selfUseOccurrenceTiming_undetermined_stays :
    selfUseOccurrenceTiming.expected .undetermined = .undetermined := by decide

-- ==================== 第11条 纳税地点 ====================

/-- 第11条：向应税产品开采地或者生产地的税务机关申报缴纳。 -/
@[legal_source] def srcArt11 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2020-09-01", 11, "1"⟩
  quotation := "纳税人应当向应税产品开采地或者生产地的税务机关申报缴纳资源税。"

/-- 纳税地点是否锚定：开采地与生产地择一（established 主导 or），
    两地均否定则地点未锚定，任一未核定且无 established 时保持未定。 -/
@[legal_model] def filingPlace : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt11
     methods := [.literal, .systematic]
     conclusion := "纳税人应当向应税产品开采地或者生产地的税务机关申报缴纳资源税。"
     scopeNote := "输入 miningPlace 表示开采地是否确定，productionPlace 表示生产地是否确定。两者择一即纳税地点已锚定；均否定时未锚定；任一未核定且无 established 时保持未定。两地系择一而非并列义务，不建有限枚举规避检查；实际所属税务机关由外部核定。" },
   fun miningPlace productionPlace => miningPlace.or productionPlace⟩

theorem filingPlace_established_if_either (m p : FactStatus) :
    filingPlace.expected m p = .established ↔ m = .established ∨ p = .established := by
  cases m <;> cases p <;> decide

theorem filingPlace_negated_only_both (m p : FactStatus) :
    filingPlace.expected m p = .negated ↔ m = .negated ∧ p = .negated := by
  cases m <;> cases p <;> decide

theorem filingPlace_undetermined_if_any (m p : FactStatus) :
    filingPlace.expected m p = .undetermined ↔
      (m = .undetermined ∨ p = .undetermined) ∧ m ≠ .established ∧ p ≠ .established := by
  cases m <;> cases p <;> decide

-- ==================== 第12条 申报缴纳期限 ====================

/-- 第12条第一款：按月或者按季申报；不能按固定期限计算的可按次申报。 -/
@[legal_source] def srcArt12p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2020-09-01", 12, "1"⟩
  quotation := "资源税按月或者按季申报缴纳；不能按固定期限计算缴纳的，可以按次申报缴纳。"

/-- 第12条第二款：月/季档次期满十五日内、按次自义务发生之日起十五日内申报缴纳。 -/
@[legal_source] def srcArt12p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2020-09-01", 12, "2"⟩
  quotation := "纳税人按月或者按季申报缴纳的，应当自月度或者季度终了之日起十五日内，向税务机关办理纳税申报并缴纳税款；按次申报缴纳的，应当自纳税义务发生之日起十五日内，向税务机关办理纳税申报并缴纳税款。"

/-- 按月或按季申报档次是否锚定：月与季两档次择一（established 主导 or）。 -/
@[legal_model] def periodicFilingChoice : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt12p1
     methods := [.literal, .systematic]
     conclusion := "资源税按月或者按季申报缴纳。"
     scopeNote := "输入 monthly 表示是否按月申报，quarterly 表示是否按季申报。两者择一即申报档次已锚定；均否定时未锚定；任一未核定且无 established 时保持未定。具体适用档次由主管税务机关核定，为外部核定事实。" },
   fun monthly quarterly => monthly.or quarterly⟩

theorem periodicFilingChoice_established_if_either (m q : FactStatus) :
    periodicFilingChoice.expected m q = .established ↔ m = .established ∨ q = .established := by
  cases m <;> cases q <;> decide

theorem periodicFilingChoice_negated_only_both (m q : FactStatus) :
    periodicFilingChoice.expected m q = .negated ↔ m = .negated ∧ q = .negated := by
  cases m <;> cases q <;> decide

theorem periodicFilingChoice_undetermined_if_any (m q : FactStatus) :
    periodicFilingChoice.expected m q = .undetermined ↔
      (m = .undetermined ∨ q = .undetermined) ∧ m ≠ .established ∧ q ≠ .established := by
  cases m <;> cases q <;> decide

/-- 按次申报许可是否成立：「不能按固定期限计算缴纳的，可以按次申报缴纳」
    为裁量许可（可以），以条件成就为触发（恒等映射，非羁束义务）。 -/
@[legal_model] def perOccasionPermission : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt12p1
     methods := [.literal]
     conclusion := "不能按固定期限计算缴纳的，可以按次申报缴纳。"
     scopeNote := "输入 cannotFixedPeriod 表示是否不能按固定期限计算缴纳。established 表示按次申报许可成立（可以，非义务）；negated 表示条件不成就、本项不适用；undetermined 表示条件是否成就未核定。不得将裁量许可编码为羁束义务。" },
   fun cannotFixedPeriod => cannotFixedPeriod⟩

theorem perOccasionPermission_established_iff (a : FactStatus) :
    perOccasionPermission.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem perOccasionPermission_negated_stays :
    perOccasionPermission.expected .negated = .negated := by decide

theorem perOccasionPermission_undetermined_stays :
    perOccasionPermission.expected .undetermined = .undetermined := by decide

/-- 月/季档次申报缴纳义务是否成立：以按月或按季申报情形为触发（羁束义务，恒等映射）。 -/
@[legal_model] def periodicFilingDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt12p2
     methods := [.literal]
     conclusion := "按月或按季申报缴纳的，应当自月度或者季度终了之日起十五日内办理纳税申报并缴纳税款。"
     scopeNote := "输入 periodicFilers 表示是否属于按月或按季申报缴纳情形。established 表示十五日申报缴纳义务成立；negated 表示非此类情形；undetermined 表示情形未核定。「十五日内」为外部期间参数，起算锚点为月/季终了之日，不臆算具体日历日期或期间性质。" },
   fun periodicFilers => periodicFilers⟩

theorem periodicFilingDuty_established_iff (a : FactStatus) :
    periodicFilingDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem periodicFilingDuty_negated_stays :
    periodicFilingDuty.expected .negated = .negated := by decide

theorem periodicFilingDuty_undetermined_stays :
    periodicFilingDuty.expected .undetermined = .undetermined := by decide

/-- 按次申报缴纳义务是否成立：以按次申报情形为触发（羁束义务，恒等映射）。
    起算锚点为纳税义务发生之日，与月/季档次的期满之日分列（术语相对性）。 -/
@[legal_model] def perOccasionFilingDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt12p2
     methods := [.literal]
     conclusion := "按次申报缴纳的，应当自纳税义务发生之日起十五日内办理纳税申报并缴纳税款。"
     scopeNote := "输入 perOccasionFilers 表示是否属于按次申报缴纳情形。established 表示十五日申报缴纳义务成立；negated 表示非此类情形；undetermined 表示情形未核定。起算锚点为纳税义务发生之日，与 periodicFilingDuty 的月/季终了之日分列，不归并。" },
   fun perOccasionFilers => perOccasionFilers⟩

theorem perOccasionFilingDuty_established_iff (a : FactStatus) :
    perOccasionFilingDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem perOccasionFilingDuty_negated_stays :
    perOccasionFilingDuty.expected .negated = .negated := by decide

theorem perOccasionFilingDuty_undetermined_stays :
    perOccasionFilingDuty.expected .undetermined = .undetermined := by decide

end CnLaw.Semantics.Economic.Taxation.ResourceTaxCollectionAdministration
