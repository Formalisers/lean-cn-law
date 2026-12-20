import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国耕地占用税法》第9条至第15条 · 征收管理与纳税程序

2018-12-29 第十三届全国人民代表大会常务委员会第七次会议通过（主席令第十八号），
自 2019-09-01 起施行，全法共 16 条。本专题只核第9、10、14、15条
（征收主体、纳税义务发生时间与申报期限、建设用地批准书发放门控、
征收管理转致适用、法律责任转致追究）；第1—8条（立法目的、纳税人、计税依据、
税额档次、地区调整、基本农田加征、免减征）、第11—13条（临时占用退税、
其他农用地、涉税信息共享与复核）、第16条（施行废止）不在本专题范围。

原文逐字核对中国人大网现行全文（npc.gov.cn，content_2069862）、澎湃新闻与
中国税务报转载全文，并与仓库固定逐条规范层镜像
CnLawNational.N.Economic.S053 / CnLawNational.S.Economic.S053
（s_9—s_15 对应 i_15—i_25）双向一致。镜像锚点 lexifina/china-law@8cfb75cfc5，
施行日期 2019-09-01。《耕地占用税法》自施行以来未修正，第9—15条无条号位移，
无旧版条号陷阱。

三层查重：远程登记分片 cn_05_053 仅第3、4、5、7、8、12、13 条已登记
（farmland-occupation-local-rates.json）；在审 feat PR #2686 覆盖第2、6、7、11 条
（纳税人、基本农田加征、免减征与临时占用退税），已合并 #2587 覆盖第3、4、5、7 条
（人均耕地四档、地区税额调整、搬迁免征面积），均不触及第9、10、14、15 条；
全量 2596 个 PR 标题检索「耕地占用税／farmland」仅有上述两项，
工作区无同名结论。本区间为未登记空白，按同法不同条款可并存先例独立建模。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第9条「耕地占用税由税务机关负责征收」为征收主体的羁束性规定，
   以税务机关依法征收为触发采恒等映射（established → established），
   不误用 .not 倒置为「无征收事实反而主体成立」；征收主体限定本条，
   与第10条第二款的建设用地批准书发放主体（自然资源主管部门）按主体相对性分列。
2. 第10条第一款分两层：纳税义务发生时间锚定为「收到自然资源主管部门办理占用耕地
   手续的书面通知的当日」（恒等映射，不臆断具体日历日）；「应当自纳税义务发生之日起
   三十日内申报缴纳」为羁束义务（应当），起算锚点为义务发生之日，
   三十日为外部期间参数，不臆算自然日/工作日，亦不与批准书发放混同。
3. 第10条第二款「凭耕地占用税完税凭证或者免税凭证和其他有关文件发放建设用地批准书」
   为许可/审批必要条件（fail-closed）：完税凭证与免税凭证择一（established 主导 or），
   再与「其他有关文件」合取（negated 主导 and）；任一凭证或文件未核定时整体保持未定，
   不越级推定批准书已发放，也不编码为禁止发放。
4. 第14条「征收管理依照本法和《税收征收管理法》的规定执行」为转致适用，
   恒等映射传递其适用基础是否成立；征管法具体内容为外部核定，不臆造条文。
5. 第15条「违反本法规定的，依照……规定追究法律责任」以「违反本法」为触发
   （恒等映射，不用 .not 倒置），追究依据为《税收征收管理法》和有关法律法规，
   转致内容为外部核定；责任主体（纳税人、税务机关及其工作人员）限定本条。
6. 范围外条款、外部核定事实（具体书面通知日、期间性质、完税/免税凭证与实际文件是否
   齐备、征管法具体条文、责任追究结论）一律保持未定（undetermined），
   不编码为禁止或许可否定。

事实一律按 Organization.FactStatus 强克莱尼三值语义：negated 主导 and、
established 主导 or、not 保持 undetermined。「应当」（羁束义务）与「可以」（裁量许可）
分列，不得互相替换（本区间无裁量许可条款）。版权防火墙：只引法定原文，
不复制受版权保护的释义与评注。
-/

namespace CnLaw.Semantics.Economic.Taxation.FarmlandTaxCollectionProcedure
open CnLaw CnLaw.Organization

-- ==================== 第9条 征收主体 ====================

/-- 第9条：耕地占用税由税务机关负责征收。 -/
@[legal_source] def srcArt9 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_053", "2019-09-01", 9, "1"⟩
  quotation := "耕地占用税由税务机关负责征收。"

/-- 征收主体是否依法成立：以税务机关依法征收为触发（恒等映射，羁束性规定）。
    主体限定本条耕地占用税，不与第10条批准书发放主体归并（术语相对性）。 -/
@[legal_model] def collectionAuthority : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt9
     methods := [.literal]
     conclusion := "耕地占用税由税务机关负责征收。"
     scopeNote := "输入 authorized 表示税务机关依法征收耕地占用税的事实是否成立。established 表示征收主体已锚定；negated 表示非本税种征收事项、本项不适用（不表示禁止征收）；undetermined 表示征收事实未核定。第10条第二款建设用地批准书发放主体为自然资源主管部门，按主体相对性另列，不归并。" },
   fun authorized => authorized⟩

theorem collectionAuthority_established_iff (a : FactStatus) :
    collectionAuthority.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem collectionAuthority_negated_stays :
    collectionAuthority.expected .negated = .negated := by decide

theorem collectionAuthority_undetermined_stays :
    collectionAuthority.expected .undetermined = .undetermined := by decide

-- ==================== 第10条第一款 纳税义务发生时间与申报期限 ====================

/-- 第10条第一款：纳税义务发生时间为收到自然资源主管部门书面通知当日；
    应当自义务发生之日起三十日内申报缴纳。 -/
@[legal_source] def srcArt10p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_053", "2019-09-01", 10, "1"⟩
  quotation := "耕地占用税的纳税义务发生时间为纳税人收到自然资源主管部门办理占用耕地手续的书面通知的当日。纳税人应当自纳税义务发生之日起三十日内申报缴纳耕地占用税。"

/-- 纳税义务发生时间是否锚定：以收到自然资源主管部门书面通知为触发（恒等映射）。
    具体书面通知日为外部核定事实，不臆断日历日期。 -/
@[legal_model] def occurrenceTiming : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt10p1
     methods := [.literal, .systematic]
     conclusion := "耕地占用税的纳税义务发生时间为纳税人收到自然资源主管部门办理占用耕地手续的书面通知的当日。"
     scopeNote := "输入 noticeReceived 表示纳税人是否收到自然资源主管部门办理占用耕地手续的书面通知。established 表示义务发生时点已锚定；negated 表示未收到通知、本项不适用；undetermined 表示通知事实未核定。具体通知日与外部期间性质不在模型内，属外部核定。" },
   fun noticeReceived => noticeReceived⟩

theorem occurrenceTiming_established_iff (a : FactStatus) :
    occurrenceTiming.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem occurrenceTiming_negated_stays :
    occurrenceTiming.expected .negated = .negated := by decide

theorem occurrenceTiming_undetermined_stays :
    occurrenceTiming.expected .undetermined = .undetermined := by decide

/-- 三十日申报缴纳义务是否成立：以纳税义务发生为触发（羁束义务「应当」，恒等映射）。
    起算锚点为义务发生之日，三十日为外部期间参数。 -/
@[legal_model] def filingDeadline : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt10p1
     methods := [.literal]
     conclusion := "纳税人应当自纳税义务发生之日起三十日内申报缴纳耕地占用税。"
     scopeNote := "输入 obligationOccurred 表示耕地占用税纳税义务是否已发生。established 表示三十日申报缴纳义务成立；negated 表示义务未发生、本项不适用；undetermined 表示义务发生事实未核定。起算锚点为义务发生之日；三十日为外部期间参数，不臆算自然日/工作日或顺延规则；与 occurrenceTiming 的时点锚定、approvalIssuance 的批准书门控分列。" },
   fun obligationOccurred => obligationOccurred⟩

theorem filingDeadline_established_iff (a : FactStatus) :
    filingDeadline.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem filingDeadline_negated_stays :
    filingDeadline.expected .negated = .negated := by decide

theorem filingDeadline_undetermined_stays :
    filingDeadline.expected .undetermined = .undetermined := by decide

-- ==================== 第10条第二款 建设用地批准书发放门控 ====================

/-- 第10条第二款：自然资源主管部门凭完税凭证或者免税凭证和其他有关文件发放建设用地批准书。 -/
@[legal_source] def srcArt10p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_053", "2019-09-01", 10, "2"⟩
  quotation := "自然资源主管部门凭耕地占用税完税凭证或者免税凭证和其他有关文件发放建设用地批准书。"

/-- 建设用地批准书发放门控是否成立：完税凭证与免税凭证择一（established 主导 or），
    再与其他有关文件合取（negated 主导 and）；许可/审批作必要条件，fail-closed。 -/
@[legal_model] def approvalIssuance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt10p2
     methods := [.literal, .systematic]
     conclusion := "自然资源主管部门凭耕地占用税完税凭证或者免税凭证和其他有关文件发放建设用地批准书。"
     scopeNote := "输入 taxPaidReceipt 表示是否有耕地占用税完税凭证，exemptionReceipt 表示是否有免税凭证，otherDocs 表示其他有关文件是否齐备。完税凭证与免税凭证择一（established 主导 or），再与其他有关文件合取（negated 主导 and）。established 表示发放前提齐备；negated 表示两凭证均否定或其他文件否定，前提不成立（不编码为禁止发放）；undetermined 表示任一凭证或文件未核定且未形成 established/negated，保持未定不越级推定已发放。主体为自然资源主管部门，与第9条征收主体分列。" },
   fun taxPaidReceipt exemptionReceipt otherDocs =>
     (taxPaidReceipt.or exemptionReceipt).and otherDocs⟩

theorem approvalIssuance_established_iff (p e o : FactStatus) :
    approvalIssuance.expected p e o = .established ↔
      (p = .established ∨ e = .established) ∧ o = .established := by
  cases p <;> cases e <;> cases o <;> decide

theorem approvalIssuance_negated_iff (p e o : FactStatus) :
    approvalIssuance.expected p e o = .negated ↔
      (p = .negated ∧ e = .negated) ∨ o = .negated := by
  cases p <;> cases e <;> cases o <;> decide

theorem approvalIssuance_undetermined_iff (p e o : FactStatus) :
    approvalIssuance.expected p e o = .undetermined ↔
      ¬((p = .established ∨ e = .established) ∧ o = .established) ∧
      ¬((p = .negated ∧ e = .negated) ∨ o = .negated) := by
  cases p <;> cases e <;> cases o <;> decide

theorem approvalIssuance_negated_when_otherDocs_negated (p e : FactStatus) :
    approvalIssuance.expected p e .negated = .negated := by
  cases p <;> cases e <;> decide

theorem approvalIssuance_undetermined_when_all_undetermined :
    approvalIssuance.expected .undetermined .undetermined .undetermined = .undetermined := by decide

-- ==================== 第14条 征收管理转致适用 ====================

/-- 第14条：耕地占用税的征收管理，依照本法和《税收征收管理法》的规定执行。 -/
@[legal_source] def srcArt14 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_053", "2019-09-01", 14, "1"⟩
  quotation := "耕地占用税的征收管理，依照本法和《中华人民共和国税收征收管理法》的规定执行。"

/-- 征收管理转致适用基础是否成立：以依法征收管理为触发（恒等映射）。
    转致内容（《税收征收管理法》具体条文）为外部核定，不臆造。 -/
@[legal_model] def collectionManagementReferral : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt14
     methods := [.literal, .systematic]
     conclusion := "耕地占用税的征收管理，依照本法和《税收征收管理法》的规定执行。"
     scopeNote := "输入 basisEstablished 表示本法和《税收征收管理法》作为征收管理依据是否成立。established 表示转致适用基础已锚定；negated 表示非耕地占用税征收管理事项、本项不适用；undetermined 表示适用基础未核定。征管法具体内容为外部核定，本模型只传递适用基础是否成立，不臆造条文，也不据此推定任一具体征管决定。" },
   fun basisEstablished => basisEstablished⟩

theorem collectionManagementReferral_established_iff (a : FactStatus) :
    collectionManagementReferral.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem collectionManagementReferral_negated_stays :
    collectionManagementReferral.expected .negated = .negated := by decide

theorem collectionManagementReferral_undetermined_stays :
    collectionManagementReferral.expected .undetermined = .undetermined := by decide

-- ==================== 第15条 法律责任转致追究 ====================

/-- 第15条：纳税人、税务机关及其工作人员违反本法规定的，依照《税收征收管理法》
    和有关法律法规的规定追究法律责任。 -/
@[legal_source] def srcArt15 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_053", "2019-09-01", 15, "1"⟩
  quotation := "纳税人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任。"

/-- 法律责任追究触发是否成立：以违反本法为触发（恒等映射，不用 .not 倒置）。
    追究依据为征管法和有关法律法规，具体内容为外部核定。 -/
@[legal_model] def legalLiability : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt15
     methods := [.literal, .systematic]
     conclusion := "纳税人、税务机关及其工作人员违反本法规定的，依照《税收征收管理法》和有关法律法规的规定追究法律责任。"
     scopeNote := "输入 violated 表示是否有纳税人、税务机关及其工作人员违反本法的事实。established 表示追究触发成立；negated 表示无违法事实、本项不适用（不倒置为无违法反而触发追究）；undetermined 表示违法事实未核定。追究依据（《税收征收管理法》和有关法律法规）及最终责任结论为外部核定，不臆造责任种类或数额；责任主体限定本条。" },
   fun violated => violated⟩

theorem legalLiability_established_iff (a : FactStatus) :
    legalLiability.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem legalLiability_negated_stays :
    legalLiability.expected .negated = .negated := by decide

theorem legalLiability_undetermined_stays :
    legalLiability.expected .undetermined = .undetermined := by decide

end CnLaw.Semantics.Economic.Taxation.FarmlandTaxCollectionProcedure
