import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国信托法》第59条至第72条 · 第六章公益信托

2001-04-28 第九届全国人民代表大会常务委员会第二十一次会议通过，
2001-04-28 中华人民共和国主席令第五十号公布，自 2001-10-01 起施行，
全法共 74 条。本专题只核第59—72条（第六章公益信托）：
公益信托的界定与范围（59、60、61）、设立批准与名义使用（62）、
财产用途限制（63）、信托监察人设置与选任（64）、监察人诉讼权（65）、
受托人辞任限制（66）、管理机构检查与报告（67）、受托人变更（68）、
信托文件条款变更（69）、终止报告与清算（70、71）、终止后财产归属（72）。
第1—58条（总则、设立、信托财产、当事人、变更与终止）与
第73—74条（附则）不在本专题范围：其中第38条第二句「本法对公益信托的
受托人辞任另有规定的，从其规定」为明文转致，仅作术语相对性旁证，
不单独建模其行为构成。

原文逐字核对中国人大网（npc.gov.cn，2001 年主席令全文与公报版）、
广东省人民政府法规库、国务院公报 2001 年第 20 号（主席令第五十号）、
中国信托业协会现行全文，并与仓库固定逐条规范层镜像
CnLawNational.N.CivilCommercial.S016 / CnLawNational.S.CivilCommercial.S016
（s_59—s_72 对应 i_96—i_113）双向一致。镜像施行日期 2001-10-01。
《信托法》施行以来未修正，第59—72条无条号位移，无旧版条号陷阱。

三层查重：远程登记分片 cn_03_016 仅第17/22/23/30/31/32/49/54/55/56/57/58 条
已登记；在审与已合并 PR（#1087 第17条执行隔离、#2146/2179 受托人辞任与
选任、#2724 第31条、#2922 第43—48条、#2989 第7—12/14—16条、
#2179/2282 终止归属）均不触及第59—72条；全量 2593 个 PR 标题检索
「公益信托／信托法第59—72条」无本区间专题；gh search 双 state（open/closed）
检索「公益信托」无同题建模专题；工作区无同名结论。本区间为未登记空白，
按同法不同条款可并存先例独立建模。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第62条第二款「未经公益事业管理机构的批准，不得以公益信托的名义进行活动」
   与第63条「不得用于非公益目的」、第66条「未经……批准，不得辞任」为禁止
   规范：以被禁止事实成立为触发的恒等映射（established 事实 → established
   禁止成立），不误用 .not 倒置为「无禁止事实反而禁止成立」。第66条把
   「未经批准」与「辞任」两事实用 and 合取建模（negated 主导）。
2. 许可以及审批作必要条件（fail-closed）：第62条第一款设立与确定受托人须
   经批准、第64条第二款监察人由信托文件规定而未规定时由管理机构指定
   （顺位门控嵌套 match：文件未规定才落到管理机构指定，文件规定与否
   未核定则保持未定，不越级）、第72条终止后财产处置须经管理机构批准，
   均为必要条件门控；前件未定时结果保持未定，不臆断为禁止或许可。
3. 第60条「为了下列公共利益目的之一而设立的信托」为开放列举（含第（七）项
   「其他社会公益事业」兜底），以择一 or（established 主导）建模；
   列举项本身为外部核定事实，不建有限枚举、不臆断穷尽。
4. 第59条「本章未规定的，适用本法及其他相关法律的规定」为转致兜底，
   本章未规定时保持未定（适用范围外部核定），不编码为禁止或许可否定。
5. 第61条「国家鼓励发展公益信托」为倡导性规范，非羁束义务亦非裁量许可，
   单列为鼓励事实恒等映射，不与第62条第三款「应当给予支持」的羁束义务互推。
6. 「应当」（羁束义务：62①③、63、64①、67①②、70、71、72）与
   「可以」（裁量授权：69、65「有权」）分列，不得互相替换；
   第67条第二款「至少每年一次」为外部期间参数，不臆算具体日历日。
7. 术语相对性：公益信托受托人辞任（第66条，须管理机构批准）与一般受托人
   辞任（第38条，经委托人和受益人同意）外延与构成要件不同，按条限定作用域，
   不抽象为单一全局谓词；信托监察人（第64—65条）为公益信托特有监督主体，
   不与其他信托的监督机制归并。

事实一律按 Organization.FactStatus 强克莱尼三值语义：negated 主导 and、
established 主导 or、not 保持 undetermined。版权防火墙：只引法定原文，
不复制受版权保护的释义与评注。
-/

namespace CnLaw.Semantics.CivilCommercial.Trust.PublicTrust
open CnLaw CnLaw.Organization

-- ==================== 第59条 本章适用与转致兜底 ====================

/-- 第59条：公益信托适用本章规定；本章未规定的，适用本法及其他相关法律的规定。 -/
@[legal_source] def srcArt59 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 59, "1"⟩
  quotation := "公益信托适用本章规定。本章未规定的，适用本法及其他相关法律的规定。"

/-- 第59条前段：是否为公益信托，决定是否适用本章（恒等映射）。 -/
@[legal_model] def chapterApplies : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt59
     methods := [.literal, .systematic]
     conclusion := "公益信托适用本章规定。"
     scopeNote := "输入 isPublicTrust 表示主体是否为公益信托这一事实是否成立。established 表示已核定为公益信托、适用本章；negated 表示非公益信托、本章不适用；undetermined 表示主体性质未核定。适用范围限定第六章。" },
   fun isPublicTrust => isPublicTrust⟩

theorem chapterApplies_established_iff (a : FactStatus) :
    chapterApplies.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem chapterApplies_negated_stays :
    chapterApplies.expected .negated = .negated := by decide

theorem chapterApplies_undetermined_stays :
    chapterApplies.expected .undetermined = .undetermined := by decide

/-- 第59条后段：本章未规定时的转致适用，保持未定不臆断其他法律内容。 -/
@[legal_model] def otherLawReferral : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt59
     methods := [.literal]
     conclusion := "本章未规定的，适用本法及其他相关法律的规定。"
     scopeNote := "输入 chapterSilent 表示本章是否未规定该事项。established 表示确属本章未规定、转致其他法律（其他法律具体内容为外部核定）；negated 表示本章已有规定、不触发转致；undetermined 表示是否未规定未核定。转致内容不臆造，不编码为禁止或许可否定。" },
   fun chapterSilent => chapterSilent⟩

theorem otherLawReferral_established_iff (a : FactStatus) :
    otherLawReferral.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem otherLawReferral_negated_stays :
    otherLawReferral.expected .negated = .negated := by decide

theorem otherLawReferral_undetermined_stays :
    otherLawReferral.expected .undetermined = .undetermined := by decide

-- ==================== 第60条 公益信托的界定（开放列举） ====================

/-- 第60条：为了七项公共利益目的之一而设立的信托，属于公益信托。 -/
@[legal_source] def srcArt60 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 60, "1"⟩
  quotation := "为了下列公共利益目的之一而设立的信托，属于公益信托："

/-- 第60条：公共利益目的择一（established 主导 or），开放列举不臆断穷尽。 -/
@[legal_model] def publicTrustPurpose : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt60
     methods := [.literal, .systematic]
     conclusion := "为了下列公共利益目的之一而设立的信托，属于公益信托。"
     scopeNote := "输入 enumeratedPurpose 表示落入明文列举目的（救济贫困、救助灾民、扶助残疾人、发展教育科技文化艺术体育、医疗卫生、环境保护、其他社会公益事业）之一的事实，catchAllPurpose 表示落入第（七）项兜底及其他公益目的的事实。两者择一即成立（established 主导 or）；均否定则未落入公益目的；任一未核定且无 established 时保持未定。列举项为外部核定事实，不建有限枚举、不臆断穷尽。" },
   fun enumeratedPurpose catchAllPurpose => enumeratedPurpose.or catchAllPurpose⟩

theorem publicTrustPurpose_established_if_either (a b : FactStatus) :
    publicTrustPurpose.expected a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem publicTrustPurpose_negated_only_both (a b : FactStatus) :
    publicTrustPurpose.expected a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem publicTrustPurpose_undetermined_stays :
    publicTrustPurpose.expected .undetermined .undetermined = .undetermined := by decide

-- ==================== 第61条 国家鼓励（倡导性规范） ====================

/-- 第61条：国家鼓励发展公益信托。 -/
@[legal_source] def srcArt61 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 61, "1"⟩
  quotation := "国家鼓励发展公益信托。"

/-- 第61条：鼓励为倡导性规范，非羁束义务亦非裁量许可，恒等映射。 -/
@[legal_model] def stateEncouragement : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt61
     methods := [.literal]
     conclusion := "国家鼓励发展公益信托。"
     scopeNote := "输入 encouraged 表示国家鼓励发展公益信托这一倡导事实是否成立。established 表示鼓励成立；negated 表示鼓励不成立；undetermined 表示未核定。倡导性规范不产生羁束义务，不与第62条第三款「应当给予支持」互推。" },
   fun encouraged => encouraged⟩

theorem stateEncouragement_established_iff (a : FactStatus) :
    stateEncouragement.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem stateEncouragement_negated_stays :
    stateEncouragement.expected .negated = .negated := by decide

theorem stateEncouragement_undetermined_stays :
    stateEncouragement.expected .undetermined = .undetermined := by decide

-- ==================== 第62条 设立批准与名义使用 ====================

/-- 第62条第一款：公益信托的设立和确定其受托人应当经批准。 -/
@[legal_source] def srcArt62p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 62, "1"⟩
  quotation := "公益信托的设立和确定其受托人，应当经有关公益事业的管理机构（以下简称公益事业管理机构）批准。"

/-- 第62条第二款：未经批准不得以公益信托名义活动（禁止规范）。 -/
@[legal_source] def srcArt62p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 62, "2"⟩
  quotation := "未经公益事业管理机构的批准，不得以公益信托的名义进行活动。"

/-- 第62条第三款：管理机构对于公益信托活动应当给予支持。 -/
@[legal_source] def srcArt62p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 62, "3"⟩
  quotation := "公益事业管理机构对于公益信托活动应当给予支持。"

/-- 第62条第一款：设立与确定受托人须经批准（羁束义务，恒等映射不倒置）。 -/
@[legal_model] def setupApprovalDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt62p1
     methods := [.literal]
     conclusion := "公益信托的设立和确定其受托人，应当经有关公益事业的管理机构批准。"
     scopeNote := "输入 dutyTriggered 表示设立公益信托并确定受托人这一批准义务是否触发。established 表示义务成立（须经公益事业管理机构批准）；negated 表示本情形无此项义务；undetermined 表示义务是否触发未核定。批准为必要条件，具体批准事实外部核定。" },
   fun dutyTriggered => dutyTriggered⟩

theorem setupApprovalDuty_established_iff (a : FactStatus) :
    setupApprovalDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem setupApprovalDuty_negated_stays :
    setupApprovalDuty.expected .negated = .negated := by decide

theorem setupApprovalDuty_undetermined_stays :
    setupApprovalDuty.expected .undetermined = .undetermined := by decide

/-- 第62条第二款：未经批准以公益信托名义活动为禁止规范，恒等映射不倒置。 -/
@[legal_model] def nameUseBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt62p2
     methods := [.literal]
     conclusion := "未经公益事业管理机构的批准，不得以公益信托的名义进行活动。"
     scopeNote := "输入 unapprovedUse 表示「未经批准而以公益信托名义进行活动」这一被禁止事实是否成立。established 表示被禁止事实成立、禁止成立；negated 表示无此被禁止事实、禁止不成立；undetermined 表示被禁止事实未核定。禁止规范采恒等映射，不误用 .not 倒置。" },
   fun unapprovedUse => unapprovedUse⟩

theorem nameUseBarred_established_iff (a : FactStatus) :
    nameUseBarred.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem nameUseBarred_negated_stays :
    nameUseBarred.expected .negated = .negated := by decide

theorem nameUseBarred_undetermined_stays :
    nameUseBarred.expected .undetermined = .undetermined := by decide

/-- 第62条第三款：管理机构应当给予支持（羁束义务，恒等映射）。 -/
@[legal_model] def authoritySupportDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt62p3
     methods := [.literal]
     conclusion := "公益事业管理机构对于公益信托活动应当给予支持。"
     scopeNote := "输入 dutyTriggered 表示管理机构给予支持的羁束义务是否触发。established 表示义务成立；negated 表示本情形无此项义务；undetermined 表示义务是否触发未核定。义务主体限定公益事业管理机构，与第61条国家鼓励的倡导性规范分列。" },
   fun dutyTriggered => dutyTriggered⟩

theorem authoritySupportDuty_established_iff (a : FactStatus) :
    authoritySupportDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem authoritySupportDuty_negated_stays :
    authoritySupportDuty.expected .negated = .negated := by decide

theorem authoritySupportDuty_undetermined_stays :
    authoritySupportDuty.expected .undetermined = .undetermined := by decide

-- ==================== 第63条 财产用途限制 ====================

/-- 第63条：公益信托的信托财产及其收益不得用于非公益目的（禁止规范）。 -/
@[legal_source] def srcArt63 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 63, "1"⟩
  quotation := "公益信托的信托财产及其收益，不得用于非公益目的。"

/-- 第63条：以被禁止事实成立为触发的恒等映射，不倒置。 -/
@[legal_model] def nonPublicUseBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt63
     methods := [.literal]
     conclusion := "公益信托的信托财产及其收益，不得用于非公益目的。"
     scopeNote := "输入 nonPublicUse 表示「将信托财产及其收益用于非公益目的」这一被禁止事实是否成立。established 表示被禁止事实成立、禁止成立；negated 表示无此被禁止事实、禁止不成立；undetermined 表示被禁止事实未核定。禁止规范采恒等映射，不误用 .not 倒置。" },
   fun nonPublicUse => nonPublicUse⟩

theorem nonPublicUseBarred_established_iff (a : FactStatus) :
    nonPublicUseBarred.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem nonPublicUseBarred_negated_stays :
    nonPublicUseBarred.expected .negated = .negated := by decide

theorem nonPublicUseBarred_undetermined_stays :
    nonPublicUseBarred.expected .undetermined = .undetermined := by decide

-- ==================== 第64条 信托监察人设置与选任 ====================

/-- 第64条第一款：公益信托应当设置信托监察人。 -/
@[legal_source] def srcArt64p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 64, "1"⟩
  quotation := "公益信托应当设置信托监察人。"

/-- 第64条第二款：监察人由信托文件规定，未规定的由公益事业管理机构指定。 -/
@[legal_source] def srcArt64p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 64, "2"⟩
  quotation := "信托监察人由信托文件规定。信托文件未规定的，由公益事业管理机构指定。"

/-- 第64条第一款：设置监察人羁束义务（恒等映射）。 -/
@[legal_model] def supervisorRequirement : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt64p1
     methods := [.literal]
     conclusion := "公益信托应当设置信托监察人。"
     scopeNote := "输入 dutyTriggered 表示设置信托监察人的羁束义务是否触发。established 表示义务成立；negated 表示本情形无此项义务；undetermined 表示义务是否触发未核定。监察人为公益信托特有监督主体，不与其他监督机制归并。" },
   fun dutyTriggered => dutyTriggered⟩

theorem supervisorRequirement_established_iff (a : FactStatus) :
    supervisorRequirement.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem supervisorRequirement_negated_stays :
    supervisorRequirement.expected .negated = .negated := by decide

theorem supervisorRequirement_undetermined_stays :
    supervisorRequirement.expected .undetermined = .undetermined := by decide

/-- 第64条第二款顺位门控：信托文件规定优先，未规定才由管理机构指定（fail-closed）。 -/
@[legal_model] def supervisorDesignation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt64p2
     methods := [.literal, .systematic]
     conclusion := "信托监察人由信托文件规定。信托文件未规定的，由公益事业管理机构指定。"
     scopeNote := "输入 byInstrument 表示信托文件是否规定了监察人，byAuthority 表示管理机构是否指定。按顺位：文件已规定则成立（established）；文件明确未规定则看管理机构是否指定（byAuthority）；文件是否规定未核定则保持未定，不越级跳到管理机构指定。两顺位均否定则监察人未确定；均存在时以文件规定优先（术语相对性：文件规定与管理机构指定为不同顺位来源）。" },
   fun byInstrument byAuthority =>
     match byInstrument with
     | .established => .established
     | .negated => byAuthority
     | .undetermined => .undetermined⟩

theorem supervisorDesignation_byInstrument_established :
    supervisorDesignation.expected .established .undetermined = .established := by decide

theorem supervisorDesignation_fallback_to_authority :
    supervisorDesignation.expected .negated .established = .established := by decide

theorem supervisorDesignation_undetermined_no_skip :
    supervisorDesignation.expected .undetermined .established = .undetermined := by decide

theorem supervisorDesignation_both_negated :
    supervisorDesignation.expected .negated .negated = .negated := by decide

-- ==================== 第65条 监察人诉讼权 ====================

/-- 第65条：监察人有权以自己名义为维护受益人利益提起诉讼或实施其他法律行为。 -/
@[legal_source] def srcArt65 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 65, "1"⟩
  quotation := "信托监察人有权以自己的名义，为维护受益人的利益，提起诉讼或者实施其他法律行为。"

/-- 第65条：为维护受益人利益 + 提起诉讼或实施其他法律行为择一（合取 + or 主导）。 -/
@[legal_model] def supervisorLegalAction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt65
     methods := [.literal]
     conclusion := "信托监察人有权以自己的名义，为维护受益人的利益，提起诉讼或者实施其他法律行为。"
     scopeNote := "输入 forBeneficiary 表示是否为维护受益人利益，litigation 表示提起诉讼，otherAct 表示实施其他法律行为。为维护受益人利益是必要条件（negated 主导 and）；诉讼与其他法律行为择一（established 主导 or）。输出为 forBeneficiary.and (litigation.or otherAct)。「有权」为授权而非义务，不编码为羁束义务。" },
   fun forBeneficiary litigation otherAct =>
     forBeneficiary.and (litigation.or otherAct)⟩

theorem supervisorLegalAction_established_all (a b c : FactStatus) :
    supervisorLegalAction.expected a b c = .established ↔
      a = .established ∧ (b = .established ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem supervisorLegalAction_negated_if_not_for_beneficiary :
    supervisorLegalAction.expected .negated .established .established = .negated := by decide

theorem supervisorLegalAction_undetermined_stays :
    supervisorLegalAction.expected .undetermined .undetermined .undetermined = .undetermined := by decide

theorem supervisorLegalAction_negated_if_no_action :
    supervisorLegalAction.expected .established .negated .negated = .negated := by decide

-- ==================== 第66条 受托人辞任限制 ====================

/-- 第66条：公益信托的受托人未经批准不得辞任（禁止规范 + 必要条件）。 -/
@[legal_source] def srcArt66 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 66, "1"⟩
  quotation := "公益信托的受托人未经公益事业管理机构批准，不得辞任。"

/-- 第66条：未经批准且辞任两事实合取触发禁止（negated 主导 and，恒等不倒置）。 -/
@[legal_model] def resignationBarred : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt66
     methods := [.literal, .systematic]
     conclusion := "公益信托的受托人未经公益事业管理机构批准，不得辞任。"
     scopeNote := "输入 unapproved 表示未经公益事业管理机构批准这一事实，resignIntended 表示受托人辞任事实。两者合取（negated 主导 and）即被禁止事实成立、禁止成立；任一否定则禁止不成立；任一未核定且无 negated 时保持未定。禁止规范采恒等映射不倒置。公益信托受托人辞任与第38条一般受托人辞任为不同构成要件（术语相对性，第38条明文转致从其规定）。" },
   fun unapproved resignIntended => unapproved.and resignIntended⟩

theorem resignationBarred_established_both (a b : FactStatus) :
    resignationBarred.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem resignationBarred_negated_if_either (a b : FactStatus) :
    resignationBarred.expected a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem resignationBarred_undetermined_stays :
    resignationBarred.expected .undetermined .undetermined = .undetermined := by decide

-- ==================== 第67条 管理机构检查与受托人报告 ====================

/-- 第67条第一款：管理机构应当检查受托人处理事务情况及财产状况。 -/
@[legal_source] def srcArt67p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 67, "1"⟩
  quotation := "公益事业管理机构应当检查受托人处理公益信托事务的情况及财产状况。"

/-- 第67条第二款：受托人至少每年一次报告，经监察人认可、管理机构核准并公告。 -/
@[legal_source] def srcArt67p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 67, "2"⟩
  quotation := "受托人应当至少每年一次作出信托事务处理情况及财产状况报告，经信托监察人认可后，报公益事业管理机构核准，并由受托人予以公告。"

/-- 第67条第一款：管理机构检查羁束义务（恒等映射）。 -/
@[legal_model] def authorityInspectionDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt67p1
     methods := [.literal]
     conclusion := "公益事业管理机构应当检查受托人处理公益信托事务的情况及财产状况。"
     scopeNote := "输入 dutyTriggered 表示管理机构检查的羁束义务是否触发。established 表示义务成立；negated 表示本情形无此项义务；undetermined 表示义务是否触发未核定。义务主体限定公益事业管理机构。" },
   fun dutyTriggered => dutyTriggered⟩

theorem authorityInspectionDuty_established_iff (a : FactStatus) :
    authorityInspectionDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem authorityInspectionDuty_negated_stays :
    authorityInspectionDuty.expected .negated = .negated := by decide

theorem authorityInspectionDuty_undetermined_stays :
    authorityInspectionDuty.expected .undetermined = .undetermined := by decide

/-- 第67条第二款：报告 + 监察人认可 + 管理机构核准三要件合取（negated 主导 and）。 -/
@[legal_model] def annualReportDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt67p2
     methods := [.literal, .systematic]
     conclusion := "受托人应当至少每年一次作出报告，经信托监察人认可后，报公益事业管理机构核准，并由受托人予以公告。"
     scopeNote := "输入 reportMade 表示受托人作出报告，supervisorApproved 表示经信托监察人认可，authorityApproved 表示报管理机构核准（公告为后续外部事实）。三要件合取（negated 主导 and），任一否定则义务履行不成立；均成立才 established；任一未核定且无 negated 时保持未定。「至少每年一次」为外部期间参数，不臆算具体日历日。" },
   fun reportMade supervisorApproved authorityApproved =>
     (reportMade.and supervisorApproved).and authorityApproved⟩

theorem annualReportDuty_established_all (a b c : FactStatus) :
    annualReportDuty.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem annualReportDuty_negated_if_any (a b c : FactStatus) :
    annualReportDuty.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem annualReportDuty_undetermined_stays :
    annualReportDuty.expected .undetermined .undetermined .undetermined = .undetermined := by decide

-- ==================== 第68条 受托人变更 ====================

/-- 第68条：受托人违反义务或无能力履行职责，由管理机构变更受托人。 -/
@[legal_source] def srcArt68 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 68, "1"⟩
  quotation := "公益信托的受托人违反信托义务或者无能力履行其职责的，由公益事业管理机构变更受托人。"

/-- 第68条：违反义务或无能力两触发择一（established 主导 or）。 -/
@[legal_model] def trusteeChangePower : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt68
     methods := [.literal]
     conclusion := "公益信托的受托人违反信托义务或者无能力履行其职责的，由公益事业管理机构变更受托人。"
     scopeNote := "输入 breachedDuty 表示受托人违反信托义务，incapable 表示无能力履行职责。两者择一即触发管理机构变更受托人（established 主导 or）；均否定则触发不成立；任一未核定且无 established 时保持未定。变更主体限定公益事业管理机构。" },
   fun breachedDuty incapable => breachedDuty.or incapable⟩

theorem trusteeChangePower_established_if_either (a b : FactStatus) :
    trusteeChangePower.expected a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem trusteeChangePower_negated_only_both (a b : FactStatus) :
    trusteeChangePower.expected a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem trusteeChangePower_undetermined_stays :
    trusteeChangePower.expected .undetermined .undetermined = .undetermined := by decide

-- ==================== 第69条 信托文件条款变更 ====================

/-- 第69条：发生不能预见的情形，管理机构可以根据信托目的变更信托文件条款。 -/
@[legal_source] def srcArt69 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 69, "1"⟩
  quotation := "公益信托成立后，发生设立信托时不能预见的情形，公益事业管理机构可以根据信托目的，变更信托文件中的有关条款。"

/-- 第69条：不能预见情形为必要条件门控 + 可以=裁量授权（恒等映射分列）。 -/
@[legal_model] def termsChangePermission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt69
     methods := [.literal, .systematic]
     conclusion := "公益信托成立后，发生设立信托时不能预见的情形，公益事业管理机构可以根据信托目的，变更信托文件中的有关条款。"
     scopeNote := "输入 unforeseen 表示发生设立时不能预见的情形，permitted 表示管理机构依信托目的作出的裁量许可。两者合取（negated 主导 and）：不能预见情形为必要条件门控，未成立时不触发变更；「可以」为裁量授权非羁束义务（permitted 为裁量事实，外部核定）。任一未核定且无 negated 时保持未定。" },
   fun unforeseen permitted => unforeseen.and permitted⟩

theorem termsChangePermission_established_both (a b : FactStatus) :
    termsChangePermission.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem termsChangePermission_negated_if_unforeseen_absent :
    termsChangePermission.expected .negated .established = .negated := by decide

theorem termsChangePermission_undetermined_stays :
    termsChangePermission.expected .undetermined .undetermined = .undetermined := by decide

-- ==================== 第70条 终止报告 ====================

/-- 第70条：公益信托终止，受托人应于终止事由发生之日起十五日内报告。 -/
@[legal_source] def srcArt70 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 70, "1"⟩
  quotation := "公益信托终止的，受托人应当于终止事由发生之日起十五日内，将终止事由和终止日期报告公益事业管理机构。"

/-- 第70条：终止报告羁束义务（恒等映射，十五日为外部期间参数）。 -/
@[legal_model] def terminationReportDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt70
     methods := [.literal]
     conclusion := "公益信托终止的，受托人应当于终止事由发生之日起十五日内，将终止事由和终止日期报告公益事业管理机构。"
     scopeNote := "输入 dutyTriggered 表示终止报告羁束义务是否触发（公益信托终止事实成立）。established 表示义务成立；negated 表示本情形无此项义务；undetermined 表示触发事实未核定。起算锚点为终止事由发生之日，十五日为外部期间参数，不臆算具体日历日或顺延规则。" },
   fun dutyTriggered => dutyTriggered⟩

theorem terminationReportDuty_established_iff (a : FactStatus) :
    terminationReportDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem terminationReportDuty_negated_stays :
    terminationReportDuty.expected .negated = .negated := by decide

theorem terminationReportDuty_undetermined_stays :
    terminationReportDuty.expected .undetermined = .undetermined := by decide

-- ==================== 第71条 清算报告 ====================

/-- 第71条：清算报告应当经监察人认可后报管理机构核准并公告。 -/
@[legal_source] def srcArt71 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 71, "1"⟩
  quotation := "公益信托终止的，受托人作出的处理信托事务的清算报告，应当经信托监察人认可后，报公益事业管理机构核准，并由受托人予以公告。"

/-- 第71条：清算报告 + 监察人认可 + 管理机构核准三要件合取（negated 主导 and）。 -/
@[legal_model] def liquidationReportDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt71
     methods := [.literal, .systematic]
     conclusion := "公益信托终止的，受托人作出的处理信托事务的清算报告，应当经信托监察人认可后，报公益事业管理机构核准，并由受托人予以公告。"
     scopeNote := "输入 reportMade 表示作出清算报告，supervisorApproved 表示经信托监察人认可，authorityApproved 表示报管理机构核准（公告为后续外部事实）。三要件合取（negated 主导 and），任一否定则义务履行不成立；均成立才 established；任一未核定且无 negated 时保持未定。" },
   fun reportMade supervisorApproved authorityApproved =>
     (reportMade.and supervisorApproved).and authorityApproved⟩

theorem liquidationReportDuty_established_all (a b c : FactStatus) :
    liquidationReportDuty.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem liquidationReportDuty_negated_if_any (a b c : FactStatus) :
    liquidationReportDuty.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem liquidationReportDuty_undetermined_stays :
    liquidationReportDuty.expected .undetermined .undetermined .undetermined = .undetermined := by decide

-- ==================== 第72条 终止后财产归属处置 ====================

/-- 第72条：终止后无归属人或归属人为不特定公众，经批准用于近似目的或转移。 -/
@[legal_source] def srcArt72 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 72, "1"⟩
  quotation := "公益信托终止，没有信托财产权利归属人或者信托财产权利归属人是不特定的社会公众的，经公益事业管理机构批准，受托人应当将信托财产用于与原公益目的相近似的目的，或者将信托财产转移给具有近似目的的公益组织或者其他公益信托。"

/-- 第72条三要件合取门控：终止 + 无归属人或不特定公众 + 批准（negated 主导 and，fail-closed）。 -/
@[legal_model] def residualPropertyPrereq : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt72
     methods := [.literal, .systematic]
     conclusion := "公益信托终止，没有信托财产权利归属人或者信托财产权利归属人是不特定的社会公众的，经公益事业管理机构批准。"
     scopeNote := "输入 terminated 表示公益信托终止，noHolder 表示没有归属人，publicHolder 表示归属人为不特定的社会公众，approved 表示经公益事业管理机构批准。noHolder 与 publicHolder 择一（established 主导 or）构成第二要件；与 terminated、approved 三者合取（negated 主导 and）。批准为必要条件（fail-closed），前件未定时保持未定，不臆断为禁止或许可。" },
   fun terminated noHolder publicHolder approved =>
     (terminated.and (noHolder.or publicHolder)).and approved⟩

theorem residualPropertyPrereq_established_all (a b c d : FactStatus) :
    residualPropertyPrereq.expected a b c d = .established ↔
      a = .established ∧ (b = .established ∨ c = .established) ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem residualPropertyPrereq_negated_if_approval_absent :
    residualPropertyPrereq.expected .established .established .negated .negated = .negated := by decide

theorem residualPropertyPrereq_undetermined_stays :
    residualPropertyPrereq.expected .undetermined .undetermined .undetermined .undetermined = .undetermined := by decide

/-- 第72条处置择一：用于近似目的或转移给近似公益组织/其他公益信托（established 主导 or）。 -/
@[legal_model] def residualPropertyDisposition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt72
     methods := [.literal]
     conclusion := "受托人应当将信托财产用于与原公益目的相近似的目的，或者将信托财产转移给具有近似目的的公益组织或者其他公益信托。"
     scopeNote := "输入 nearPurpose 表示将财产用于与原公益目的相近似的目的，transfer 表示转移给具有近似目的的公益组织或其他公益信托。两者择一（established 主导 or）；均否定则处置未落实；任一未核定且无 established 时保持未定。「相近似」「其他公益信托」为开放概念，外部核定，不臆断穷尽。" },
   fun nearPurpose transfer => nearPurpose.or transfer⟩

theorem residualPropertyDisposition_established_if_either (a b : FactStatus) :
    residualPropertyDisposition.expected a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem residualPropertyDisposition_negated_only_both (a b : FactStatus) :
    residualPropertyDisposition.expected a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem residualPropertyDisposition_undetermined_stays :
    residualPropertyDisposition.expected .undetermined .undetermined = .undetermined := by decide

end CnLaw.Semantics.CivilCommercial.Trust.PublicTrust
