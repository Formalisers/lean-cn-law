---

## 《中华人民共和国社会保险法》生育津贴计发基数与新设单位上年度工资缺失

[《中华人民共和国社会保险法》](https://flk.npc.gov.cn/)（2018年12月29日修正施行；全国骨架 `law_id` `cn_06_020`，核对日期 2026-12-15，并经 MCP 官方现行文本复核更新第53、54、56、57条）。
模块 `CnLaw.Semantics.Social.SocialInsurance.MaternityBase`，定理前缀 `CnLaw.Semantics.SocialInsurance.MaternityBase`。关联[法学复核认领 #446](https://github.com/lean-cn-law/lean-cn-law/issues/446)。既有 `SocialInsuranceBaseBounds`、`Assessment` 等模块保留不动。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第53条 | 职工参加生育保险，由用人单位缴纳，职工不缴纳；义务主体由职工身份触发。 | `art53_iff` |
| 第54条 | 用人单位已缴生育保险费的，职工享受生育保险待遇；未就业配偶享受生育医疗费用待遇；基金支付随已缴费成立，待遇包括医疗费用与生育津贴。 | `art54_iff`、`art54_fundPayment_iff` |
| 第56条第1款 | 按官方全文补齐三项情形：（一）女职工生育享受产假；（二）享受计划生育手术休假；（三）法律、法规规定的其他情形。任一项成立即符合情形要件，三项分别建模。 | `eligibleCircumstance_iff`、`art56EligibilityExamples` |
| 第56条第2款 | 用人单位已缴且符合法定情形时享受生育津贴；严格按上年度职工月平均工资计发，上年度无数据时月计发基数缺失；本年度补位候选读法在上年度无数据但本年度有数据时可得到基数；零工资数据不作为缺失；上年度数据存在时两读法均保留上年度基数。 | `maternityAllowance_gap_iff`、`maternityAllowance_fallback_gap_iff`、`priorYear_preserved`、`maternityBaseExamples`、`maternityCandidates_unverified`、`maternityCandidates_disagree` |
| 第57条第1款 | 用人单位自成立之日起三十日内申请社会保险登记，经办机构自收到申请之日起十五日内审核发证；第30日与第15日含本数，次日起逾期，日期未知保留待定。 | `art57_lateApplication_iff`、`art57_noApplication_iff`、`registrationExamples`、`art57_reviewBreach_iff`、`art57_reviewExamples` |

合成回归固定其他事实，分别改变三项第56条情形、上年度/本年度工资数据、单位缴费和零工资：三项情形任一单独成立均满足情形要件；新设单位上年度缺失但本年度有数据时，字面口径 `baseGap` 成立、本年度补位读法可得到基数；单位未缴费或情形不符时缺口不成立；上年度数据为 `some 0` 时基数保留零元而不视为缺失。登记期限回归验证第30日、第31日与经办审核第15日、第16日边界。

工资基数以整数“分”计，`Option Nat` 区分无数据与零工资；第56条第1款三项情形按官方文本建模，其中“法律、法规规定的其他情形”的开放外延由外部核定。未判断津贴发放月数、产假天数、医疗费用目录、本年度补位具体地方口径、第57条第2、3款变更注销及通报程序及其他条款。两项候选解释（严格上年度口径出现基数缺失 vs. 本年度工资补位）均登记为 `unverified`，不进入现行规则集，未自行确定补位规则。新设单位无上年度工资时生育津贴计发基数缺失的线索（`ae8231661021`）**待法学复核**，不擅自认定 `legislativeDefect`/`interpretiveGap`/`constructiveLeave`。
