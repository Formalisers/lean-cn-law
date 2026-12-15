---

## 《反垄断法》第61条：行政垄断的上级机关纠正机制（待法学复核）

[《中华人民共和国反垄断法》](https://flk.npc.gov.cn/)（2022年6月24日修正，2022年8月1日起施行，`cn_05_041`，核对日期 2026-12-15）。
模块 `CnLaw.Semantics.Economic.MarketRegulation.AdministrativeMonopolySuperior`。关联[法学复核认领 #445](https://github.com/lean-cn-law/lean-cn-law/issues/445)。

| 条款 | 核验内容与结论 | 公开定理 |
| --- | --- | --- |
| 第39条（及第61条主体前提） | 行政垄断禁止主体为行政机关或者法律、法规授权的具有管理公共事务职能的组织，条文未排除国务院。第39条违反状态另需滥用行政权力及限定交易行为。 | `monopolySubject_iff`、`art39Violation_iff` |
| 第61条第1款 | 书面报告、责令改正、处分均要求存在「上级机关」；处理建议亦以「有关上级机关」为前提。特别规定成立时排除默认路径。 | `reportAvailable_iff`、`correctionAvailable_iff`、`recommendationAvailable_iff`、`special_displaces_default` |
| 第61条第2款 | 法律、行政法规另有处理规定时依其规定，故默认机制空白仅在无特别规定时成立。 | `defaultMechanismGap_iff`、`special_displaces_default` |
| 第61条层级边界 | 抽象行政层级以0表示顶端，顶端不存在行政层级上级机关；对顶端主体，无特别规定时默认报告、改正和建议路径均不成立，默认机制缺口成立。 | `hierarchy_iff`、`top_level_gap_examples` |
| 第61条「上级机关」解释争点 | 并列两项候选解释：严格文义（仅行政层级上级）与扩张解释（其他有权监督主体可提供纠正路径）。仅在主体与违法行为成立、无特别规定、层级上级缺位而其他监督主体未被否定时发生分歧。两候选均为 `unverified`，不进入现行规则集。 | `superior_candidates_disagree_iff`、`superiorCandidateExamples` |

**合成对照。** 层级0无上级机关且无特别规定时，报告、责令改正和处理建议均否定，默认机制空白成立；特别规定成立转为否定；层级1存在上级机关时空白不成立。候选示例中，层级上级缺位而其他监督主体成立时，严格文义认为空白存在，扩张解释认为已被填补。

**待法学复核。** 「上级机关」能否扩张解释至其他监督主体、国务院作为行政垄断主体时的特别程序安排、以及该空白属于立法瑕疵、解释空白还是有意留白，均待法学复核。模型不将线索 `10b73ace02eb` 作为缺陷入库，也不评价第40至45条具体行为类型。未做独立 Norm 对照。
