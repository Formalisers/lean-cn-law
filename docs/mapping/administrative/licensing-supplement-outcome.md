---

## 《中华人民共和国行政许可法》第 32、82 条：补正逾期或补正后仍不齐的受理处理

[《中华人民共和国行政许可法》](https://flk.npc.gov.cn/)（`cn_04_043`，2019-04-23 施行，核对日期 2026-12-15）。
本案对应法学复核认领 [#444](https://github.com/lean-cn-law/lean-cn-law/issues/444) 与线索 `a7ae4c60bb87`。
模块 `CnLaw.Semantics.Administrative.Licensing.SupplementOutcome`，命名空间 `CnLaw.Semantics.Licensing.SupplementOutcome`。
任务提供的全国骨架文本第 32 条仅保留引言与末款，印刷分项（一）至（六）缺漏；本模块不编造缺失引文，只以可逐字核对的引言、末款及线索摘要所述处理路径建模，分项的独立结构核对留待语料复核。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第 82 条 | 行政许可期限以工作日计算，不含法定节假日；以工作日序号比较期限，缺失日期保留未定；五工作日末日与次日为端点。 | `withinWorkingDays_iff`、`withinWorkingDays_unknown`、`withinWorkingDays_boundary` |
| 第 32 条第 2 款 | 已作出受理或不予受理处理时应出具加盖专用印章并注明日期的书面凭证；未作处理时不直接由此款触发。 | `receiptChain_iff` |
| 第 32 条 | 属于职权且材料齐全或已按期告知并按要求补齐全部材料时应受理；逾期不告知产生拟制受理；不属于职权时不予受理。已按期告知、补正期限届满仍不齐或逾期未补正时，上述三种明文出口均不成立。字面无出口读法与体系完整存在处理读法并列，均为未核验候选。 | `noticeTimely_iff`、`noticeMissed_silence_iff`、`acceptDuty_iff`、`deemedAcceptance_iff`、`refusalDuty_iff`、`gap_no_statutory_outcome`、`supplement_failure_no_outcome`、`silence_deemed_acceptance`、`supplement_readings_disagree`、`readingCandidates_pending` |

合成回归：收件工作日第 10 日、第一次告知日第 12 日、观察日第 20 日，补正期限届满而申请人未补齐材料时，受理义务、拟制受理与不予受理均为否定，形成无明文处理出口状态。收件日第 10 日未告知，第 15 日仍在五工作日内不触发拟制受理，第 16 日触发拟制受理。第 32 条第 2 款在作出处理而未出具凭证时义务不满足；五工作日端点在第 15 日与第 16 日分别通过和越界。两项候选解释均标为 `unverified`，不进入现行规则集。

日期以不含法定节假日的工作日序号表示，起算、顺延及实际收件与告知事实须另核。本模块只证明第 32 条明文处理路径的逻辑结构与候选解释差异，不判断应采何种补充处理，不认定 `legislativeDefect`、`interpretiveGap` 或 `constructiveLeave`。请复核第 32 条印刷分项原文、补正后仍不齐或逾期不补正时的法定出口及申请人救济途径。尚未进行独立 Norm 对照与法学复核定性。
