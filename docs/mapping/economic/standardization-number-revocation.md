---

## 《中华人民共和国标准化法》标准编号义务与撤销编号衔接

[《中华人民共和国标准化法》](https://flk.npc.gov.cn/)（2017年11月4日修订，2018年1月1日起施行；全国骨架 `law_id` `cn_05_007`，核对日期 2026-12-15）。
模块 `CnLaw.Semantics.Economic.Standardization.NumberRevocation`，定理前缀 `CnLaw.Semantics.Standardization`。关联[法学复核认领 #445](https://github.com/lean-cn-law/lean-cn-law/issues/445)。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第24条 | 标准存在即触发按编号规则编号的义务；规则制定公布义务仅归国务院标准化行政主管部门。编号义务与规则制定义务各自三态锁定。 | `numberingRule_iff`、`numberingRule_dutyToNumber_iff`、`numberingRule_ruleMakingDuty_iff` |
| 第34条 | 适格机关未依法编号、复审或备案之一成立时，国务院标准化行政主管部门要求说明情况并限期改正。触发分量含三态刻画。 | `explainAndCorrect_iff`、`explainAndCorrect_threeState_iff` |
| 第39条第2款 | 社会团体、企业标准违反第21条第1款或第22条第1款且逾期不改正时，由省级以上部门废止相关标准并公示。责令、废止、公示三个输出分量各自三态锁定，公示直接绑定法定触发事实。 | `standardAbolition_iff`、`standardAbolition_orderDue_iff`、`standardAbolition_abolitionDue_iff_three`、`standardAbolition_publicNoticeDue_iff` |
| 第40条第1款 | 机关标准未编号或未备案且未按第34条改正时，并列撤销编号路径与公告废止未备案标准路径，并保留处分。各输出分量（共同条件、撤销编号、公告废止未备案、处分、可执行撤销）分别三态锁定。 | `agencyStandardRemedy_iff`、`agencyStandardRemedy_condition_iff`、`agencyStandardRemedy_revokeNumberRoute_iff`、`agencyStandardRemedy_abolishUnfiledRoute_iff_three`、`agencyStandardRemedy_disciplineDue_iff`、`agencyStandardRemedy_revokeExecutable_iff` |
| 第42条 | 区分从未编号与有编号但不合规两种文义；依法应编号（宽读含编号不合规、窄读仅限从未编号）、已责令限期改正、届满逾期仍未改正时撤销条件成立并公示，但从无编号情形不存在撤销标的、可执行撤销尚须编号存在，且本条文义无废止标准替代路径；候选解释全部待法学复核。两种读法下撤销、公示、可执行撤销、无标的分支各自三态锁定，公示独立绑定法定触发事实。 | `numberRevocation_iff`、`numberRevocation_orderDue_iff`、`numberRevocation_revocationDue_iff_three`、`numberRevocation_publicNoticeDue_iff`、`numberRevocation_revocationExecutable_iff`、`numberRevocation_noObjectBranch_iff`、`neverNumbered_noObject`、`neverNumbered_beforeDeadline`、`readings_diverge_on_irregular`、`numberRevocation_examples`、`candidates_all_unverified`、`candidate_interpretations_disagree` |

合成回归固定其他事实，分别改变编号存在、限期届满、改正与机关备案欠缺：在所选读法下“依法应编号（宽读含编号不合规、窄读仅限从未编号）、已责令限期改正、届满逾期仍未改正”时撤销与公示同时成立；编号合规且已改正的负对照下撤销与公示均不成立；从未编号且逾期时 `noObjectBranch` 成立而可执行撤销不成立；有编号且逾期时可执行撤销成立；限期未满或已改正时不触发撤销；编号存在与否未核实时保留待定。第40条未备案路径与第42条形成体系对照。公示为独立输出，其定理单独绑定上述法定触发事实，故即便把公示误写为恒否也无法借撤销定理通过。

三值 `FactStatus` 表示外部事实，未知状态不强行肯定或否定。从未编号、编号不合规、责令与改正日期、具体机关身份及是否存在其他配套规范均由外部核定；模型不判断编号规则技术内容、不计算罚款，也不把 `noObjectBranch` 直接定性为立法缺陷、解释空白或立法有意留白。第42条是否存在撤销无标的的规范衔接问题、是否需配套解释或修法明确废止标准/公告失效等替代后果，**待法学复核**；候选解释均未进入现行规则集。
