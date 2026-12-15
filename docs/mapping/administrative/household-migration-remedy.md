---

## 《中华人民共和国户口登记条例》第 10、11、13 条：迁移证件与迁入登记

[《中华人民共和国户口登记条例》](https://flk.npc.gov.cn/)（`cn_04_001`，1958-01-09 施行，核对日期 2026-12-15）。
本案对应法学复核认领 [#444](https://github.com/lean-cn-law/lean-cn-law/issues/444) 与线索 `e422be1afdcd`。第 13 条第 2 款三项分项已按协调者 MCP 更新后的官方现行文本逐字同步为“（一）至（三）”编号。
模块 `CnLaw.Semantics.Administrative.HouseholdRegistration.MigrationCertificate`，命名空间 `CnLaw.Semantics.HouseholdRegistration`。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第 10 条 | 迁出前申报迁出登记、领取迁移证件并注销户口；农村迁往城市须持录用、录取或准予迁入证明之一；迁往边防地区须经常住地县、市、市辖区公安机关批准。 | `moveOutChain_iff`、`ruralToUrbanRequirement_iff`、`borderRequirement_iff` |
| 第 11 条 | 被征集服现役的公民持入伍通知书申报迁出登记并注销户口，本条不发迁移证件。 | `militaryMoveOut_iff` |
| 第 13 条第 1 款 | 到达迁入地后城市三日内、农村十日内申报迁入；持迁移证件者应缴销证件；缺少日期保留未定。 | `migrationWindow_iff`、`migrationWindow_boundary`、`migrationWindow_unknown`、`surrenderChain_iff` |
| 第 13 条第 2 款 | 无迁移证件者仅列举复员转业退伍军人、回国华侨留学生、被释放人员三类凭证基础。普通迁移人遗失迁移证且不属于三类人员时，严格文义下无本条例内申报凭证基础；外部补办规则读法与严格文义读法并列，均为未核验候选。 | `documentRouteLiteral_iff`、`documentRouteWithReissue_iff`、`missingDocument_blocks_literal`、`literal_text_no_route`、`reissue_readings_disagree`、`readingCandidates_pending` |

合成回归：到达日第 50 日时，城市第 53 日仍在三日内、第 54 日逾期；农村第 60 日仍在十日内、第 61 日逾期；到达日或申报日缺失时保留未定。遗失迁移证样本中，无迁移证件、不属于三类列举人员且未持有其他列举证件时，严格文义结果为无本条例内申报凭证基础；若另行提供外部补办规则及补发证件事实，外部补办读法得出可申报，二者在合成样本上给出不同结果。

“三日内/十日内”以到达日与申报日的自然日序号差刻画，具体期间起算、节假日顺延及本人或户主身份须另核。本模块只证明条例明文条件和候选解释差异，不判断条例之外是否存在补办或替代规则，不进入现行规则集，不认定 `legislativeDefect`、`interpretiveGap` 或 `constructiveLeave`。请复核迁移证遗失、毁损后的补办路径及第 13 条第 2 款是否为封闭列举。尚未进行独立 Norm 对照与法学复核定性。
