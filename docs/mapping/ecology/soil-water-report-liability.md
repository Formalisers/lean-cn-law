---

## 《中华人民共和国水土保持法》监测上报义务与法律责任衔接

[《中华人民共和国水土保持法》](https://flk.npc.gov.cn/)（2010年12月25日修订，2011年3月1日起施行；全国骨架 `law_id` `cn_07_009`，核对日期 2026-12-15）。
模块 `CnLaw.Semantics.Ecology.SoilWaterConservation.ReportLiability`，定理前缀 `CnLaw.Semantics.SoilWaterConservation`。关联[法学复核认领 #447](https://github.com/lean-cn-law/lean-cn-law/issues/447)。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第41条第1款 | 可能造成严重水土流失的大中型生产建设项目触发监测与定期上报义务；自行监测或委托有资质机构任一满足且定期上报即无违反；未监测或未上报分别构成违反。 | `art41Breach_iff`、`art41_duty_boundaries`、`art41_gap_without_harm`、`monitoringExamples` |
| 第41条第2款 | 从事水土保持监测活动须遵守国家有关技术标准、规范和规程，保证监测质量。 | `art41Quality_iff` |
| 第43条 | 县级以上人民政府水行政主管部门负责监督检查，仅主体范围，不自动推出处罚。 | `supervisionAuthority_iff` |
| 第45条第2款 | 受检单位或个人须配合、如实报告、提供资料；任一义务否定且受检查即构成违反。 | `inspectionCooperation_iff` |
| 第47条 | 主管部门工作人员未依法履职时给予处分，对象限于机关责任人员。 | `staffDiscipline_iff` |
| 第56条 | 造成水土流失而不治理的责令限期治理；逾期仍不治理可代为治理并由违法行为人承担费用。 | `art56_order_iff`、`art56_substitute_iff`、`harm_triggers_art56` |
| 第58条 | 违反本法造成水土流失危害的承担民事责任；治安违法或犯罪另按相应责任处理。 | `art58_civil_iff` |

合成回归固定其他事实，分别改变项目条件、监测路径、上报、技术标准、检查配合、机关人员身份与水土流失危害：仅未监测未上报且无危害、非机关人员时，第41条违反成立而第47条处分、第56条责令治理、第58条民事责任均不触发，`art41AdministrativeGap` 成立；满足任一监测路径并定期上报即无监测违反；造成水土流失且不治理时第56条责令治理触发。

全部要件以三值 `FactStatus` 表示，“可能造成严重水土流失”“大中型生产建设项目”“危害”等外部核定，不自行设阈值。任务提供的法源文本中第48至55、57条及第53条各项未完整列出，故本模块不从未列明条文推断具体处罚清单；不判断其他法律、行政法规、地方性法规或规章是否另设监测上报处罚。两项候选解释（本法已建模责任条款内无直接制裁 vs. 配套规范补充）均登记为 `unverified`，不进入现行规则集。第41条监测上报义务在本法已建模责任条款内缺少直接行政罚则的线索（`7857013425d7`）**待法学复核**，不擅自认定 `legislativeDefect`/`interpretiveGap`/`constructiveLeave`。
