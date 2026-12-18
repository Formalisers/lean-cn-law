## 《法治宣传教育法》与《国务院组织法》全法实质规则语义映射

本映射登记宪法相关法部门两部全国性法律剩余全部 **74 条**未建模条文的 Lean 4 形式化语义模型与全称证明，与仓库既有模块衔接，使两部法律均达到 **100% 全法实质语义覆盖**：

1. **[《中华人民共和国国务院组织法》](http://www.npc.gov.cn/npc/c2/kgfb/202403/t20240312_435950.html)**（2024 年 3 月 11 日第十四届全国人民代表大会第二次会议修订通过并公布施行，全国目录 `cn_02_007`）：补齐第 1—13、15—20 条共 **19 条**（衔接既有 [Organization/Authority.lean](../../../CnLaw/Semantics/Constitutional/Organization/Authority.lean) 第 14 条，实现 **20/20** 全法覆盖），拆分为 [OrganizationAndMeetings.lean](../../../CnLaw/Semantics/Constitutional/StateCouncilOrg/OrganizationAndMeetings.lean) 与 [DepartmentsAndGovernance.lean](../../../CnLaw/Semantics/Constitutional/StateCouncilOrg/DepartmentsAndGovernance.lean)。
2. **[《中华人民共和国法治宣传教育法》](http://www.npc.gov.cn/npc/c2/c30834/202509/t20250912_447756.html)**（2025 年 9 月 12 日第十四届全国人民代表大会常务委员会第十七次会议通过，2025 年 11 月 1 日起施行，全国目录 `cn_02_054`）：补齐第 1—6、8—56 条共 **55 条**（衔接既有 [SupervisionAndLiability.lean](../../../CnLaw/Semantics/Constitutional/LegalPublicity/SupervisionAndLiability.lean) 第 7、57—65 条，实现 **65/65** 全法覆盖），拆分为 [GeneralPrinciples.lean](../../../CnLaw/Semantics/Constitutional/LegalPublicity/GeneralPrinciples.lean)、[SocialEducation.lean](../../../CnLaw/Semantics/Constitutional/LegalPublicity/SocialEducation.lean)、[OfficialsAndYouth.lean](../../../CnLaw/Semantics/Constitutional/LegalPublicity/OfficialsAndYouth.lean) 与 [SafeguardsAndMedia.lean](../../../CnLaw/Semantics/Constitutional/LegalPublicity/SafeguardsAndMedia.lean)。

全部 74 条条文引文均已逐字核对国家官方发布文本与固定官方镜像 `lexifina/china-law@8cfb75cf`（零字符偏差），条文覆盖明细见[条文登记分片](../../../data/semantic_coverage/constitutional-legal-publicity-state-council-org.json)。

### 一、《中华人民共和国国务院组织法》（第 1—13、15—20 条）

| 依据 | 核验内容 | 所在模块与代表定理 |
|---|---|---|
| 第 1—3 条 | 立法宗旨与合宪依据；国务院三重宪法定位；坚持党的领导依法行政全面履职与以人民为中心、四型政府（法治/创新/廉洁/服务型政府）建设目标 | `StateCouncilOrg.OrganizationAndMeetings`: `art1_purpose_aligned_established_iff`、`art2_position_iff`、`art3_principles_full_iff` |
| 第 4 条 | 全国人大在会期间向全国人大、闭会期间向全国人大常委会负责并报告工作的会期切换；与常态接受两机关监督的制度对照 | `StateCouncilOrg.OrganizationAndMeetings`: `art4p1_accountable_iff`、`art4_supervision_always_established_vs_reporting_switch` |
| 第 5—6 条 | 2024 版八类组成人员（显性纳入“中国人民银行行长”并与《宪法》第 86 条七类组成人员作精确集合差证明）；总理负责制；副总理/国务委员三通道协助要件；宪法和有关法律双源职权 | `StateCouncilOrg.OrganizationAndMeetings`: `art5_pboc_governor_present_in_organic_law_absent_in_const_art86`、`art5p2_leads_state_council_iff`、`art5p3_deputy_assist_iff`、`art6_power_basis_iff` |
| 第 7—8 条 | 全体会议（8 类）与常务会议（4 类）成员区分；总理唯一召集主持权；重大问题必经全体或常务会议讨论决定（总理办公会议与专题会议不得替代）；主要任务分工与讨论决定事项及时公布及依法保密例外 | `StateCouncilOrg.OrganizationAndMeetings`: `art7_membership_and_chair_iff`、`art7_major_issue_procedure_iff`、`art8_task_and_publication_iff` |
| 第 9—10 条 | 总理签署三类国务院重大文书；秘书长在总理领导下处理日常工作、副秘书长若干人（≥ 1）协助及办公厅设立领导 | `StateCouncilOrg.OrganizationAndMeetings`: `art9_premier_signing_iff`、`art10_daily_work_and_office_iff`、`art10_deputy_assistance_iff` |
| 第 11 条 | 组成部门设立、撤销或合并须经总理提出、全国人大（闭会期间常委会）决定并由全国人大或常委会公布之三阶段链条 | `StateCouncilOrg.DepartmentsAndGovernance`: `art11_dept_change_full_iff` |
| 第 12—13 条 | 组成部门精确职数（正职严格 1 人、副职 2—4 人、仅委员会可设委员 5—10 人；总职数非设委员 `3..5`、设委员 `8..15`）及首长负责制与五类副职国务院任免；直属机构与办事机构每机构负责人 2—5 人由国务院任免（与第 12 条最低 3 人形成精确算术对照） | `StateCouncilOrg.DepartmentsAndGovernance`: `art12p1_staffing_valid_iff`、`art12p1_total_headcount_bounds`、`art12p1_boundary_rejections`、`art12p2_dept_governance_full_iff`、`art12p3_appointment_iff`、`art13_agency_full_iff`、`art12_vs_art13_minimum_leadership_contrast` |
| 第 15—19 条 | 统一领导全国地方各级国家行政机关（排除非行政国家机关）；科学民主依法决策与执行评估；行政复议/备案审查/执法监督/政府督查四项核心监督与政务公开；组成人员七项纪律规范；组成部门/直属机构/办事机构四项协同职责 | `StateCouncilOrg.DepartmentsAndGovernance`: `art15_unified_leadership_iff`、`art16_decision_full_iff`、`art17_supervision_iff`、`art18_member_conduct_iff`、`art19_coordination_iff` |
| 第 20 条 | 2024 年 3 月 11 日公布即施行之 `CnLaw.TimePeriod.Ymd` 精确公历边界（`2024-03-10` 未施行、`2024-03-11` 施行、非法公历日期 `2024-02-30` 返回 `none`） | `StateCouncilOrg.DepartmentsAndGovernance`: `art20_effective_date_iff`、`art20_effective_date_boundaries` |

### 二、《中华人民共和国法治宣传教育法》（第 1—6、8—56 条）

| 依据 | 核验内容 | 所在模块与代表定理 |
|---|---|---|
| 第 1—6 条 | 立法宗旨、指导思想与五方工作机制；公民终身法治教育三大体系；六项主要内容（保留第（六）项开放兜底）；国家与省级两级规划编制层级（排除省以下强制编规划） | `LegalPublicity.GeneralPrinciples`: `art1_purpose_alignment_iff`、`art2_guiding_compliance_iff`、`art3_framework_full_iff`、`art4_lifelong_system_iff`、`art5_statutory_content_iff`、`art6_planning_full_iff` |
| 第 8—12 条 | 五类法定职责主体与三类鼓励支持主体二分（并衔接既有第 57 条证明无特别法定义务的鼓励对象不触发普法提示）；“谁执法谁普法”责任制；涉外普法与国际交流；三项合规底线（衔接第 62 条不良社会影响门槛）；显著成绩表彰奖励 | `LegalPublicity.GeneralPrinciples`: `art8_actor_classification_iff`、`art8p2_encouraged_actor_exempt_from_art57_prompt`、`art9_responsibility_system_iff`、`art10_foreign_related_iff`、`art11_compliance_iff`、`art12_commendation_iff` |
| 第 13—19 条 | 每年 12 月 4 日国家宪法日之 `CnLaw.TimePeriod.Ymd` 精确公历判定（含非法日期 `none` 与邻日反例）；宪法与港澳特区基本法双重宣教；国家安全与全民普法；立法、行政与监察审判检察全过程普法 | `LegalPublicity.SocialEducation`: `art13_constitution_day_iff`、`art14_sar_education_iff`、`art15_national_security_iff`、`art16_mass_publicity_iff`、`art17_legislative_publicity_iff`、`art18_admin_publicity_iff`、`art19_case_handling_iff` |
| 第 20—24 条 | 民族事务、宗教事务、网信电信公安网络普法、四类突发事件应对普法；第 24 条精准范围对照——第 1 款覆盖老年人/残疾人/进城务工人员，第 2 款附条件无障碍交流义务严格限定于老年人与残疾人（不含进城务工人员） | `LegalPublicity.SocialEducation`: `art20_ethnic_affairs_iff`、`art21_religious_affairs_iff`、`art22_cyber_publicity_iff`、`art23_emergency_publicity_iff`、`art24_vulnerable_groups_full_iff` |
| 第 25—32 条 | 各级人民政府（含乡镇级，与第 7、45、55 条县级以上门槛对照）基层与新经济普法；六类群团组织“应当”职责对照行业协会/一般企业/法律服务；第 31 条公共场所/网络服务提供者/金融机构特别强制义务升格（相对第 8 条第 2 款特别法优先）；第 32 条境外投资与出境人员双法遵守引导 | `LegalPublicity.SocialEducation`: `art25_all_levels_including_township_iff`、`art26_new_economy_iff`、`art27_mass_org_duty_iff`、`art28_industry_association_iff`、`art29_enterprise_education_iff`、`art30_legal_service_iff`、`art31_operator_duty_full_iff`、`art8_vs_art31_enterprise_special_mandatory_override`、`art32_outbound_publicity_iff` |
| 第 33—38 条 | 国家工作人员宪法学习与宣誓、带头守法五项能力、录用考试必含法律知识、所在单位日常学法与培训规划；严格区分领导干部专属的应知应会动态清单（第 37 条）与年度述职（第 38 条）制度 | `LegalPublicity.OfficialsAndYouth`: `art33_constitution_duty_full_iff`、`art34_exemplary_duty_iff`、`art35_recruitment_exam_iff`、`art36_daily_study_and_training_iff`、`art37_cadre_list_full_iff`、`art38_annual_report_full_iff` |
| 第 39—44 条 | 青少年四方协同与教育行政部门教材评价/专兼职师资职责；第 41 条精准区分各级各类学校普遍义务、中小学校法治副校长与受培胜任教师强制义务（专业培养或专门培训析取 ∧ 胜任合取）以及“可以聘任校外法治辅导员”非强制许可；外部机关律协支持、监护人家庭教育与网络未成年人保护 | `LegalPublicity.OfficialsAndYouth`: `art39_youth_synergy_iff`、`art40_education_dept_full_iff`、`art41_school_duties_full_iff`、`art41_overall_compliance_iff`、`art42_school_support_iff`、`art43_guardian_duty_iff`、`art44_minor_cyber_protection_iff` |
| 第 45—56 条 | 县级以上政府总体部署/文化遗产/文化场所建设/本级预算（排除乡镇）；司法行政部门人才培养、专家库讲师团强制建设（对照其他部门“可以根据需要”任意性权限）、文化场所名录公布与规划评估结果公布；新闻媒体与网络服务提供者公益普法；精准普法力戒形式主义、内容准确清楚底线与三轨经费保障 | `LegalPublicity.SafeguardsAndMedia`: `art45_overall_deployment_iff`、`art46_talent_full_iff`、`art47_expert_pool_full_iff`、`art48_theory_and_talent_iff`、`art49_media_duty_iff`、`art50_culture_construction_iff`、`art51_cultural_heritage_iff`、`art52_cultural_venues_full_iff`、`art53_targeted_effectiveness_iff`、`art54_innovation_and_accuracy_iff`、`art55_funding_iff`、`art56_plan_evaluation_full_iff` |

### 三、关键跨条对照与边界说明（供法学复核）

1. **《国务院组织法》第 5 条第 1 款与《宪法》第 86 条组成人员范围差异（组织法细化 / 立法有意制度设计）**：2024 年修订的《国务院组织法》第 5 条第 1 款明列 8 类国务院组成人员（含“中国人民银行行长”），而《宪法》第 86 条明列 7 类，未单列中国人民银行行长。`art5_pboc_governor_present_in_organic_law_absent_in_const_art86` 对此结构差异作精确形式化证明。
2. **《国务院组织法》第 12 条与第 13 条领导职数下限差异（立法有意制度设计）**：第 12 条第 1 款组成部门须设正职 1 人且副职 2—4 人（正副职合计至少 3 人，委员会设委员时合计 8—15 人），而第 13 条直属机构与办事机构每机构设负责人 2—5 人，允许 2 人配置（`art12_vs_art13_minimum_leadership_contrast`）。
3. **《法治宣传教育法》第 8 条第 2 款与第 31 条企业义务特别法升格**：一般企业归属第 8 条第 2 款鼓励支持对象（不触发第 57 条普法提示），但属于第 31 条公共场所经营管理者、网络服务提供者或金融机构的企业承担明确“应当依法”特别强制普法义务（`art8_vs_art31_enterprise_special_mandatory_override`）。
4. **《法治宣传教育法》多层次主体与权限区分**：乡镇级人民政府依第 25、26 条承担基层及新经济普法职责，但排除在第 7 条司法行政主管权及第 45、51、52、55 条县级以上政府专属义务之外；第 41 条“可以聘任校外法治辅导员”与第 47 条其他部门“可以根据需要”建设专家库均严格按任意性规范建模，不将许可误编码为强制义务。
