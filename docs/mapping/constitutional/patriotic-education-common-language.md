## 《爱国主义教育法》与《国家通用语言文字法》全法语义补齐映射

本专题在不改动既有模块与既有覆盖分片的前提下，补齐两部宪法相关法尚未登记的全部 53 条实质语义模型与纯内核定理，使两部法律均实现 100% 全法覆盖：

1. **[《中华人民共和国爱国主义教育法》](http://www.npc.gov.cn/npc/c2/c30834/202310/t20231024_432535.html)**（`cn_02_053`，2023-10-24 通过，2024-01-01 施行，共 5 章 40 条）：在既有 `PatrioticEducation.ProhibitionsAndLiability`（第 30、37 至 40 条，5 条）基础上，新增三个模块补齐其余全部 35 条（第 1 至 29、31 至 36 条），合计 **40/40 条**。
2. **[《中华人民共和国国家通用语言文字法》](http://www.npc.gov.cn/npc/c2/c30834/202512/t20251227_450731.html)**（`cn_02_036`，2025-12-27 修订，2026-01-01 施行，共 5 章 32 条）：在既有 `CommonLanguage.SectorStandards`（第 10 至 14、17、21 条，7 条）与 `CommonLanguage.UsageAndLiability`（第 15、16、18、19、29 至 31 条，7 条）基础上，新增两个模块补齐其余全部 18 条（第 1 至 9、20、22 至 28、32 条），合计 **32/32 条**。

所引法条原文逐字核对自固定官方镜像 `lexifina/china-law@8cfb75cf`（路径 `法律/爱国主义教育法`、`法律/国家通用语言文字法`），并与全国骨架 `CnLawNational.S.Constitutional.S053`、`S036` 条款数及施行日一致。

### 一、模块结构与条款覆盖总览

| 法律与模块 | 新增覆盖条款 | 核心建模内容 | 代表公开定理 |
| --- | --- | --- | --- |
| `PatrioticEducation.GeneralPrinciples` | `cn_02_053` 第 1 至 10 条 | 立法目的与宪法依据、全体人民普遍覆盖、指导思想与核心统一、党的领导与四维工作格局、四组工作原则、九项主要内容及第（九）项实质精神前提、“五个认同”、文化传承、理性包容开放边界、公历 10 月 1 日国庆日 fail-closed 核验 | `art1_purpose_requires_constitutional_basis`、`art6_item9_requires_patriotic_spirit`、`art7_five_identifications_iff`、`art9_exclusionary_conduct_fails`、`art10_national_day_calendar_boundary` |
| `PatrioticEducation.DutiesAndActors` | `cn_02_053` 第 11 至 23 条 | 中央主管部门与中央国家机关职责范围、地方分级部门与军队武警双依据、十一类群团组织、法治安全国防教育、学校与其他教育机构职责分化、课堂与校外实践、监护人家庭教育职责（及与第 39 条单位处分边界）、公职人员教育、企事业单位两层分化、基层政府与自治组织、社会团体、宗教界“鼓励支持”模态分化、港澳台及海外侨胞三款分流 | `art12_county_threshold_and_military_dual_basis`、`art15_school_vs_other_institution`、`art17_guardian_outside_art39_unit_scope`、`art19_two_tier_unit_boundary`、`art22_encouragement_vs_mandatory_duty` |
| `PatrioticEducation.ImplementationAndSupport` | `cn_02_053` 第 24 至 29、31 至 36 条 | 中央和省级统筹创新、县级以上红色资源与历史文化遗产保护、爱国主义教育基地与七类公共文化场馆、功勋荣誉表彰、重要纪念日与四类纪念仪式、传统与现代节日活动、传统媒体与网络信息服务提供者、依法社会参与与表彰奖励、基地中央专属认定制度 vs 各级政府免费开放保障、七类文艺作品与青少年读物动漫开发、四级行政层级权限阶梯 | `art24_central_provincial_only`、`art25_county_threshold_both_paragraphs`、`art28_county_and_ritual_required`、`art34_central_designation_vs_all_level_free_opening`、`art12_art24_art25_art34_tier_asymmetry` |
| `CommonLanguage.GeneralPrinciples` | `cn_02_036` 第 1 至 9 条 | 立法目的与宪法依据、普通话和规范汉字法定定义、国家推广普及、公民学习使用权与普遍禁妨碍、党的领导与“五个有利于”、含数智化建设的五项国家职能、县级以上规划预算 vs 各级推广及三类重点地区、突出贡献表彰与“每年9月的第三周”双口径日历分歧、各民族语言文字自由及跨法依据 | `art2_definition_iff`、`art4_obstruction_violation_iff`、`art7_county_budget_vs_all_level_promotion`、`art8_publicity_week_disagreeOn_2026`、`art9_minority_language_iff` |
| `CommonLanguage.PinyinSupervisionAndEffective` | `cn_02_036` 第 20、22 至 28、32 条 | 《汉语拼音方案》拼写注音/罗马字母拼写与初等教育教学、国际中文教育、国务院语言文字部门与各部门本系统本行业管理、地方本行政区域管理监督、县级以上市场监管四类对象及与第 15 条范围不对称、普通话测试等级标准专属颁布、外国专有名词与科技术语译名审定、社会监督投诉举报与第二章范围及无日数上限边界、2026 年 1 月 1 日施行日历边界 | `art20_pinyin_domains_and_elementary_boundary`、`art15_art25_market_regulation_scope_asymmetry`、`art26_exclusive_promulgation_boundary`、`art28_chapter2_scope_and_deadline_gap`、`art32_effective_date_boundary` |

### 二、已用纯内核证明的待法学复核跨条边界与解释分歧

所有边界与分歧均忠实依官方条文建立，不擅自增删法定前提，最终性质（立法技术瑕疵、待补解释空白或立法有意留白）留交法学专家独立复核：

1. **《国家通用语言文字法》第 8 条第 2 款：“每年9月的第三周”公历周次计算口径分歧**（`art8_publicity_week_disagreeOn_2026`）
   - 原文规定“每年9月的第三周为国家通用语言文字推广普及宣传周”，但未明示周次起算规则。在施行首年 2026 年（9 月 1 日为星期二），按周一至周日自然周含首残周口径（`mondayCalendarWeek`），2026-09-14（周一）落入第 3 周而 2026-09-21 落入第 4 周；按月内每 7 日分块口径（`ordinalSevenDayBlock`，15 至 21 日为第 3 周），两日结论恰好相反。两种读法均以 `status := .unverified` 并列登记为 `Interpretation.Candidate`，实务中依赖教育部、国家语委年度通知确定具体起止日（待复核归类为 `interpretiveGap`）。
2. **《国家通用语言文字法》第 15 条 vs 第 25 条：市场监管部门对象范围不对称**（`art15_art25_market_regulation_scope_asymmetry`）
   - 第 15 条第（四）（五）项将“招牌、广告”与“企业事业组织名称”均纳入基本用语用字义务，而第 25 条明确授予县级以上市场监督管理部门监管的对象为“企业名称”“商品的名称、包装、说明”与“广告”，字面未涵盖“事业组织名称”与“招牌”（实务中依第 30 条由住房城乡建设、事业单位登记管理等其他部门依据各自职责分担，待复核归类为 `constructiveLeave` 职责分工）。
3. **《国家通用语言文字法》第 28 条 vs 第 4 条：投诉举报条款的“第二章”字面边界与无固定处理日数上限**（`art28_chapter2_scope_and_deadline_gap`）
   - 第 28 条将公民、组织投诉举报与接件机关“按照规定及时处理”的适用前提限定为“违反本法第二章有关规定”，未直接涵括第一章第 4 条第 1 款妨碍公民学习使用行为（后者法律责任见第 31 条）；且“及时处理”未在本法设定固定日数上限，转致“按照规定”配套规范（待复核归类为 `interpretiveGap` / `constructiveLeave`）。
4. **《爱国主义教育法》第 17 条 vs 第 39 条：自然人监护人家庭教育职责与部门单位处分轨道分离**（`art17_guardian_outside_art39_unit_scope`）
   - 第 17 条对未成年人父母或其他监护人设明文“应当”职责，但第 39 条仅对“负有爱国主义教育职责的部门、单位”的不履职行为规定处分责任，自然人监护人不落入第 39 条主体范围，呈现倡导性家庭教育职责与行政处分轨道的显性分离（待复核归类为 `constructiveLeave`，家庭教育指导衔接家庭教育促进法）。
5. **《爱国主义教育法》第 12、24、25、28、34 条：四级行政层级职权阶梯与第 22 条鼓励支持模态边界**（`art12_art24_art25_art34_tier_asymmetry`、`art22_encouragement_vs_mandatory_duty`）
   - 精确刻画中央专属（第 34 条第 1 款基地认定制度）、中央和省级（第 24 条统筹创新）、县级以上（第 12 条第 2 款、第 25 条、第 28 条）与各级政府（第 34 条第 2 款免费开放保障）四重权限边界，以及第 22 条宗教界“国家鼓励和支持”与第 15 至 21 条“应当”强制职责的规范模态区分。

### 三、计算口径与既有模块隔离说明

- **三态事实逻辑**：全量规则采用 `CnLaw.Organization.FactStatus`，未核定事实（`.undetermined`）不静默折算为否定，亦不丢弃已声明输入参数。
- **公历精确日期**：`cn_02_053` 第 10 条、`cn_02_036` 第 8 条第 2 款与第 32 条均采用 `CnLaw.Kernel.TimePeriod.Ymd`，非法公历日期一律 fail-closed 返回 `.undetermined`；农历节日与秋分节气（`cn_02_053` 第 29 条）与 2014 年全国人大常委会决定确立的纪念日日期（第 28 条）均不作公历硬编码近似。
- **既有模块零改动**：未修改 `PatrioticEducation/ProhibitionsAndLiability.lean`、`CommonLanguage/SectorStandards.lean`、`CommonLanguage/UsageAndLiability.lean` 及既有覆盖分片 `patriotic-education.json`、`common-language.json`、`common-language-sector-standards.json`。
