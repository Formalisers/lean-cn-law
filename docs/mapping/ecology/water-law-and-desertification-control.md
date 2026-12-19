## 《水法》与《防沙治沙法》全法条文建模、边界核验与责任衔接

本专题补齐两部生态环境领域基础法律尚未覆盖的全部条文，并与既有模型严格隔离、不重复改写既有文件：

- [《中华人民共和国水法》](https://www.mee.gov.cn/ywgz/fgbz/fl/201610/t20161008_365107.shtml)（`cn_07_007`）：采用 2016-07-02 修正施行文本（共 82 条）。既有专题已覆盖第 53、67、71 条，本次新增覆盖其余全部 79 条（第 1–52、54–66、68–70、72–82 条），共 7 个模块、98 条公开定理。
- [《中华人民共和国防沙治沙法》](https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673626.shtml)（`cn_07_012`）：采用 2018-10-26 修正施行文本（共 47 条）。既有专题已覆盖第 10、15–17、20–22、24–29、34–35、37–44 条，本次新增覆盖其余全部 24 条（第 1–9、11–14、18–19、23、30–33、36、45–47 条），共 2 个模块、31 条公开定理。

所有法条引文均逐字核对自仓库固定官方镜像（`lexifina/china-law@8cfb75cfc5`）。事实条件统一采用 `FactStatus` 三值语义，未查明或存在冲突的事实保留未定，不推定为合规或否定；金额统一以非负整数「分」表示，比例与滞纳金采用整数交叉相乘精确计算；跨法废止临界日期与留存施行日采用公历 `Ymd` 精确比较，杜绝固定天数近似。

### 一、《中华人民共和国水法》模块与关键边界（79 条）

| 模块 | 覆盖条款 | 核心规则与关键边界 | 代表定理 |
| --- | --- | --- | --- |
| `CnLaw.Semantics.Ecology.WaterLaw.GeneralAndGovernance` | 第 1–13 条 | 领域与地表水/地下水范围；国家所有权与农村集体水塘、自建自管水库使用权（须同时满足修建和管理两项要件）；取水许可与农村集体水塘水库但书；流域管理与行政区域管理分级职权 | `art2_scope_iff`, `art3_reservoir_requires_both_built_and_managed`, `art7_permit_and_exemption_iff`, `art12_competence_spec` |
| `CnLaw.Semantics.Ecology.WaterLaw.Planning` | 第 14–19 条 | 四类流域/区域规划分类；区域专业规划须双重服从流域规划与综合规划；五条规划编制审核批准备案路线；修改须经原编制程序与原批准机关；重要/跨省江河水工程须流域管理机构签署规划同意书，地方同意书不能替代 | `art15_regional_specialized_double_subordination`, `art17_approval_routes_spec`, `art18_modification_lock_iff`, `art19_local_consent_insufficient_on_cross_provincial` |
| `CnLaw.Semantics.Ecology.WaterLaw.Development` | 第 20–31 条 | 城乡居民生活用水优先及干旱半干旱地区生态用水；跨流域调水四要件；缺水地区限制城市规模与高耗水项目；农村集体修建水库审批；永久拦河闸坝过鱼过船过木及经批准补救后仍须妥善安排施工蓄水期；违反规划治理责任与疏干排水补救补偿 | `art21_priority_iff`, `art25_rural_water_spec`, `art27_dam_requires_arrangement_even_with_approved_remedy`, `art31_liability_spec` |
| `CnLaw.Semantics.Ecology.WaterLaw.Protection` | 第 32–43 条 | 水功能区划分级审批、纳污能力与水质超标双线报告通报（对照 2018 年机构改革前后环保/生态环境部门称谓）；排污口禁令与双部门同意审批；涉河工程损坏原有水工程补偿及「违法工程除外」但书；围湖造地绝对禁止与围垦河道四步审批例外之不对称规则；水工程保护范围四类危害活动禁令 | `art32_agency_name_candidates_disagree`, `art34_outlet_rules_spec`, `art38_illegal_facility_carveout`, `art40_lake_vs_riverbed_asymmetry`, `art43_protection_violation_iff` |
| `CnLaw.Semantics.Ecology.WaterLaw.AllocationAndConservation` | 第 44–52、54–55 条 | 两级水中长期供求规划；跨省/省内水量分配与旱情预案及边界河流项目批准；年度用水总量控制边界；直接取水许可与水资源费义务及与第 7 条集体水塘水库除外的体系衔接分歧；超定额累进加价精确边界；淘汰名录经营性使用停止义务；第 52 条城市人民政府推广节水器具、降漏失率、加强污水集中处理及鼓励再生水四项义务全称等式（域内精确等于四项三态合取，非城市或未知主体对任意措施均返回未定）；供水四项定价原则 | `art47_total_and_quota_eq`, `art48_art7_exemption_divergence`, `art49_metering_and_surcharge_eq`, `art51_industrial_and_phaseout_eq`, `art52_urban_saving_out_of_scope_eq`, `art52_urban_saving_in_scope_eq`, `art52_urban_saving_iff`, `art55_water_fee_and_pricing_iff` |
| `CnLaw.Semantics.Ecology.WaterLaw.DisputesAndSupervision` | 第 56–63 条 | 跨行政区域水事纠纷裁决与交界禁建/现状冻结；单位与个人水事纠纷调解非起诉前置（可直接民事诉讼）及现状冻结；临时处置措施服从义务；四项水政监督检查措施、配合义务、亮证义务与上级责令改正 | `art56_freeze_violation_iff`, `art57_direct_suit_without_mediation`, `art60_power_authorized_iff`, `art62_credential_duty_iff` |
| `CnLaw.Semantics.Ecology.WaterLaw.LiabilityAndSupplementary` | 第 64–66、68–70、72–82 条 | 公职渎职刑责与处分分流；第 65 条三款罚款边界及第 2 款/第 3 款「并处」作用域分歧与轻重倒挂；第 66、68、69、72 条各分量及罚款两端全称等式与第 69 条第（一）项无证主体吊销许可证错配；第 70 条按日千分之二无封顶滞纳金第 500/501 日超越本金与部分滞纳计罚悬崖；第 73 条非罪字面沉默全称等式与第 75 条跨区限域；第 78 条国际条约优先与保留条款；第 81 条第 2 款 2026-08-15 废止边界与第 82 条原施行日留存 | `art65_p2_vs_p3_penalty_inversion_under_chained_reading`, `art66_sanction_eq`, `art69_withdrawal_sanction_eq`, `art69_unapproved_serious_revocation_mismatch`, `art70_day500_parity_and_day501_exceeds_principal`, `art70_partial_payment_fine_base_disjoint`, `art72_liability_eq`, `art73_embezzlement_eq`, `art81_water_pollution_repeal_boundary` |

### 二、《中华人民共和国防沙治沙法》模块与关键边界（24 条）

| 模块 | 覆盖条款 | 核心规则与关键边界 | 代表定理 |
| --- | --- | --- | --- |
| `CnLaw.Semantics.Ecology.DesertificationControl.GovernanceAndPlanning` | 第 1–9、11–14、18–19 条 | 立法目的与第 2 条四项输出（第 1 款适用、第 2 款广义输入对应、第 3 款主要因人类不合理活动且形成流沙之法定限缩、第 4 款含独立趋势地与全国规划范围之沙化土地）的全称等式及肯定/否定/未定对照（注：第 2 款广义标记属外部输入，不反推纯气候情形之法理涵摄）；七项工作原则；政府纳入计划与人大报告；土地使用人防沙与治沙双层义务；表彰与重奖两档；三级规划及原批准机关修改锁；封禁保护区仅得由全国或省级规划确定（市县无权单设）；双线监测报告；草原以产草量确定载畜量精确上限；流域水资源规划兼顾植被保护用水 | `art2_p1_applicability_eq`, `art2_p2_general_input_eq`, `art2_p3_statutory_narrowing_eq`, `art2_p4_planned_land_scope_eq`, `art2_general_vs_statutory_desertification_separation`, `art3_all_principles_iff`, `art11_modification_lock_iff`, `art12_municipal_county_cannot_set_closed_zone`, `art18_carrying_capacity_edges`, `art19_water_vegetation_iff` |
| `CnLaw.Semantics.Ecology.DesertificationControl.MeasuresAndLiability` | 第 23、30–33、36、45–47 条 | 四类植被恢复开放措施；已沙化土地八类沿线周边区域单位治理责任制全称等式；农村集体集中治理自愿前提与补偿全称等式；财政项目预算与七类项目子项目；投资防沙治沙两阶段税收优惠不对称全称等式（投资阶段强制免征各种税收 vs 取得一定收益后裁量免征或减征，阶段未明未定）；六大科研优惠领域；第 45 条监督管理人员非罪渎职字面空白与候选解释分歧；第 46 条六部有关法律闭合枚举与 2026-08-15《环境保护法》废止临界日；第 47 条原施行日留存区分 | `art23_restoration_iff`, `art30_unit_responsibility_eq`, `art31_collective_centralized_treatment_eq`, `art33_tax_preference_eq`, `art33_mandatory_vs_discretionary_tax_split`, `art45_non_criminal_gap_and_candidate_disagreement`, `art46_environmental_law_repeal_boundary` |

### 三、显性证明的规范张力、待复核分歧与跨法线索

全部候选解释均保持未核验状态（不预设采纳结论），仅用纯内核严格证成前提与分歧条件，交由法学复核定性：

1. **《水法》第 65 条第 2 款与第 3 款的「并处」作用域分歧与轻重倒挂**：第 2 款（未经同意擅自修建）将「并处一万元以上十万元以下罚款」置于两段「逾期不补办→逾期不拆除→强行拆除」之后；而第 3 款（虽经同意但未按要求修建）直接触发强制罚款。按链式字面读法，未经同意但按期补办或拆除者免于罚款，反轻于获同意但施工偏差者（`art65_p2_vs_p3_penalty_inversion_under_chained_reading`、`art65_p2_candidates_disagree`）。
2. **《水法》第 70 条按日千分之二无封顶滞纳金与《行政强制法》第 45 条第 2 款冲突及部分滞纳计罚悬崖**：第 70 条字面未设滞纳金上限，在滞纳第 500 日恰好等于本金（100%），自第 501 日起对任意正欠费额均严格超过本金，与《行政强制法》第 45 条第 2 款本金封顶规则产生分歧（`art70_day500_parity_and_day501_exceeds_principal`）；此外，部分欠缴时字面以「应缴或者补缴水资源费」全额计罚 1 至 5 倍，与按「滞纳部分」计罚 1 至 5 倍在欠缴比例较低时区间完全不相交（`art70_partial_payment_fine_base_disjoint`）。
3. **《水法》第 69 条第（一）项与吊销许可证作用域错配**：无证擅自取水即便情节严重，亦缺乏针对该行为可吊销的取水许可证标的（`art69_unapproved_serious_revocation_mismatch`）；另第 48 条第 1 款未重述第 7 条农村集体水塘水库但书，孤立适用与体系合并第 7 条在农村集体成员取集体水库水灌溉场景下结论相反（`art48_art7_exemption_divergence`）。
4. **《水法》第 32、34 条机构改革旧称沿用与第 81 条第 2 款、《防沙治沙法》第 46 条跨法废止引用**：第 32、34 条仍称「环境保护行政主管部门」（2018 年机构改革后由生态环境主管部门承继），模型保留字面与职能承继两项候选对照（`art32_agency_name_candidates_disagree`、`art34_outlet_rules_spec`）；《水法》第 81 条第 2 款援引《水污染防治法》、《防沙治沙法》第 46 条援引《环境保护法》，二法均自 2026-08-15 起依《生态环境法典》第 1242 条废止，模型以 `Ymd` 证出 2026-08-14 与 2026-08-15 临界日切换（`art81_water_pollution_repeal_boundary`、`art46_environmental_law_repeal_boundary`）。
5. **非罪字面沉默对照**：《水法》第 73 条与《防沙治沙法》第 45 条均仅规定「构成犯罪的，依法追究刑事责任」，未像《水法》第 64、72、74 条或《防沙治沙法》第 44 条那样在本条内明列「尚不够刑事处罚」的行政处分或行政处罚分支（`art73_non_criminal_literal_silence`、`art45_non_criminal_gap_and_candidate_disagreement`），实务须另查治安管理处罚法、公职人员政务处分法等外部规范衔接。

### 四、适用边界与既有专题衔接

- 《水法》第 53、67、71 条沿用既有模块 `CnLaw.Semantics.Ecology.Water.Facilities`、`CnLaw.Semantics.Administrative.FixedFines.Ecology` 与 `WaterOutlet`。
- 《防沙治沙法》第 10、15–17、20–22、24–29、34–35、37–44 条沿用既有模块 `CnLaw.Semantics.Ecology.Desertification.{Treatment,Project,Remedies}`（其中第 37、43、44 条私营主体非罪责任衔接已由 `Desertification.Remedies` 证成）。
- 配套行政法规（如《取水许可和水资源费征收管理条例》《河道采砂管理条例》）与 2026 年修订后文本差异不在本专题现行骨架版别范围内，留待配套专题另行建模。
