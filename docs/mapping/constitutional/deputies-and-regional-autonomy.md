## 《代表法》与《民族区域自治法》全法未覆盖条款实质建模与边界证明

本专题在不修改既有专题模块的前提下，系统补齐两部宪法相关法全部剩余未覆盖条文的形式化建模与全称定理证明，使两部法律在全仓深度语义覆盖中均达到逐条全覆盖：

1. [《中华人民共和国全国人民代表大会和地方各级人民代表大会代表法》](http://www.npc.gov.cn/npc/c2/kgfb/202503/t20250312_444229.html)（`cn_02_023`）：2025 年 3 月 11 日第十四届全国人民代表大会第三次会议第四次修正，自 2025 年 3 月 12 日施行。本次新增覆盖全部 56 条未覆盖条文（第 1—12、14、16—19、21—37、42—60、63—65 条）；既有第 13、15、20、38—41、61—62 条继续保留在 `Deputies.Duties` 与 `PublicOffice.Assembly`，不重复登记。
2. [《中华人民共和国民族区域自治法》](https://xzfy.moj.gov.cn/c/2021-01-06/487588.shtml)（`cn_02_009`）：1984 年 5 月 31 日通过，2001 年 2 月 28 日修正施行。本次新增覆盖全部 67 条未覆盖条文（第 1—13、21—74 条）；既有第 14—20 条继续保留在 `EthnicRegionalAutonomy.Organs` 与 `StatutoryPeriods.Institutions`，不重复登记。

所有法条引文均逐字核对固定官方公有领域语料镜像；涉及自然月与自然年的期间严格调用公历期间内核 `CnLaw.Kernel.TimePeriod`，不使用固定天数近似；涉及多解释竞争读法的条文通过 `CnLaw.Kernel.Interpretation` 并列建模并严格证明分歧边界。

### 一、《代表法》（`cn_02_023`）模块与核心证明

模块根路径 `CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy` 下按章组织为 4 个独立模块：

| 模块 | 覆盖条款 | 核心制度要件、法定边界与已证结论 | 代表性公开定理 |
| --- | --- | --- | --- |
| `DeputiesFoundations` | 第 1—12 条 | 宪法依据与三项保障目标（第 1 条）；最高与地方权力机关组成地位互斥及五年任期公历周年截齐与会期起止双读法分歧（第 2 条）；政治原则、“四个机关”明列、人民中心与宪法忠诚（第 3—6 条）；八项权利与八项义务完整明列及第 8 条义务与第 38 条会议免责作用域正交界定（第 7—8 条）；执行代表职务范围与优先履职（第 9 条）；直接/间接选举监督匹配、常委会/主席团与一府一委两院联系义务及县级以上设代表工作委员会边界（第 10—12 条）。 | `art2_leap_year_five_year_clamp` `art2_term_readings_diverge` `art7_catchall_requires_other_law` `art8_compatible_with_art38_and_nonmeeting_breach` `art12_committee_required_iff` |
| `DeputiesSessionWork` | 第 14、16—19、21—24 条 | 县级以上必设代表团与乡镇裁量设立不对称（第 14 条）；全国人大代表专属修宪提案权（第 16 条）；三级选举提名与提意见权限矩阵、第 17 条第 6 款“仅表示反对时可另选他人”与第 23 条一般表决无另选他人的不对称边界（第 17、18、23 条）；审议期间询问答复（第 19 条）；三级罢免案对象矩阵与写明理由强制要件（第 21 条）；县级以上专属提议特定问题调查委员会权（第 22 条）；会期建议质量要求（第 24 条）。 | `art14_delegation_asymmetry` `art16_npc_exclusive_iff` `art17_nomination_asymmetry` `art17_vs_art23_writein_boundary` `art21_missing_reasons_fails` `art22_inquiry_county_plus_iff` |
| `DeputiesRecessActivities` | 第 25—37 条 | 三轨闭会活动组织主体（第 25 条）；集体活动与代表小组及就地就近联系群众（第 26—28 条）；设区的市级以上跨原选举单位视察与专题调研阈值、约见负责人答复与持证就地视察（第 29—30 条）；视察调研报告转交反馈与“不直接处理问题”绝对禁令（第 31 条）；临时召集提议与执法检查（第 32—33 条）；间接选举列席原选举单位人大与应邀列席其常委会、县级列席原选区乡镇人大跨级列席分流（第 34 条）；参加调查委员会、闭会建议渠道与乡镇代表调研分组（第 35—37 条）。 | `art25_delegated_requires_indirect_and_mandate` `art29_cross_unit_threshold` `art30_cross_unit_research_iff` `art31_direct_handling_prohibited` `art34_sc_requires_invitation_unlike_congress` `art34_county_vs_township_split` |
| `DeputiesGuaranteesSupervision` | 第 42—60、63—65 条 | 经费预算单列专款专用、年度计划通过通报公开、联系机制与网络平台（第 42—45 条）；第 46 条第 2 款乡镇人民政府受“本级人大常委会统筹安排”条件落空及体系类推主席团分歧证明（第 46 条）；乡镇双主体培训、集体服务机构、代表证与议案沟通（第 47—50 条）；第 51 条三个月与六个月公历月答复期限月末截齐、延期认定主体空白分歧与办理情况强制公开（第 51—52 条）；少数民族与残疾代表照顾、**第 55 条四种行为×两种主体×构罪与否完整三分量责任矩阵**（明确第 3 款前两路为按情节可走的处分或治安处罚路径而非必然同时科处，并锁定第 4 款打击报复明示追刑须同时满足“国家工作人员”与“构成犯罪”两项要件）、典型宣传（第 53—56 条）；第 58 条第 2 款履职记录公示义务未列全国人大常委会、第 59 条禁令与第 9 条第 3 款相容性、第 60 条口头或书面申辩析取权（第 57—60 条）；资格终止公告主体区分、省级实施办法权限与公布日施行规则（第 63—65 条）。 | `art46_township_vacuum_and_divergence` `art51_calendar_month_clamping` `art51_extension_authority_divergence` `art55_liability_matrix_complete` `art55_retaliation_conjunction_counterfactuals` `art55_criminal_subject_asymmetry` `art58_national_disclosure_asymmetry` `art59_prohibited_abuse_complete_iff` `art64_provincial_only_iff` |

### 二、《民族区域自治法》（`cn_02_009`）模块与核心证明

模块根路径 `CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy` 下按章组织为 4 个独立模块：

| 模块 | 覆盖条款 | 核心制度要件、法定边界与已证结论 | 代表性公开定理 |
| --- | --- | --- | --- |
| `AutonomyFoundations` | 第 1—13 条 | 宪法依据与三级自治地方不可分离原则（第 1—3 条）；自治州行使“下设区、县的市”地方国家机关职权加自治权的等效规则（第 4 条）；国家统一底线、“不违背宪法和法律原则”特殊政策红线与国家整体利益首位（第 5—7 条）；上级保障帮助、反歧视与反民族分裂绝对禁令、语言文字与风俗习惯自由（第 8—10 条）；宗教信仰自由五层体系及三类危害活动禁令（第 11 条）；聚居区建制与第 13 条“地方名称、民族名称、行政地位”标准顺序及特殊情况例外（第 12—13 条）。 | `art4_prefecture_city_equivalence_iff` `art6_contravening_law_barred` `art9_prohibitions_absolute` `art11_regime_iff` `art12_zero_minority_compact_rejected` `art13_standard_and_exception` |
| `AutonomyGovernanceEconomy` | 第 21—35 条 | 职务通用语言与多语主次裁量、干部录用照顾与本地企事业优先招收少数民族（第 21—23 条）；地方公安部队“军事制度 + 本地需要 + 国务院批准”三重门槛（第 24 条）；经济计划、基本经济制度、破坏草原森林与毁草毁林开垦耕地双项禁令、自然资源优先合理开发、基本建设与隶属企事业管理（第 25—30 条）；一般外贸、开辟口岸须国务院批准、边境贸易须接壤外国且经国务院批准三档矩阵（第 31 条）；财政自治与预备费占比严格高于一般地区的精确交叉相乘不等式（第 32 条）；第 33 条开支定额自治区报国务院备案与自治州/县报省级政府批准，对照第 34 条排除国家统一审批税目且未对自治区设备案/批准程序的跨条不对称（第 33—34 条）；地方商业银行与信用合作组织设立（第 35 条）。 | `art24_state_council_approval_mandatory` `art27_destruction_or_reclamation_barred` `art31_border_trade_requires_border_and_approval` `art32_equal_reserve_ratio_insufficient` `art33_vs_art34_tier_asymmetry` |
| `AutonomySocialJudicialRelations` | 第 36—53 条 | 教育规划、九年义务教育与牧区山区寄宿助学在当地财政困难时触发上级财政强制补助（第 36—37 条）；文化、科技、现代与传统医药、体育、流动人口、计划生育与环保（第 38—41、43—45 条）；第 42 条国内交流覆盖三级而国外交流仅限自治区与自治州、排除自治县的不对称边界（第 42 条）；第 46 条人民法院本级负责加受上级监督，对照人民检察院双重负责加受上级领导，以及两院领导成员与工作人员均须配备自治民族人员（第 46 条）；司法语言与对不通晓当地通用语言诉讼参与人的强制翻译保障（第 47 条）；民族平等、第 49 条第 2 款熟练使用两种以上当地通用语言文字强制奖励边界、嵌套与散居民族照顾、第 51 条处理各民族特殊问题强制充分协商、公民权利与团结教育（第 48—53 条）。 | `art37_nine_year_and_subsidy_trigger` `art42_county_excluded_from_foreign_exchange` `art46_court_vs_procuratorate_asymmetry` `art47_missing_translation_breaches` `art49_bilingual_threshold_iff` `art51_special_issue_requires_consultation` |
| `AutonomySuperiorOrgans` | 第 54—74 条 | 上级指令适合当地实际、五要素战略帮扶、基建地方配套资金减免、金融重点扶持与企业技术升级人才双向交流（第 54—58 条）；第 59 条各项专用资金与临时补助专款不得扣减、截留、挪用、顶替正常预算收入的精确算术守恒证明（第 59 条）；民贸与外贸扶持、四渠道财政转移支付随财收增长递增、农业基建、对口支援、资源输出与生态贡献利益补偿及一切开发建设主体普遍环保义务（第 60—66 条）；上级隶属企事业遵守自治条例与接受监督（第 67 条）；第 68 条未经自治机关同意不得改变所属企业隶属关系门禁，并统一证成第六章全部帮扶义务与第 68 条禁令的逻辑相容性（第 68 条）；扶贫、调派生活照顾、民族高教与人口特少少数民族考生特殊照顾、政策检查（第 69—72 条）；国务院部门配套立法与仅限自治区及辖有自治州、自治县的省和直辖市制定省级实施办法的辖区过滤规则（第 73 条）；第 74 条正文留存 1984-10-01 原施行日与 2001-02-28 修正施行日的历史文本界分（第 74 条）。 | `art56_matching_funds_relief_triggered` `art59_non_offset_conservation` `art59_positive_offset_violates_and_reduces` `art62_growth_requires_increase` `art66_developer_env_duty_universal` `art68_compatible_with_superior_aid_duties` `art73_province_requires_autonomous_subdivision` `art74_historical_date_retention_window` |

### 三、重点规范分歧、初筛线索核查与三类诚实定性边界

1. **《代表法》第 46 条第 2 款乡镇统筹主体空白（待补解释空白，对应既有初筛线索 `585d3bbcd547`）**：条文主语为“各级人民政府……”，但条件限定“根据本级人民代表大会常务委员会的统筹安排”。乡、民族乡、镇不设人大常委会，且本款未像第 28、30、51、52、58 条那样并列写明“或者乡、民族乡、镇的人民代表大会主席团”。`art46_township_vacuum_and_divergence` 在纯内核中严格证出文义读法下乡镇条件恒不成立，以及与体系类推主席团读法之间的语义分歧，保留两套候选解释供法学复核定性，不径自武断归入无条件立法错误。
2. **《代表法》第 51 条第 2 款延期认定主体未明（待补解释空白）**：条文将一般建议答复期限定为自交办之日起三个公历月、涉及面广且处理难度大的定为六个公历月，但未规定由承办机关自行认定还是须经交办机关事先核准。`art51_calendar_month_clamping` 证出精确公历月月末截齐，`art51_extension_authority_divergence` 证出第 3 至第 6 个月未获交办机关核准情形下的双读法分歧。
3. **《代表法》第 2 条第 3 款任期起止、第 55 条第 3—4 款责任路径与刑责主体及第 58 条第 2 款公示主体（立法有意留白或跨法衔接边界）**：第 2 条第 3 款“每届任期五年”与“到下届第一次会议为止”的过渡窗口分歧（`art2_term_readings_diverge`）在宪政实务中以换届会议衔接防止权力空窗；第 55 条第 3 款前两项布尔值刻画的是“根据情节”可分别走的处分路径或者治安管理处罚路径（而非必然同时科处），第 55 条第 4 款前段责令改正或处分不以构罪为前提，后段明示追刑须同时满足国家工作人员与构成犯罪两要件（`art55_liability_matrix_complete`、`art55_retaliation_conjunction_counterfactuals`），对应刑法第 254 条报复陷害罪特殊主体，非国家工作人员构成其他犯罪仍可依刑法普通罪名追责；第 58 条第 2 款第二句履职公示未列全国人大常委会（`art58_national_disclosure_asymmetry`）属于待实务与法学复核确认的层级分工边界。
4. **《民族区域自治法》第 33—34 条程序不对称与第 42 条第 2 款自治县对外交流限制（制度层级分工与跨法衔接）**：第 33 条对自治区开支标准补充规定要求报国务院备案，而第 34 条减免税未对自治区设备案或批准（且须在跨法层面结合《税收征收管理法》《企业所得税法》第 29 条等单行税法核验）；第 42 条第 2 款将直接对外交流权限定于自治区与自治州，属于明确的分级授权设计。
5. **批量自动化规范张力线索的逻辑相容消解**：针对初筛报告中《代表法》第 8 条、第 9 条第 3 款与第 38、59 条的张力候选，以及《民族区域自治法》第 8、54、55、58、60、63、64、66、70 条与第 68 条的全部 11 组张力候选，分别由 `art8_compatible_with_art38_and_nonmeeting_breach`、`art59_compatible_with_personal_work_and_forbids_abuse` 与 `art68_compatible_with_superior_aid_duties` 证明规范作用域正交且可联合满足，不存在逻辑矛盾。
