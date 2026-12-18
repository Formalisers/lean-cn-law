## 《中华人民共和国澳门特别行政区基本法》全法核心制度与宪制边界建模

[《中华人民共和国澳门特别行政区基本法》全文](https://www.npc.gov.cn/zgrdw/npc/lfzt/rlys/2014-10/21/content_1882895.htm)（`cn_02_024`）于 1993-03-31 经第八届全国人民代表大会第一次会议通过并公布，自 1999-12-20 施行，全文共 9 章 145 条。所引全部 254 处法定原文均逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/澳门特别行政区基本法`。

本专题在既有第 55 条（行政长官短期不能履职代理与出缺 120 日重选，`CnLaw.Semantics.Procedural.StatutoryPeriods.Institutions` 中 `Macao.vacancy_duties`）的基础上，于独立目录 `CnLaw/Semantics/Constitutional/MacaoBasicLaw/` 下设立共用辅助模块 `Common` 及按章对应的九个纯内核语义模块，完成其余全部 144 条未登记条款的实质形式化建模（第 1–54、56–145 条），使本法在仓库全国语义覆盖中达到 145/145 条完整覆盖。全部公历年期（第 5、48、69、120、145 条）统一采用 `CnLaw.Kernel.TimePeriod` 精确公历运算，全部人数比例门槛（第 51、54、68、71、77、144 条）统一复用 `CnLaw.Kernel.VotingThreshold` 精确整数交叉相乘，全部金额底线（第 53、98、103、104、108 条）统一以整数“分”精确表达，未查明事实统一保留三态未决值 `FactStatus.undetermined`。

### 一、模块结构与条款覆盖总览

| 模块（`CnLaw.Semantics.Constitutional.MacaoBasicLaw.*`） | 覆盖条款 | 核心建模内容 | 代表公开定理 |
| --- | --- | --- | --- |
| `Common` | 共用基础 | 统一版别家族 `macaoBasicLawFamily`、澳门特区成立日 `1999-12-20` 与分界日 `1999-12-19` 常量、强克林三态逻辑组合辅助 | — |
| `GeneralPrinciples` | 第 1–11 条 | 领土不可分离、全国人大授权四项高度自治权、永久性居民组成行政与立法机关、五十年不变精确公历届满日（`2049-12-20`）、私有土地例外与国有土地全额收入支配、原有规范保留两类排除、中葡双正式语文、区旗区徽要素及基本法最高效力 | `art5_fifty_year_exact_calendar_end`、`art7_state_land_regime_iff`、`art8_retention_iff`、`art11_conflict_invalidates_any_local_norm` |
| `CentralSarRelations` | 第 12–23 条 | 直辖于中央人民政府、外交/对外与防务/治安分工、中央任免三类职位、第 17 条备案不影响生效与常委会“只发回不修改”及原则无溯及力、第 18 条附件三双征询及战时紧急状态命令、第 19 条国家行为无管辖与两级证明文件链条、内地驻澳机构双同意批准与守法、第 23 条七项维护国家安全立法义务 | `art17_direct_amendment_forbidden_and_non_retroactive_default`、`art18_annex_addition_requires_dual_consultation_and_non_autonomy`、`art19_act_of_state_bars_jurisdiction_and_cert_requires_central_certificate`、`art23_complete_iff` |
| `FundamentalRights` | 第 24–44 条 | 第 24 条六项永久性居民（7 年/18 周岁精确界限与第（六）项父母范围不对称边界）、十项反歧视、永久性居民选举权、九项表达结社罢工自由、人身保护令、罪刑法定与无罪推定、通讯检查三要件、出境免特批、行政诉讼权、第 40 条国际公约及权利限制双重闸门、非居民权利与守法义务 | `art24_seven_year_and_eighteen_age_boundaries`、`art24_item6_limited_to_item5_parents_boundary`、`art32_inspection_requires_purpose_authority_and_law`、`art40_restriction_double_gate_iff` |
| `ChiefExecutiveAndExecutive` | 第 45–54、56–66 条 | 行政长官双重负责、40 周岁与连续 20 年资格、5 年公历任期与连任一次上限、18 项职权、第 51–54 条 90/30 日发回解散辞职闭环（含一任一次解散额度用尽锁死定理及两项双读法分歧证明）、临时短期拨款、行政会 7–11 人及四必征询三豁免、廉政公署与审计署、司局厅处四级与主要官员 15 年资格、政府六职权及对立法会负责 | `art51_art52_exhausted_dissolution_quota_forces_signing`、`art51_day_counting_candidates_disagree_at_boundary`、`art54_two_thirds_candidates_disagree_at_33_seats_22_votes`、`art57_size_seven_to_eleven_exact_bounds` |
| `Legislature` | 第 67–81 条 | 议员永久性居民与多数选举产生、4 年公历任期、解散后 90 日重新产生、八项职权与第 71 条第（七）项行政长官弹劾六关口、主席副主席 15 年资格与六项职权、第 75 条议员提案三级分层及与第 50 条第（十四）项衔接张力、第 77 条法定人数与过半数奇偶席次差异定理、签署公布生效、发言豁免与现行犯例外、第 81 条丧失资格五事由精确阈值 | `art71_impeachment_exact_one_third_and_two_thirds_thresholds_on_33_seats`、`art50_art75_fiscal_motion_initiative_tension`、`art77_even_size_bare_quorum_cannot_pass_vs_odd_can`、`art81_exact_absence_and_imprisonment_thresholds` |
| `JudiciaryAndPublicService` | 第 82–102 条 | 独立审判、三级法院与终审权、刑事起诉法庭保留、行政法院上诉中级法院、第 87 条法官独立委员会推荐及普通法官 3 人审议庭 vs 终审法院法官立法会审议委员会免职结构不对称、终审法院院长中国籍与备案、检察院与检察长、区际与国际司法协助、非政权性市政机构、公务人员永久性居民四例外与留用待遇不降底线（整数分）、第 101–102 条两级宣誓分层 | `art87_tribunal_three_judge_min_and_cfa_asymmetry`、`art88_cfa_president_requires_chinese_pr_and_npcsc_filing`、`art98_pay_or_pension_cut_by_one_fen_violates`、`art101_art102_two_tier_oath_stratification` |
| `Economy` | 第 103–120 条 | 私人与法人四项财产权及征用全额补偿（整数分）、财政独立零上缴零中央税、预算原则、独立低税与专营税制、澳门元 100% 准备金硬底线（整数分）、无外汇管制、自由港免税例外、货物无形财产资本三自由流动、单独关税地区“中国澳门”、三方劳工协调组织、外国军舰进港中央特别许可、民航具体授权、旅游娱乐政策、第 120 条 `1999-12-19` 土地契约精确公历分界 | `art103_underpayment_by_one_fen_violates`、`art104_any_remittance_or_central_tax_violates`、`art108_hundred_percent_reserve_exact_fen_boundary`、`art120_exact_1999_12_19_cutoff_boundary` |
| `CultureAndSocialAffairs` | 第 121–134 条 | 教育政策义务教育与学校自主学术自由、医疗中西医药、科技专利与标准、文化作者权益与文物保护、新闻出版与体育政策、第 128 条宗教组织三不干预原则与办学财产捐献、专业资格评审与新团体咨询承认、社会福利与社会服务自主、九类民间组织资助、十六类民间团体和宗教组织同内地“互不隶属、互不干涉、互相尊重”三原则及对外冠用“中国澳门” | `art128_restricting_lawful_religious_activity_violates`、`art129_new_profession_recognition_requires_consultation`、`art132_all_nine_subvention_fields_covered`、`art133_three_principles_conjunction` |
| `ExternalAffairsAndInterpretation` | 第 135–145 条 | 涉澳外交谈判、九类领域以“中国澳门”单独签约、国际组织四类矩阵、国际协议征询与延续、护照（中国籍永久性居民）与其他旅行证件、互免签证“协助或授权”析取、驻外经贸机构备案、外国驻澳机构三档外交状态与四级形态限制、第 143 条终审法院强制提请释法与此前判决不受影响、第 144 条修改权与澳门三重同意门槛、第 145 条原有法律采用与 `1999-12-19` 原政府契约过渡重审 | `art142_unrecognized_state_restricted_to_ngo`、`art143_mandatory_referral_and_prior_judgment_protection`、`art144_macao_triple_consent_and_basic_policy_red_line`、`art145_transition_and_1999_12_19_contract_boundary` |

### 二、已用纯内核证明的六项待法学复核边界、竞争读法与结构张力

所有证明均严格忠实于法定原文（绝不擅自增补原文之外的前置条件或隐性例外），以下各项均标记为待法学专家复核事项（区分立法技术瑕疵、待补解释空白与立法有意留白）：

1. **第 51 条与第 52 条第 3 款：行政长官一任一次解散权用尽后，面临立法会 2/3 再次通过法案时的处置收缩**（`art51_art52_exhausted_dissolution_quota_forces_signing`）
   - 第 51 条规定立法会以不少于全体议员 2/3 多数再次通过被发回法案后，行政长官必须在 30 日内签署公布或依第 52 条解散立法会；而第 52 条第 3 款限定行政长官一任任期内只能解散立法会一次。若该任期内已因预算僵局等行使过解散权，则第 52 条解散路径依法不可用，行政长官仅剩 30 日内签署公布这一合规出口。
2. **第 51 条（及第 70 条）：“九十日内”“三十日内”起算当日含/不含双候选读法分歧**（`art51_day_counting_candidates_disagree_at_boundary`）
   - 基本法正文未明写日数期间是否计入起算当日。模型并列保留两项 `.unverified` 候选解释（不含起算日 `elapsed ≤ limit` 与含起算日 `elapsed < limit`），证出两候选在临界日（如 `elapsed = 90`）结论相反，留交法学与实务结合澳门期间计算规范核定。
3. **第 51 条 vs 第 54 条第（二）项（及第 71 条第（七）项、第 144 条第 2 款）：“三分之二多数”在 33 席立法会 `22/33` 端点上的含本数与严格大于分歧**（`art54_two_thirds_candidates_disagree_at_33_seats_22_votes`）
   - 第 51 条明写“不少于全体议员三分之二多数”（含本数 `≥ 2/3`），而第 54 条第（二）项、第 71 条第（七）项与第 144 条第 2 款仅写“三分之二多数”。当总人数为 3 的倍数（如 2012 年修正案后澳门立法会实际 33 席、澳门全国人大代表 12 名）时，22 票（及 8 票）恰落于 `2/3` 精确端点，两项 `.unverified` 候选解释产生非空真分歧。
4. **第 50 条第（十四）项 vs 第 75 条：行政长官批准财政收支动议权与议员禁止涉公共收支提案的文本衔接张力**（`art50_art75_fiscal_motion_initiative_tension`）
   - 第 50 条第（十四）项授予行政长官“批准向立法会提出有关财政收入或支出的动议”之职权，而第 75 条字面将所有涉及“公共收支”的议案一律排除在议员可提出范围之外（仅对“政府政策”开放经行政长官书面同意后提出）。两条款在“经行政长官批准的议员财政动议”衔接边界上存在结构张力，须结合澳门立法会议事规则复核。
5. **第 24 条第 2 款第（六）项：未满 18 周岁澳门出生子女永久性居民资格仅明文指向第（五）项父母**（`art24_item6_limited_to_item5_parents_boundary`）
   - 第 24 条第 2 款第（六）项字面仅覆盖“第（五）项所列永久性居民”在澳门出生的未满 18 周岁子女；对第（一）至（四）项永久性居民在澳门所生非中国籍/非葡籍未成年子女，仅依基本法原文六项无法直接落入永久性居民，实务上须结合澳门特别行政区第 8/1999 号法律检视。
6. **第 87 条第 2 款 vs 第 3 款、第 77 条第 1 款与第 101–102 条：制度不对称与奇偶席次结构性质**（`art87_tribunal_three_judge_min_and_cfa_asymmetry`、`art77_even_size_bare_quorum_cannot_pass_vs_odd_can`、`art101_art102_two_tier_oath_stratification`）
   - 第 87 条第 2 款要求免除普通法官须不少于 3 名当地法官组成审议庭并限定两项实体事由，而第 3 款终审法院法官免职之立法会议员审议委员会未在基本法条文中写明最低人数与实体事由重述；第 77 条第 1 款在任意正偶数席次下出现“满足 1/2 最低法定人数但即使全票赞成仍无法过半数通过”的数学窗口（而在澳门现行奇数 33 席下不出现）；第 101 条与第 102 条则体现基本法文本对普通公职与五类高层首长的两级宣誓有意分层设计（配套细则另见澳门第 4/1999 号法律）。

### 三、模型边界与既有模块隔离说明

- **第 55 条复用隔离**：未改动既有 `CnLaw/Semantics/Procedural/StatutoryPeriods/Institutions.lean` 及 `data/semantic_coverage/periods.json` 中已登记的第 55 条模型；本专题分片 `data/semantic_coverage/macao-basic-law.json` 严格登记其余 144 条未覆盖条款，避免重复登记。
- **附件演进边界**：本专题聚焦《澳门特别行政区基本法》正文全部 145 条；附件一、附件二及 2012 年修正案与附件三全国性法律增减决定在相关条文注释与算例（如 33 席立法会）中标明背景出处，不将附件修正案内容冒充正文条款。
