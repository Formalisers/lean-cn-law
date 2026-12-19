---

## 渔业法与海岛保护法 · 全法语义补齐、管辖程序、期限边界与缺陷反例证明

本专题在不改动既有语义模块与全局自动生成文件的前提下，对《中华人民共和国渔业法》与《中华人民共和国海岛保护法》全部尚未建模的 119 条现行条文完成纯内核形式化建模，推动两部法律分别实现 90/90 条与 58/58 条全覆盖，并对全国法律语义初筛中留存的全部待证线索以及核验中新发现的条文边界给出纯 Lean 4.36.0 确定性证明。

### 一、《中华人民共和国渔业法》（2025-12-27 修订，2026-05-01 施行，`cn_07_004`）

官方法源：[生态环境部公布全文](https://www.mee.gov.cn/ywgz/fgbz/fl/202609/t20260908_1165306.shtml)（与固定镜像 `lexifina/china-law@8cfb75cf` `法律/渔业法` 逐字核对一致，全法共 90 条）。本专题补齐既有 `Fisheries/Catch.lean`、`Fisheries/Licensing.lean` 与 `FixedFines/Ecology.lean` 之外的全部 79 条未覆盖条款：

| 模块与条文范围 | 核心规则与反隐藏边界证明 | 代表公开定理 |
| --- | --- | --- |
| `FisheriesGovernanceAndAquaculture`（第1—29、65—67、87—90条） | 水域滩涂空间适用与水域外设施养殖延伸（第2、89条）；第87条七项术语相对性定义；第7条第3款跨行政区域内陆水域协商不成由上一级渔业主管部门兜底；第16条第3款禁养区（港口、航道、海上安全作业区等）与第65条第1款补办渠道冲突；第17条国有水域养殖证四类优先对象；第22条新品种审定与自育自用苗种豁免；**第28条精确公历二年台账保存**与**第65条第2款精确公历一年荒芜期**（调用 `CnLaw.Kernel.TimePeriod`，含闰年 366 天与 731 天边界验证，杜绝固定天数近似）；**第66条第1款按苗种价值 1—10 倍必处罚款在零值时的塌缩反例**与第66条第2款个人养殖户不在义务主体之边界；第67条外来种逃逸两档必处罚款（5万—10万元 vs 10万—50万元，共闭端点10万元）。 | `art2_scope_iff`、`art7_cross_region_deadlock_has_superior_fallback`、`art17_priority_iff`、`art22_seedling_exemption_and_license_iff`、`art28_two_year_calendar_leap_boundaries`、`art65_leap_year_and_fine_boundary`、`art66_zero_value_collapse_and_p2_bounds`、`art67_fine_tier_boundaries` |
| `FisheriesQuotaAndCapture`（第30、37—43、46—52条；并对照第45条第3—4款） | **全国审计线索 `6ffb54ecead4` 证成**：第2条涵盖全部内水，而第30条第2款仅对海洋管辖海域与国家确定的重要江河湖泊两类直接写明捕捞限额总量确定机关，第4款对特殊种类渔业资源则转致国务院渔业渔政主管部门有关规定（存在条内管理路径，但规则制定者不等同于条内直接写明之总量确定主体，须核配套规定，且不得从转致推无授权），非清单普通内水在第30条第2、4款条内既未直接写明总量确定主体亦未设转致管理路径（不据条内未列直接断言全法体系无授权）；模型将 `directQuotaAuthority`、`delegatedToCompanionRules` 与 `unlistedInArt30` 三分，全称锁定八项输出字段并复验普通海域、重要湖泊、特殊种类资源（直接主体状态为 `.undetermined`）与普通水库四分支，证成两读法在适用要求、条内路径满足性与直接总量确定主体口径上的精确分歧域均恰为 `otherInlandWater`；**全国审计线索 `32fa566d7b56` 证成**：跨省重要江河限额协商不成既在共同协商读法下无解又在各自确定读法下冲突，与第7条第3款上一级兜底形成鲜明体系反差；**全国审计线索 `10ebf933f47e` 对照**：证明第45条第3款四项授权清单遗漏第4款“幼鱼比例”；第30条第3款超额核减算术；第37条三无船舶严格三合取与九类辅助流转禁令；第42条国际科研三要件与首次进口生物安全评估；第46条苗种/怀卵亲本误捕放生与五类特别批准；第47条涉渔水工程“三同时”与种质保护区专题论证。 | `art30_other_inland_water_authority_gap_and_divergence`、`art30_cross_provincial_deadlock_and_art7_contrast`、`art30_deduction_exact`、`art45_juvenile_ratio_omitted_from_p3_delegation`、`art37_three_no_conjunctive_iff`、`art42_first_time_import_requires_biosafety`、`art46_lawful_capture_iff`、`art47_three_simultaneities_and_reserve_report_iff` |
| `FisheriesSupervisionAndEnforcement`（第53—64、83、85—86条） | 第53条五项检查措施（第4、5项须涉嫌违法）；第54条海警机构外海管辖与措施援用；第55条双人着装亮证/标志船执法门槛；第56—59条进出港报告、远洋口岸及条约认定非法捕捞（IUU）外籍船绝对禁入中国港口；第83条第1款海警不得直接吊销捕捞许可证（须提请发证机关）；**第83条第2款当场处罚程序张力**：第1项对个人 500 元、单位 5,000 元设限，第2项水上事后难罚分支未设金额上限，与《行政处罚法》简易程序限额及听证权形成待复核衔接张力；第83条第4款快速办理五要件与第5款水上毁证可反驳推定；第85条五项公职处分与第86条民/治/刑三轨衔接。 | `art53_coercive_measures_require_suspicion`、`art55_two_officer_threshold_iff`、`art59_iuu_vessel_always_barred`、`art83_coast_guard_cannot_directly_revoke_license`、`art83_on_the_spot_cap_and_uncapped_at_sea_item2`、`art83_spoliation_presumption_rebuttable`、`art85_discipline_iff` |
| `FisheriesLiability`（第68—75、77、79—82条） | **第68条第2款承建方/委托方程序不对称与零估值塌缩**（承建方享限期改正缓冲期而委托方直接按精确整数交叉乘 `2 * fineFen ≤ vesselValueFen` 罚船舶价值 50% 以下）；**第69条第2款精确公历六个月暂扣许可证**（2026-05-01 至 2026-11-01 为 184 天，拒绝 180 天近似）及 10万/20万元共闭端点；第70条七类许可证流转必罚；第71条他国已受罚减轻免除；**第72条第1款三无船舶严格三合取（`且`）没收船舶边界**；**第73条第1项无主观要件与第2—3项须“明知”的要件不对称**；第74—75条安全/日志/标识/报港（共闭端点5万元）；第77条炸毒电鱼与仅携带装置裁量零元边界；第79条涉渔水工程双罚与拒不改正升级（共闭端点100万元）及代为治理；第82条涉外违法两款没收船舶配置不对称与专属经济区担保释放规则。 | `art68_cure_asymmetry_and_zero_value_collapse`、`art69_bounds_and_six_calendar_months`、`art70_fine_band_iff`、`art71_foreign_waters_tiers_iff`、`art72_three_no_strict_conjunction_and_p2_bounds`、`art73_scienter_asymmetry_iff`、`art75_shared_endpoint_and_bounds`、`art77_zero_and_tier_endpoints`、`art79_dual_fine_and_escalation_endpoints`、`art82_foreign_vessel_asymmetry_and_eez_bond` |

### 二、《中华人民共和国海岛保护法》（2009-12-26 通过，2010-03-01 施行，`cn_07_016`）

官方法源：[生态环境部公布全文](https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019567.shtml)（与固定镜像 `lexifina/china-law@8cfb75cf` `法律/海岛保护法` 逐字核对一致，全法共 58 条）。本专题补齐既有 `IslandProtection/PlanningAndWorks.lean`、`IslandProtection/UninhabitedIslands.lean`、`FixedFines/Ecology.lean` 与 `Findings/NationalAudit/Ecological.lean` 之外的全部 40 条未覆盖条款：

| 模块与条文范围 | 核心规则与反隐藏边界证明 | 代表公开定理 |
| --- | --- | --- |
| `IslandDefinitionsAndPlanning`（第1—8、11—15、17—23、56—58条） | 第2、56、57条自然陆地、高潮/低潮水位与户籍登记地要件，严格证明海岛与低潮高地互斥、人工构筑物被排除及低潮高地比照适用；第4条无居民海岛国务院代表国家行使所有权（关联宪法机关身份）；第5条有/无居民海岛监管分工；第6条联合命名与名称标志保护禁令；第8条规划报批前征求专家公众意见与公布（国家秘密例外）；第11条县域规划审批备案与市镇专项规划征求意见；**全国审计线索 `6caaf589ef4b` 证成**：第12条可利用无居民海岛保护和利用规划缺失审批主体，且第13条修改程序仅列第9—11条遗漏第12条，并列文义缺口读法与参照并轨读法证明严格分歧；第14—15、17—23、58条统计监测、科研底线、专项资金三用途、军事与五类公益设施保护、有居民海岛六领域合规及 2010-03-01 施行界限。 | `art2_direct_scope_iff`、`art57_island_and_lowTide_mutually_exclusive`、`art57_artificial_feature_excluded`、`art56_low_tide_elevation_analogy_iff`、`art5_uninhabited_exclusive_to_marine`、`art8_procedure_iff`、`art11_county_plan_iff`、`art12_art13_plan_approval_and_amendment_gap`、`art12_art13_readings_disagree`、`art21_fund_use_iff`、`art23_compliance_iff`、`art58_effective_day_boundary` |
| `IslandSpecialProtectionAndLiability`（第32—34、36、38—44、46、49、51—52、54—55条） | 第32条建筑总量/高度/岸线距离三维度控制；第33条废水达标排放与固废禁弃禁倾；第34条临时性利用禁建永久性设施；第36、39条特殊用途海岛与自然保护区设立权限；**全国审计线索 `f97d916ac935` 证成**：破坏有居民海岛国防用途区域及其周边地形地貌（未改岸线、未毁军事设施）违反第38条第1款却不触发第45、48、52条任一本法罚则（并证成国防用途无居民海岛非严重地形破坏的延伸阈值边界）；**全国审计线索 `1ba9bc295722` 证成**：第42条第2款亮证执法下并列禁止“拒绝”与“阻碍”检查，而第54条仅列“拒绝监督检查、弄虚作假、不提供资料”（0—2万元裁量罚款），证明严格文义读法与涵摄读法在物理阻碍检查场景下严格分歧；第46条援引《海洋环境保护法》在 2026-08-15 废止节点前后的时态效力分界；**新发现第6条第3款海岛名称标志罚则空白**：损毁或擅自移动海岛名称标志违反第6条第3款却落空于第51条（限领海基点标志）与第52条（限军事与公益设施）。 | `art32_building_control_iff`、`art33_solid_waste_iff`、`art38_inhabited_defense_zone_topography_gap`、`art38_uninhabited_nonsevere_topography_gap`、`art39_approver_iff`、`art42_art54_obstruction_gap_and_divergence`、`art54_fine_boundary_iff`、`art46_coral_mangrove_and_repeal_boundary`、`art6_name_sign_chapter5_gap`、`art55_criminal_and_civil_iff` |

### 三、配套规范核查与待法学复核边界

以下已由纯内核证出的条文边界均忠实保留在待人工法学复核状态，不越权预判其归属“立法技术瑕疵”“待补解释空白”抑或“立法有意留白”：

1. **《渔业法》第30条非清单内水条内未列限额路径/主体（`6ffb54ecead4`）与跨省协商僵局（`32fa566d7b56`）**：本模型与定理严格区分第30条第2款条内直接写明之总量确定机关（海洋管辖海域、国家确定的重要江河湖泊）与第4款转致国务院渔业渔政主管部门有关规定之特殊种类管理路径（特殊种类在直接总量确定主体口径下保留 `.undetermined` 待核配套规定，既不径认规则制定者等同总量确定者，亦不得从转致推无授权），并证成两竞争读法在四类对象上精确仅于 `otherInlandWater` 分歧（不据条内未列直接断言全法体系无授权）；是否由国务院渔业渔政主管部门配套捕捞限额管理办法或地方依其他条款补足，以及跨省协商不成能否类推第7条第3款由国务院主管部门裁决，均留待法学专家复核。
2. **《渔业法》第45条第3—4款幼鱼比例授权遗漏（`10ebf933f47e`）**：需核对农业农村部现行幼鱼比例公告及省级实施办法在2026年新法施行后的授权承接。
3. **《渔业法》第66条第1款与第68条零值塌缩、第68条第2款承建/委托程序不对称、第83条第2款第2项水上当场罚款无上限张力**：需结合《行政处罚法》第51条、第63条及涉案物品价格评估规范复核实务衔接。
4. **《海岛保护法》第12—13条规划审批与修改程序衔接（`6caaf589ef4b`）、第38条有居民国防区域地形破坏罚则缺位（`f97d916ac935`）、第42×54条阻碍检查文义落差（`1ba9bc295722`）与第6条第3款海岛名称标志罚则空白**：分别需结合无居民海岛规划审批配套细则、《军事设施保护法》《治安管理处罚法》第50条及《地名管理条例》评估跨法兜底程度。
