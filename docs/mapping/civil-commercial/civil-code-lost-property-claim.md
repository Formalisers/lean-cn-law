---

## 《中华人民共和国民法典》遗失物招领公告与一年归国家期间衔接

[《中华人民共和国民法典》](https://flk.npc.gov.cn/)（2020年5月28日通过，2021年1月1日起施行；全国骨架 `law_id` `cn_03_001`，核对日期 2026-12-15）。
模块 `CnLaw.Semantics.CivilCommercial.Property.LostPropertyClaim`，定理前缀 `CnLaw.Semantics.LostPropertyClaim`。关联[法学复核认领 #443](https://github.com/lean-cn-law/lean-cn-law/issues/443)。既有 `CnLaw.Semantics.LostPropertyAcquisition` 模块保留不动，本专题只新增本模块与对应分片。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第314条 | 拾得遗失物须返还权利人；及时通知权利人或送交公安等有关部门为择一义务，未通知且未送交即违反。 | `art314_iff`、`art314_noticeOrDelivery_iff` |
| 第315条 | 部门收到遗失物后，知道权利人的负及时通知领取义务，不知道的负及时发布招领公告义务；两分支互斥。知道并通知后不领取时未设公告义务。 | `art315_iff`、`art315_notifyBreach_iff`、`knownNonclaim_gap`、`voluntary_notice_cures_clock`、`lostPropertyCandidates_unverified`、`lostPropertyCandidates_disagree` |
| 第316条 | 送交前/领取前须妥善保管；因故意或重大过失致毁损灭失的承担民事责任。 | `art316_iff` |
| 第317条 | 领取时支付必要费用、有悬赏承诺时按承诺履行；拾得人侵占遗失物时两项请求权均被阻断。 | `art317_iff`、`art317_embezzlement_bars_claims` |
| 第318条 | 自发布招领公告之日起一年内无人认领归国家所有；一年期间最后一日按第201、202条取公告日起算一年的对应日（无对应日取该月末日），并按第203条以法定休假日历顺延。以 2023-03-01 公告为例，对应日 2024-03-01 为第366日，当日仍在期内不归一；末日次日无人认领归一；末日当日前认领不归一。未发布公告时无起算点。 | `escheat_no_notice`、`escheat_pending`、`yearEndOf?_spec`、`yearEnd_2023_03_01_is_366_days`、`yearEnd_feb29_clamps_to_month_end`、`escheat_corresponding_day_still_within`、`escheat_day_after_escheats`、`escheat_2023_03_01_boundaries`、`escheat_undeclared_holiday_is_undetermined` |

合成回归固定其他事实，分别改变拾得/返还、通知或送交、知道权利人、认领、公告发布与起算时点：知道权利人、已通知、不领取且未公告时，第315条公告义务为否定而 `knownNonclaimGap` 成立、第318条归国家效果为否定；若部门主动发布公告且满一年无人认领，则衔接标记消失、归国家效果成立；公告发布日未知保留待定。

“一年”按第201、202条真实公历对应日比较（公告日、认领日与查询日为 `YYYYMMDD` 日序编号），闰年 2 月 29 日无对应日时取 2 月末日，第203条法定休假日顺延以外部 `DaySchedule` 核定、无记载日 fail-closed 为待定，不再使用固定日数近似；费用数额、悬赏有效性、侵占与遗失物实体认定均不由本模型判断，第319条参照规定未建模。三种候选解释（承认字面衔接空白、以通知领取日为类推起算点、主动公告可治愈）均登记为未核状态，不进入现行规则集；其中类推起算候选显式以通知领取日为参数，与字面口径在同一事实域上对一年期间届满后的衔接空白给出相反判断。知道权利人经通知不领取时招领公告与一年归国期间衔接的线索（`a75d8abe7b76`）**待法学复核**，不擅自认定 `legislativeDefect`/`interpretiveGap`/`constructiveLeave`。
