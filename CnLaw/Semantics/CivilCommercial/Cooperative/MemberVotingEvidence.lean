import CnLaw.Semantics.CivilCommercial.Cooperative.MemberVoting

/-!
# 合作社附加票资格何时被否定，成员大会表决何时未通过、何时待核

[《中华人民共和国农民专业合作社法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dcc36bd37f5d461d9a6b92618059b212.html)（2018-07-01 起施行的版本）第22、30条。
原模型只刻画了附加票资格成立和表决通过两种结果。这里补齐否定与待核两侧：资格何时明确不成立，
表决何时输出 `some false`（未通过），何时输出 `none`（数据矛盾、附加票超限，或仅缺章程最低票数）。
-/

namespace CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence
open CnLaw.Organization
open CnLaw.Semantics.Cooperative.MemberVoting

/-- 第22条第2款。章程未授权，或出资额与交易量（额）两项均明确不大，即不能享有附加表决权。 -/
theorem eligible_negated_iff (r c t : FactStatus) :
    eligible.expected r c t = .negated ↔
      r = .negated ∨ (c = .negated ∧ t = .negated) := by
  cases r <;> cases c <;> cases t <;> decide

/-- 第22条第2款。章程授权未被否定、两项标准中没有一项已成立且至少一项待核时，资格待核。 -/
theorem eligible_undetermined_iff (r c t : FactStatus) :
    eligible.expected r c t = .undetermined ↔
      r ≠ .negated ∧ (c ≠ .negated ∨ t ≠ .negated) ∧
        (r = .undetermined ∨ (c ≠ .established ∧ t ≠ .established)) := by
  cases r <;> cases c <;> cases t <;> decide

/-- 第30条结合第22条。原函数的三种输出：数据矛盾或附加票超限时为 `none`；
数据合规但法定门槛未达时为 `some false`；法定门槛已达时取决于章程最低票数。 -/
theorem thresholds_shape (c : Count) (s : Bool) (k : Option Nat) :
    meetsThresholds.expected c s k =
      if consistent c = true ∧ c.extra ≤ c.members / 5 then
        if 2 * c.members ≤ 3 * c.present ∧
            (if s then 2 * (c.members + c.extra) ≤ 3 * c.yes
             else c.members + c.extra < 2 * c.yes) then
          k.map fun m => decide (m ≤ c.yes)
        else some false
      else none := by
  have e : (consistent c && withinCap.expected c.members c.extra) = true ↔
      consistent c = true ∧ c.extra ≤ c.members / 5 := by
    rw [Bool.and_eq_true, cap_iff]
  unfold meetsThresholds
  dsimp only
  by_cases hv : consistent c = true ∧ c.extra ≤ c.members / 5
  · rw [ite_eq_left (e.mpr hv), ite_eq_left hv]
  · rw [ite_eq_right (mt e.mp hv), ite_eq_right hv]

/-- 第30条结合第22条。汇总表自相矛盾或附加票超过基本票五分之一时停止计算；
数据合规且两项法定门槛都已达到、仅章程最低票数未查明时也待核。 -/
theorem thresholds_none_iff (c : Count) (s : Bool) (k : Option Nat) :
    meetsThresholds.expected c s k = none ↔
      ¬ (consistent c = true ∧ c.extra ≤ c.members / 5) ∨
      ((consistent c = true ∧ c.extra ≤ c.members / 5) ∧
        (2 * c.members ≤ 3 * c.present ∧
          (if s then 2 * (c.members + c.extra) ≤ 3 * c.yes
           else c.members + c.extra < 2 * c.yes)) ∧
        k = none) := by
  rw [thresholds_shape]
  by_cases hv : consistent c = true ∧ c.extra ≤ c.members / 5
  · by_cases h : 2 * c.members ≤ 3 * c.present ∧
        (if s then 2 * (c.members + c.extra) ≤ 3 * c.yes
         else c.members + c.extra < 2 * c.yes)
    · rw [ite_eq_left hv, ite_eq_left h]
      cases k <;> simp [hv, h]
    · rw [ite_eq_left hv, ite_eq_right h]
      simp [hv, h]
  · rw [ite_eq_right hv]
    simp [hv]

/-- 第30条第1、2款。数据合规时，出席不足三分之二、赞成票未达法定比例，
或赞成票少于已查明的章程最低票数，即未通过。法定门槛落空时无需等待章程最低票数。 -/
theorem thresholds_false_iff (c : Count) (s : Bool) (k : Option Nat) :
    meetsThresholds.expected c s k = some false ↔
      (consistent c = true ∧ c.extra ≤ c.members / 5) ∧
      (¬ (2 * c.members ≤ 3 * c.present ∧
          (if s then 2 * (c.members + c.extra) ≤ 3 * c.yes
           else c.members + c.extra < 2 * c.yes)) ∨
        ∃ m, k = some m ∧ c.yes < m) := by
  rw [thresholds_shape]
  by_cases hv : consistent c = true ∧ c.extra ≤ c.members / 5
  · by_cases h : 2 * c.members ≤ 3 * c.present ∧
        (if s then 2 * (c.members + c.extra) ≤ 3 * c.yes
         else c.members + c.extra < 2 * c.yes)
    · rw [ite_eq_left hv, ite_eq_left h]
      cases k <;> simp [hv, h]
    · rw [ite_eq_left hv, ite_eq_right h]
      simp [hv, h]
  · rw [ite_eq_right hv]
    simp [hv]

-- 15 名成员、3 张附加票、10 人出席且出席者持全部附加票。12 票赞成普通事项已达法定门槛，
-- 章程最低票数未查明时待核，查明为 13 票时未通过。9 人出席时无论章程如何都未通过。
example :
    let c : Count := ⟨15, 10, 3, 3, 12⟩
    meetsThresholds.expected c false none = none ∧
    meetsThresholds.expected c false (some 13) = some false ∧
    meetsThresholds.expected {c with present := 9} false none = some false := by decide

end CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence
