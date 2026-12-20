-- @audit-tag review-outputs
import CnLaw.Semantics.Procedural.Extradition.ExtraditionReview

/-! #3020 公开结果的全称约束与错接反例。检验既定模型，不扩展法条适用范围。 -/

namespace CnLaw.Semantics.ExtraditionReview

example (d : Nat) :
    reportEnd d true = d + 6 ∧ reportEnd d false = d + 7 ∧
    opinionEnd d true = d + 9 ∧ opinionEnd d false = d + 10 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : opinionEnd 0 false = 10 := rfl

end CnLaw.Semantics.ExtraditionReview
