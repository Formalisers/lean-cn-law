-- @audit-tag review-outputs
import CnLaw.Semantics.Procedural.CivilProcedure.CourtFees

/-! #3020 公开结果的全称约束与错接反例。检验既定模型，不扩展法条适用范围。 -/

namespace CnLaw.Semantics.CourtFees

example (c : Option Nat) (x : Nat) :
    securityFee c (.known x) = .exact (yuan (min (preservationRaw x) 500_000_000)) := by
  simp only [securityFee, preservation]

example : securityFee none (.known 90_000_000) = .exact 5000 := by decide +kernel

end CnLaw.Semantics.CourtFees
