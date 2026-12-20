-- @audit-tag review-outputs
import CnLaw.Semantics.CivilCommercial.NegotiableInstruments.BillRecourse

/-! #3020 公开结果的全称约束与错接反例。检验既定模型，不扩展法条适用范围。 -/

namespace CnLaw.Semantics.BillRecourse

example (r : Option Bool) (t : Trigger) (c : Calendar) (n : NoticeEvidence)
    (face : Nat) (loss : Option Nat) :
    assess (some true) r t c n face loss =
      ⟨assessTiming t c n, r, compensation face (assessTiming t c n) loss⟩ := rfl

example : assess (some true) none (.holder .immediatePredecessor (some 10)) .unextended
    (.written 14 none (.posted .agreed) (some true) (some true)) 100 (some 120) =
      ⟨.late, none, .amount 100⟩ := by decide

end CnLaw.Semantics.BillRecourse
