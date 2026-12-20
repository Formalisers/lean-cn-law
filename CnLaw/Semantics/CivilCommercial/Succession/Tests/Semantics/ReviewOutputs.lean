-- @audit-tag review-outputs
import CnLaw.Semantics.CivilCommercial.Succession.Transmission

/-! #3020 公开结果的全称约束与错接反例。检验既定模型，不扩展法条适用范围。 -/

namespace CnLaw.Semantics.SuccessionTransmission

example (o : OpeningDeath) (d : DivisionEvidence) (w : WaiverEvidence) (a : Arrangement) :
    heirTransmission o d w a =
      match both (window o d) (waiverGate w), a with
      | .notMet, _ => .notTriggered
      | .missing, _ => .needsEvidence
      | .orderUnclear, _ => .orderUnclear
      | .met, .noneApplicable => .estateToHeirs
      | .met, .otherArrangement => .testamentaryException
      | .met, .missing => .needsEvidence := by
  unfold heirTransmission
  cases both (window o d) (waiverGate w) <;> cases a <;> rfl

example :
    heirTransmission (.comparison .undetermined) .undividedAtDeath .notWaived
      .otherArrangement = .orderUnclear ∧
    heirTransmission (.comparison .before) (.recorded .before) .notWaived
      .otherArrangement = .testamentaryException := by decide

end CnLaw.Semantics.SuccessionTransmission
