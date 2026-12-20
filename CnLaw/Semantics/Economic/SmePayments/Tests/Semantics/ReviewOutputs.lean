-- @audit-tag review-outputs
import CnLaw.Semantics.Economic.SmePayments.SmeInterest

/-! #3020 公开结果的全称约束与错接反例。检验既定模型，不扩展法条适用范围。 -/

namespace CnLaw.SmeInterest

example (b : Branch) (p d : Option Nat) (a : Agreement) (day : Option Nat)
    (f : Nat → Option Rate) :
    assessWithFixings b p d a day f = assess b p d a (day.bind f) := rfl

example :
    let check := assessWithFixings .ordinary (some 1) (some 1) (.stipulated (bp 300)) (some 1)
    check (fun _ => some (bp 300)) = .meetsFloor ∧ check (fun _ => none) = .pending := by
  decide

end CnLaw.SmeInterest
