-- @audit-tag review-outputs
import CnLaw.Semantics.Economic.MarketRegulation.AuctionCommission
import CnLaw.Semantics.Economic.MarketRegulation.TenderAmounts

/-! #3020 公开结果的全称约束与错接反例。检验既定模型，不扩展法条适用范围。 -/

namespace CnLaw.Semantics.AuctionCommission

example (k : Category) (p : Nat) (s b : Account) :
    sold k p s b =
      (checkSide p (basis k s.terms b.terms).seller s,
       checkSide p (basis k s.terms b.terms).buyer b) := rfl

example : (sold .ordinary 100 ⟨.absent, some 4, none⟩ ⟨.agreed, some 9, some 7⟩).2 =
    .determined 7 2 := by decide

end CnLaw.Semantics.AuctionCommission

namespace CnLaw.Semantics.TenderAmounts

example (r : SecurityRequirement) (b : Option Nat) :
    checkBidSecurity r b = checkSecurity .bid r b ∧
    checkPerformanceSecurity r b = checkSecurity .performance r b := by
  exact ⟨rfl, rfl⟩

example : checkPerformanceSecurity (.required 1) none = .baseUnverified := rfl

end CnLaw.Semantics.TenderAmounts
