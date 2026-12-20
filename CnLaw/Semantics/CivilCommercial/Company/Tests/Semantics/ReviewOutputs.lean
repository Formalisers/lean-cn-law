-- @audit-tag review-outputs
import CnLaw.Semantics.CivilCommercial.Company.ReductionRepurchase

/-! #3020 公开结果的全称约束与错接反例。检验既定模型，不扩展法条适用范围。 -/

namespace CnLaw.Semantics.CompanyLaw.ReductionRepurchase

open CreditorNotice

example (x : Evidence) :
    timesBinding.expected x = (x.notice.bind (individualNotice .reduction),
      x.publicationEvent.map (publication .reduction)) := rfl

example (x : Evidence) :
    timesBinding.expected { x with notice := none, publicationEvent := none } = (none, none) ∧
    timesBinding.expected { x with
      notice := none
      publicationEvent := some ⟨31, some 0, some false⟩ } = (none, some .late) ∧
    timesBinding.expected { x with
      notice := some ⟨11, some 0, some false⟩
      publicationEvent := none } = (some .late, none) := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.CompanyLaw.ReductionRepurchase

namespace CnLaw.Semantics.CompanyLaw.ReductionRepurchase

example (x : Evidence) :
    votesBinding.expected x =
      x.requiredClasses.bind (fun ids => capitalReductionVotes x.general ids x.ballot) ∧
    documentedBinding.expected x = documented x := by
  exact ⟨rfl, rfl⟩

example :
    let x : Evidence :=
      ⟨some true, some true, some true, some true, some true, some true,
       some ⟨120, 90, 60⟩, some [7, 8], fun i => some ⟨3, 3, if i = 7 then 2 else 1⟩,
       some ⟨10, some 0, some false⟩, some ⟨30, some 0, some false⟩⟩
    votesBinding.expected x = some false ∧ documentedBinding.expected x = false ∧
    votesBinding.expected { x with requiredClasses := some [8, 7] } = some false ∧
    votesBinding.expected { x with ballot := fun i => if i = 7 then some ⟨3, 3, 2⟩ else none } = none ∧
    votesBinding.expected { x with ballot := fun _ => some ⟨3, 3, 2⟩ } = some true := by
  decide

end CnLaw.Semantics.CompanyLaw.ReductionRepurchase
