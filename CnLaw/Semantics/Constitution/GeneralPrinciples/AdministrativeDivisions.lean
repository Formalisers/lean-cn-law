import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»

deprecated_module "Use the formal Article 30 and 31 modules." (since := "2026-12-20")


namespace CnLaw.Semantics.Constitution.LocalOrgans

open CnLaw.Semantics.Constitution.GeneralPrinciple (divisionOutline)

-- Legacy proofs opening LocalOrgans use the predecessor form of natural-number bounds.
attribute [scoped simp] Nat.lt_succ_iff

@[simp] private theorem nationalUnits_for_legacy_simp :
    divisionOutline.nationalUnits = [.province, .autonomousRegion, .municipality] := rfl

end CnLaw.Semantics.Constitution.LocalOrgans
