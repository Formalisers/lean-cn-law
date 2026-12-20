import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»

deprecated_module "Use the formal Article 30 and 31 modules." (since := "2026-12-20")


namespace CnLaw.Semantics.Constitution.LocalOrgans

@[simp] private theorem nationalUnits_for_legacy_simp :
    divisionOutline.nationalUnits = [.province, .autonomousRegion, .municipality] := rfl

end CnLaw.Semantics.Constitution.LocalOrgans
