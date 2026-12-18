import CnLawNormVerify.Adapter
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans
import CnLawNational.N.Constitution.S001
import CnLawNational.S.Constitution.S001

/-! Test the Article 3 projections against the independent national snapshot,
not a second extraction from the author tree. -/
namespace CnLawNormVerify.ConstitutionProjectionTests

open CnLaw.LegalModel
open CnLaw.Semantics.Constitution.StateInstitutions
open CnLaw.Semantics.OrganizationAuthority

private def source : Snapshot :=
  { law := "cn_01_001", edition := "2018-03-11", items := CnLawNational.N.Constitution.S001.items }

private def passes {α : Type} [DecidableEq α] (model : CnLaw.LegalModel (List α))
    (projection : EnumerationProjection model) : Bool :=
  let results := enumerationProjectionRegressions model projection source
  !results.isEmpty && results.all id

#guard snapshotMatchesSource source CnLawNational.S.Constitution.S001.statute "2018-03-11"

#guard passes congressAccountableClassesBinding congressAccountableClassesProjection
#guard passes congressAccountabilityRelations congressAccountabilityRelationsProjection

-- The three Article 3 relations are not interchangeable even on this one source.
#guard !passes congressAccountabilityRelations { congressAccountabilityRelationsProjection with
  decode := fun text => (congressAccountabilityRelationsProjection.decode text).map
    (List.map (fun _ => .accountableToCongress)) }

end CnLawNormVerify.ConstitutionProjectionTests
