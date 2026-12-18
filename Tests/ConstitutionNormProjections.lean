import CnLawNormVerify.Adapter
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans
import CnLaw.Semantics.Constitution.GeneralPrinciples.EthnicRelations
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

-- Article 4: the seven exact independent records have the expected text-level
-- effects. The extracted "who" of the prohibition is its protected target,
-- not evidence identifying the person or authority committing the conduct.
open CnLaw.Semantics.Constitution.EthnicRelations in
private def article4Texts :=
  (article4.reviewProjection.sentences.filter
    (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)

private def article4National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 4 && row.read && row.loc.valid

private def article4Records := article4National.flatMap (·.rules)

#guard article4National.map (·.loc.path) == ["1", "2", "3", "4"]
#guard article4Records.map (·.quote) == article4Texts
#guard article4Records.map (·.kind) ==
  [.purpose, .duty, .prohibition, .duty, .power, .definition, .right]
#guard (article4Records.find? (·.kind == .prohibition)).any (·.who == "任何民族")
#guard (article4Records.find? (·.kind == .right)).any (·.who == "各民族")

end CnLawNormVerify.ConstitutionProjectionTests
