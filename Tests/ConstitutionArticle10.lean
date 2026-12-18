import CnLaw.Semantics.Constitution.GeneralPrinciples.Land

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.Land

private def rows := article10.reviewProjection.sentences
#guard rows.length == 35
#guard (rows.filter (·.source.provision.paragraph == "4")).length == 11
#guard (rows.filter (·.legacyDeclarationKey == `transferLandUse)).length == 5
#guard (rows.filter (·.legacyDeclarationKey == `transferLandUse)).all
  (·.source.provision.paragraph == "4")

#guard urbanLand.model.expected.applies .established .undetermined == .undetermined
#guard collectiveLand.model.expected.rural (.established, .negated, .established, .negated) == .established
#guard collectiveLand.model.expected.rural (.established, .negated, .established, .established) == .negated
#guard collectiveLand.model.expected.rural (.established, .established, .negated, .undetermined) == .undetermined
#guard collectiveLand.model.expected.listed (.established, .negated, .established, .negated) == .established

-- The returned statuses are power under this paragraph and the accompanying
-- compensation duty stated here, not actual compensation or duties under other laws.
#guard (acquireLand.modelAt .amended1999).any (fun m =>
  m.expected (.established, .established, .established, .established, .negated, .established)
    == (.negated, .negated))
#guard (acquireLand.modelAt .amended1999).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .established)
    == (.established, .negated))
#guard (acquireLand.modelAt .amended2004).any (fun m =>
  m.expected (.established, .established, .established, .established, .negated, .established)
    == (.established, .established))
#guard (acquireLand.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .established)
    == (.established, .established))
#guard (acquireLand.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .undetermined, .negated, .established, .established)
    == (.undetermined, .undetermined))
#guard (acquireLand.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .negated)
    == (.established, .negated))

private def rentalOnly : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus ×
    FactStatus × FactStatus × FactStatus × FactStatus :=
  (.established, .negated, .established, .negated, .negated, .established, .negated, .undetermined, .established)
#guard (prohibitLandTransfer.modelAt .enacted1982).any
  (fun m => m.expected.activeStatus rentalOnly == .established)
#guard (prohibitLandTransfer.modelAt .amended1988).any
  (fun m => m.expected.activeStatus rentalOnly == .negated)
#guard (prohibitLandTransfer.modelAt .amended2018).any (fun m =>
  m.expected.activeStatus
    (.established, .established, .negated, .negated, .negated, .negated, .established, .undetermined, .established)
    == .undetermined)

#guard transferLandUse.model.expected.rule.effect == .permission
#guard transferLandUse.model.expected.rule.activeStatus (.established, .negated, .established) == .negated
#guard transferLandUse.model.expected.rule.activeStatus (.established, .established, .undetermined) == .undetermined
#guard useLandReasonably.model.expected.rule.effect == .duty
#guard useLandReasonably.model.expected.rule.activeStatus (.established, .negated, .established, .established)
  == .established
