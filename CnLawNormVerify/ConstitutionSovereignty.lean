import CnLawNormVerify.Adapter
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»

/-! Preserve the four reviewed extraction checks on the compiled sentences.
These partial correspondences do not turn the definition into a grant of
authority or the two conditions into an individual right. -/
namespace CnLawNormVerify.ConstitutionSovereignty
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.StateInstitutions CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans

/-- The mapping must independently enumerate exactly the values selected
from this edition. No new reading, source or legal model is registered. -/
structure Aspect {α : Type} (sentence : LegalModel α) (β : Type) where
  select : α → List β
  mapping : EnumerationMapping ⟨sentence.reading, select sentence.expected⟩
  compare : EnumerationMapping ⟨sentence.reading, select sentence.expected⟩ →
    EnumerationProjection ⟨sentence.reading, select sentence.expected⟩

def regressions {α β : Type} [DecidableEq β] (model : LegalModel α)
    (aspect : Aspect model β) (snapshot : Snapshot) : List Bool :=
  aspect.mapping.sourceTermsPresent ::
    enumerationProjectionRegressions _ (aspect.compare aspect.mapping) snapshot

def checkedEvidence {α β : Type} [DecidableEq β] (model : LegalModel α)
    (aspect : Aspect model β) (snapshot : Snapshot) : List RecordEvidence :=
  if aspect.mapping.sourceTermsPresent then enumerationEvidence _ (aspect.compare aspect.mapping) snapshot else []

open Lean in
def describe {α β : Type} {model : LegalModel α} (name : String)
    (aspect : Aspect model β) : Json :=
  Json.mkObj [("kind", toJson "checked_aspect"), ("declaration", toJson name),
    ("quotation", toJson model.quotation), ("terms", toJson aspect.mapping.terms)]

private def first := popularSovereigntyHistory.ruleAt ⟨.amended2018, by decide⟩
private def second := powerOrgansHistory.ruleAt ⟨.amended2018, by decide⟩
private def third := publicManagementHistory.ruleAt ⟨.amended2018, by decide⟩

def holder : Aspect first ObjectId where
  select m := if m.state.id == stateNature.subject.id && m.quantifier == .universal &&
      m.power.key == "cn.constitution.allPower" && m.holder.key == "cn.constitution.people"
    then [m.relation] else []
  mapping := { entries := [(String.join (popularSovereignty.components.dropLast.map (·.text)),
    [⟨"cn.constitution.art2.belongsToPeople"⟩])] }
  compare mapping :=
    { relation := .purpose, actor := "中华人民共和国",
      decode := fun text => mapping.decode ("中华人民共和国的" ++ text) }

def organs : Aspect second OrgRef where
  select m :=
    if m.actor == first.expected.holder && m.statePower.key == "cn.constitution.statePower" &&
        powerOrgans.levelQuantifier == .universal &&
        powerOrgans.identificationOf == (.definition, stateNature.subject.id, m.statePower, [m.npc, m.localCongress])
    then [m.npc, m.localCongress] else []
  mapping := { entries := [("全国人民代表大会",[.organization npcOrgId]),
    ("地方各级人民代表大会",[.organizationType localCongressType])] }
  compare mapping :=
    { relation := .authority, focus := .subject "行使国家权力", auditModelOmissions := true,
      decode := decodeCoveredClauses "和" mapping.decode }

def exercise : Aspect second (OrgRef × ObjectId) where
  select m := (organs.select m).filterMap fun ref =>
    if powerOrgans.exerciseThrough m.actor m.action m.statePower ref then some (ref, m.action) else none
  mapping := { entries := [(String.join (powerOrgans.components.dropLast.map (·.text)),
                 [(.organization npcOrgId, ⟨"cn.constitution.art2.exerciseStatePower"⟩),
                  (.organizationType localCongressType, ⟨"cn.constitution.art2.exerciseStatePower"⟩)])]
               termsPresent := by simp; decide }
  compare _ :=
    { relation := .authority, focus := .subject "行使国家权力", auditModelOmissions := true,
      decode := fun text => do
        let refs ← (organs.compare organs.mapping).decode text
        return refs.map fun ref => (ref, powerOrgans.action) }

def matters : Aspect third (ObjectId × ObjectId) where
  select m :=
    if m.actor == first.expected.holder && m.action.key == "cn.constitution.art2.managePublicAffairs" &&
        publicManagement.manageEconomy == m.action && publicManagement.manageSociety == m.action &&
        m.legalBasis.key == "cn.constitution.art2.legalBasis" && m.channels.key == "cn.constitution.channelsAndForms"
    then [m.stateAffairs, m.economyCulture, m.socialAffairs].map (m.action, ·) else []
  mapping := { entries := [(String.join (publicManagement.components.dropLast.map (·.text)),
                 [(publicManagement.action, ⟨"cn.constitution.stateAffairs"⟩),
                  (publicManagement.action, ⟨"cn.constitution.economyCultureAffairs"⟩),
                  (publicManagement.action, ⟨"cn.constitution.socialAffairs"⟩)])]
               termsPresent := by simp; decide }
  compare mapping :=
    { relation := .right, actor := "人民", prerequisites := ["依照法律规定"], auditModelOmissions := true,
      decode := fun text => mapping.decode ("人民" ++ text) }

end CnLawNormVerify.ConstitutionSovereignty
