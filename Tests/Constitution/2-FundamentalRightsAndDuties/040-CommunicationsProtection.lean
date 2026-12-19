import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«040-CommunicationsProtection»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.CommunicationsProtection

private def sentences := article40.reviewProjection.sentences
private def national := CnLawNational.N.Constitution.S001.i_94.rules
private def rights := protectCommunication.model.expected.protection
private def ban := noCommunicationInterference.model.expected.prohibition

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
private def independentWritten : List String :=
  national.map fun entry =>
    if entry.kind == .prohibition then "除" ++ String.intercalate "，" entry.exc ++ "外，" ++ entry.quote
    else entry.quote
#guard (sentences.map (·.source.quotation)).eraseDups == independentWritten
#guard independentWritten.all (fun text =>
  (sentences.filter (·.source.quotation == text)).length == 6)
#guard national.map (·.kind) == [rights.effect.1, ban.effect]
#guard rights.effect.2.length == 2
#guard rights.effect.2.eraseDups.length == 2
#guard rights.effect.2.all (fun right =>
  protectCommunication.protectionFor right .established (fun key =>
    if key == protectCommunication.citizen then .established else .negated) == .established)
#guard noCommunicationInterference.termEntries.any (fun row => !row.declaresTerm && row.spelling == "通信自由")
#guard noCommunicationInterference.termEntries.any (fun row => !row.declaresTerm && row.spelling == "通信秘密")

private def base : CommunicationCase :=
  { inScope := .established
    citizen := .established
    actorIs := fun k => if k == noCommunicationInterference.individual then .established else .negated
    infringes := fun k => if k == noCommunicationInterference.secrecy then .established else .negated
    constitutes := fun act object =>
      if act == noCommunicationInterference.inspection &&
        object == noCommunicationInterference.inspectedObject then .established else .negated
    necessaryFor := fun ground detail =>
      if ground == noCommunicationInterference.nationalSecurity && detail.isNone
      then .established else .negated
    byOrgan := fun kind => if kind == noCommunicationInterference.police then .established else .negated
    follows := fun law prescription procedure =>
      if law == noCommunicationInterference.procedureSource &&
        prescription == noCommunicationInterference.prescription &&
        procedure == noCommunicationInterference.procedure then .established else .negated }

#guard ban.blocked base == .established
#guard ban.activeStatus base == .negated
#guard ban.blocked {base with
  necessaryFor := fun ground detail =>
    if ground == noCommunicationInterference.investigation &&
      detail == some noCommunicationInterference.criminalMatter then .established else .negated
  byOrgan := fun kind => if kind == noCommunicationInterference.procuratorate then .established else .negated
  } == .established
#guard ban.activeStatus {base with follows := fun _ _ _ => .undetermined} == .undetermined
#guard ban.activeStatus {base with byOrgan := fun _ => .undetermined} == .undetermined
#guard ban.activeStatus {base with necessaryFor := fun _ _ => .undetermined} == .undetermined
#guard ban.activeStatus {base with constitutes := fun _ _ => .undetermined} == .undetermined
#guard ban.activeStatus {base with follows := fun _ _ _ => .negated} == .established
#guard ban.activeStatus {base with byOrgan := fun _ => .negated} == .established
#guard ban.activeStatus {base with necessaryFor := fun _ _ => .negated} == .established
#guard ban.activeStatus {base with constitutes := fun _ _ => .negated} == .established
#guard ban.activeStatus {base with citizen := .undetermined, follows := fun _ _ _ => .negated} == .undetermined
#guard ban.activeStatus {base with
  infringes := fun k => if k == noCommunicationInterference.freedom then .established else .negated
  follows := fun _ _ _ => .negated } == .established
#guard ban.activeStatus {base with
  infringes := fun _ => .negated
  follows := fun _ _ _ => .negated } == .negated

private def key : CommunicationKey Nat := ⟨1, ⟨"event"⟩, ⟨"actor"⟩, ⟨"holder"⟩, ⟨"message"⟩⟩
private def query (k : CommunicationKey Nat) : FactStatus :=
  noCommunicationInterference.prohibitionAt Nat k (fun current =>
    {base with follows := fun law prescription procedure =>
      if current == key then base.follows law prescription procedure else .undetermined})
#guard query key == .negated
#guard query { key with event := ⟨"another-action"⟩ } == .undetermined
#guard query { key with actor := ⟨"another-actor"⟩ } == .undetermined
#guard query { key with rightHolder := ⟨"another-holder"⟩ } == .undetermined
#guard query { key with communication := ⟨"another-message"⟩ } == .undetermined
#guard query { key with instant := 2 } == .undetermined
#print axioms noCommunicationInterference.prohibitionAt

#guard noCommunicationInterference.termEntries.any (fun row =>
  row.declaresTerm && row.spelling == "国家安全" && row.source.provision.edition == "1982-12-04")

open Lean Elab Command in
run_cmd do
  let termKey := CnLaw.Semantics.Constitution.PublicOrder.maintainPublicOrder.nationalSecurityTerm.declaration
  let env ← getEnv
  let some ix := env.getModuleIdxFor? termKey | throwError "missing relocated term owner"
  unless env.header.moduleNames[ix.toNat]! ==
      `CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«040-CommunicationsProtection» do
    throwError "wrong module for the retained public term identifier"

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString

#guard (sentences.filter (·.source.quotation.startsWith "除")).all fun row =>
  row.tree.constituentSpans.any fun exception =>
    (spanText row exception.span).startsWith "除因" &&
    (spanText row exception.span).endsWith "进行检查外" &&
    row.tree.constituentSpans.any (fun main =>
      (spanText row main.span).startsWith "不得以任何理由" && main.parent == exception.parent)
