import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 宪法第二章：通信自由和通信秘密

两项权利分别受保护。第二句的「除……外」只排除一般禁止在特定
通信检查上的适用，不自行提供授权或认定行为合法。事由、机关、程序
均须核对同一行为；缺证不当成例外已成立或已被排除。
-/
namespace CnLaw.Semantics.Constitution.CommunicationsProtection

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.OrganizationAuthority (publicSecurityType peopleProcuratorateType)

/-- The callback-based facts are gathered for one actor, act, communication, and instant. -/
structure CommunicationCase where
  inScope : FactStatus
  citizen : FactStatus
  actorIs : ObjectId → FactStatus
  infringes : ObjectId → FactStatus
  constitutes : ObjectId → ObjectId → FactStatus
  necessaryFor : ObjectId → Option ObjectId → FactStatus
  byOrgan : OrgType → FactStatus
  follows : ObjectId → ObjectId → ObjectId → FactStatus

/-- The queried event and its parties do not vary between applicability and exception. -/
structure CommunicationKey (Time : Type) where
  instant : Time
  event : ObjectId
  actor : ObjectId
  rightHolder : ObjectId
  communication : ObjectId
  deriving DecidableEq

formalized_article article40
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民的通信自由和通信秘密受法律的保护。
  | S protectCommunication source 40 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民的通信自由和通信秘密
    | NOUN
      -- AI 层级原文：名词短语·修饰｜中华人民共和国公民的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜中华人民共和国公民
        | NOUN
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word citizen : ObjectId := protectListedOwnership.citizen =>
                  { explanation := "两项通信权利适用的公民主体。", value := .term citizen }
        | PART "的"
      -- AI 层级原文：名词短语｜通信自由和通信秘密
      | NOUN
        -- AI 层级原文：名词短语｜通信自由
        | NOUN export_term communicationFreedomTerm
          | NOUN "通信" =>
              model_word root_field communication : ObjectId := ⟨"cn.constitution.art40.communication"⟩ =>
                { explanation := "两项权利共同的通信范围；不自行将某种传播方式纳入或排除。",
                  value := .term communication }
          | NOUN "自由" =>
              model_word freedom : ObjectId := ⟨"cn.constitution.art40.freedom"⟩ =>
                { explanation := "通信自由是一项独立权利，不同于通信秘密。", value := .term freedom }
        | CCONJ "和"
        -- AI 层级原文：名词短语｜通信秘密
        | NOUN .conj export_term communicationSecrecyTerm
          | NOUN "通信" =>
              model_word secrecyScope : ObjectId := protectCommunication.communication =>
                { explanation := "与通信自由共用通信范围，不把两项权利合并。", value := .term secrecyScope }
          | NOUN "秘密" =>
              model_word secrecy : ObjectId := ⟨"cn.constitution.art40.secrecy"⟩ =>
                { explanation := "通信秘密受保护，不以一并侵犯通信自由为前提。", value := .term secrecy }
    -- AI 层级原文：动词短语｜受法律的保护
    | VERB
      | AUX "受"
      -- AI 层级原文：名词短语·修饰｜法律的
      | NOUN .adjunction
        | NOUN "法律" =>
            model_word root_field law : ObjectId := constitutionalSupremacy.nationalLaw =>
              { explanation := "保护由法律落实，本句不规定每一种救济。", value := .term law }
        | PART "的"
      | VERB "保护" =>
          model_word rightModality : NKind := .right =>
            { explanation := "确认两项受保护的权利。", value := .term rightModality }
      , { formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) (NKind × List ObjectId) FactStatus) :=
              { applies := fun (scope, citizen) => scope.and citizen
                blocked := fun _ => .negated
                effect := (protectCommunication.rightModality,
                  [protectCommunication.freedom, protectCommunication.secrecy]) } =>
            model_phrase root_field protectionFor :
              (ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun right scope identity =>
                if protection.effect.2.contains right then
                  protection.activeStatus (scope, identity protectCommunication.citizen)
                else .negated) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜除因国家安全或者追查刑事犯罪的需要，由公安机关或者检察机关依照法律规定的程序对通信进行检查外，任何组织或者个人不得以任何理由侵犯公民的通信自由和通信秘密。
  | S noCommunicationInterference source 40 "1"
    -- AI 层级原文：从句｜除因国家安全或者追查刑事犯罪的需要，由公安机关或者检察机关依照法律规定的程序对通信进行检查外
    | S
      | ADP "除"
      -- AI 层级原文：名词短语｜因国家安全或者追查刑事犯罪的需要
      | NOUN .advmod
        | ADP "因"
        -- AI 层级原文：名词短语｜国家安全或者追查刑事犯罪
        | NOUN
          -- AI 层级原文：名词短语｜国家安全
          | NOUN
            | NOUN "国家" =>
                model_word securityCountry : OrgId := stateNature.subject.id =>
                  { explanation := "国家是安全的归属方，不是检查的实际实施机关。",
                    value := .term securityCountry }
            | NOUN "安全" =>
                model_word root_field nationalSecurity : ObjectId := ⟨"cn.constitution.art28.nationalSecurity"⟩ =>
                  { explanation := "1982 年即见于本句；第二十八条到 1999 年才沿用该概念。",
                    value := .term nationalSecurity }
            , { formalization := fun node =>
                  export_term _root_.CnLaw.Semantics.Constitution.PublicOrder.maintainPublicOrder.nationalSecurityTerm => node }
          | CCONJ "或者" =>
              model_word eitherNeed : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
                { explanation := "两类需要择一即可；这一选择不免除机关和程序条件。",
                  value := .term eitherNeed }
          -- AI 层级原文：动词短语｜追查刑事犯罪
          | VERB .conj
            | VERB "追查" =>
                model_word investigation : ObjectId := ⟨"cn.constitution.art40.criminalInvestigation"⟩ =>
                  { explanation := "作为通信检查的调查需要，不等于个案已有有罪判决。",
                    value := .term investigation }
            | NOUN "刑事犯罪" =>
                model_word criminalMatter : ObjectId := ⟨"cn.constitution.art40.criminalMatter"⟩ =>
                  { explanation := "限定追查属于刑事犯罪事项，不把民事、行政事项直接纳入。",
                    value := .term criminalMatter }
        | PART "的"
        | NOUN "需要" =>
            model_word need :
              ((ObjectId → Option ObjectId → FactStatus) → ObjectId → Option ObjectId → FactStatus) :=
              (fun evidence ground object => evidence ground object) =>
              { explanation := "要求同一检查有这类实际需要；不是事由字样一出现就成立。",
                value := .term need }
      | PUNCT "，"
      -- AI 层级原文：名词短语｜由公安机关或者检察机关
      | NOUN .advmod
        | ADP "由"
        | PROPN "公安机关" =>
            model_word police : OrgType := publicSecurityType =>
              { explanation := "复用公安机关类别；个案实施主体须另核。", value := .term police }
        | CCONJ "或者" =>
            model_word eitherOrgan : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
              { explanation := "同一次检查由公安机关或检察机关实施。", value := .term eitherOrgan }
        | PROPN "检察机关" .conj =>
            model_word procuratorate : OrgType := peopleProcuratorateType =>
              { explanation := "由检察机关实施是另一机关分支，不等于检察机关作过决定即可。",
                value := .term procuratorate }
      -- AI 层级原文：名词短语｜依照法律规定的程序
      | NOUN .advmod
        | ADP "依照"
        -- AI 层级原文：名词短语·修饰｜法律规定的
        | NOUN .adjunction
          | NOUN "法律" =>
              model_word procedureSource : ObjectId := protectCommunication.law =>
                { explanation := "程序的依据必须是法律规定。", value := .term procedureSource }
          | VERB "规定" =>
              model_word prescription : ObjectId := ⟨"cn.constitution.art40.prescription"⟩ =>
                { explanation := "法律须规定该程序，不由本句拟制一套程序。", value := .term prescription }
          | PART "的"
        | NOUN "程序" =>
            model_word procedure : ObjectId := ⟨"cn.constitution.art40.legallyPrescribedProcedure"⟩ =>
              { explanation := "核验本次检查实际遵循的法定程序。", value := .term procedure }
      -- AI 层级原文：动词短语｜对通信进行检查
      | VERB
        | ADP "对"
        | NOUN "通信" =>
            model_word inspectedObject : ObjectId := protectCommunication.communication =>
              { explanation := "例外对象只限通信。", value := .term inspectedObject }
        | VERB "进行" =>
            model_word carriesOut : ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
              (fun actual act target => actual act target) =>
              { explanation := "核实施行检查及其通信对象，而非仅拟议、申请或批准。",
                value := .term carriesOut }
        | VERB "检查" =>
            model_word inspection : ObjectId := ⟨"cn.constitution.art40.communicationsInspection"⟩ =>
              { explanation := "须为本次通信检查，不能借同一机关的其他检查来排除禁止。",
                value := .term inspection }
      | PART "外"
    | PUNCT "，"
    -- AI 层级原文：名词短语｜任何组织或者个人
    | NOUN
      | DET "任何"
      | NOUN "组织" =>
          model_word organization : ObjectId := ⟨"cn.constitution.art40.organization"⟩ =>
            { explanation := "一般禁止的主体之一，不以属于实施检查的机关为前提。",
              value := .term organization }
      | CCONJ "或者"
      | NOUN "个人" .conj =>
          model_word individual : ObjectId := ⟨"cn.constitution.art40.individual"⟩ =>
            { explanation := "一般禁止同样适用于个人。", value := .term individual }
    -- AI 层级原文：动词短语｜不得以任何理由侵犯公民的通信自由和通信秘密
    | VERB
      | AUX "不得" =>
          model_word banModality : NKind := .prohibition =>
            { explanation := "排除同一行为适用所列例外后，禁止侵犯任一受保护权利。",
              value := .term banModality }
      -- AI 层级原文：名词短语｜以任何理由
      | NOUN .advmod
        | ADP "以"
        | DET "任何"
        | NOUN "理由" =>
            model_word reasons : ObjectId := ⟨"cn.constitution.art40.otherReasons"⟩ =>
              { explanation := "一般理由不能扩大本句列出的例外。", value := .term reasons }
      | VERB "侵犯" =>
          model_word disjunction : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
            { explanation := "侵犯任一项权利即满足本句行为范围。", value := .term disjunction }
      -- AI 层级原文：名词短语｜公民的通信自由和通信秘密
      | NOUN
        -- AI 层级原文：名词短语·修饰｜公民的
        | NOUN .adjunction
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word root_field citizen : ObjectId := protectListedOwnership.citizen =>
                  { explanation := "确认被侵犯权利所属的公民，不是行为人的身份。",
                    value := .term citizen }
          | PART "的"
        -- AI 层级原文：名词短语｜通信自由和通信秘密
        | NOUN
          -- AI 层级原文：名词短语｜通信自由
          | NOUN
            | NOUN "通信" =>
                model_word freedomScope : ObjectId := protectCommunication.communication =>
                  { explanation := "同一通信类型的自由。", value := .term freedomScope }
            | NOUN "自由" =>
                model_word freedom : ObjectId := protectCommunication.freedom =>
                  { explanation := "复用首句的自由。", value := .term freedom }
            , { formalization := fun node => use_term protectCommunication.communicationFreedomTerm => node }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜通信秘密
          | NOUN .conj
            | NOUN "通信" =>
                model_word secrecyScope : ObjectId := protectCommunication.communication =>
                  { explanation := "同一通信类型的秘密。", value := .term secrecyScope }
            | NOUN "秘密" =>
                model_word secrecy : ObjectId := protectCommunication.secrecy =>
                  { explanation := "复用首句的秘密。", value := .term secrecy }
            , { formalization := fun node => use_term protectCommunication.communicationSecrecyTerm => node }
      , { formalization := fun node =>
            model_phrase root_field prohibition :
              (CnLaw.RulePair.Rule CommunicationCase NKind FactStatus) :=
              { applies := fun f =>
                  let actor := (f.actorIs noCommunicationInterference.organization).or
                    (f.actorIs noCommunicationInterference.individual)
                  let infringed := noCommunicationInterference.disjunction
                    (f.infringes noCommunicationInterference.freedom)
                    (f.infringes noCommunicationInterference.secrecy)
                  f.inScope.and (f.citizen.and (actor.and infringed))
                blocked := fun f =>
                  let need := noCommunicationInterference.eitherNeed
                    (noCommunicationInterference.need f.necessaryFor noCommunicationInterference.nationalSecurity none)
                    (noCommunicationInterference.need f.necessaryFor noCommunicationInterference.investigation
                      (some noCommunicationInterference.criminalMatter))
                  let organ := noCommunicationInterference.eitherOrgan
                    (f.byOrgan noCommunicationInterference.police) (f.byOrgan noCommunicationInterference.procuratorate)
                  let inspected := noCommunicationInterference.carriesOut f.constitutes
                    noCommunicationInterference.inspection noCommunicationInterference.inspectedObject
                  let procedure := f.follows noCommunicationInterference.procedureSource
                    noCommunicationInterference.prescription noCommunicationInterference.procedure
                  inspected.and (need.and (organ.and procedure))
                effect := noCommunicationInterference.banModality } =>
            model_phrase prohibitionAt :
              ((Time : Type) → CommunicationKey Time →
                (CommunicationKey Time → CommunicationCase) → FactStatus) :=
              (fun _ key load => prohibition.activeStatus (load key)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CommunicationsProtection

/- CNLAW-EMBEDDED-TESTS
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
  -- findModuleOf? checks existence first. Only a declaration in this live
  -- document has no import index; the expected owner remains the same.
  let owner := (← findModuleOf? termKey).getD (← getEnv).mainModule
  unless owner ==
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
CNLAW-END-TESTS -/
