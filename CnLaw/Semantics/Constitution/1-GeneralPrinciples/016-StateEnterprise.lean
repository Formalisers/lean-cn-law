import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-!
# 宪法总纲：国有企业经营自主与民主管理

1993 年两款均由「国营企业」改为「国有企业」，首款不再列原有的两项前提。
不据这处改文断言跨法等义，也不把第二款保障民主管理的方式清单读成封闭列举。
-/
namespace CnLaw.Semantics.Constitution.StateEnterprise

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Generated.Constitution.RetainedParagraphs

formalized_article article16
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国营企业在服从国家的统一领导和全面完成国家计划的前提下，在法律规定的范围内，有经营管理的自主权。
  | S operateAutonomously source
      (open operateAutonomously in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 16 1 0
            return {
              source := source
              methods := [.literal]
              conclusion := "在法律规定范围内保障当版所指企业自主经营。"
              scopeNote := "1993 年删除服从统一领导和全面完成国家计划这两项列明前提，不代表其他法律不设约束。"
            },
         fun edition tree => do
            let old ← tree.boundWordValueAt ⟨`stateRun, .nominal⟩ "国营" stateRun
            let new ← tree.boundWordValueAt ⟨`stateOwned, .nominal⟩ "国有" stateOwned
            let [ownerCategory] := [old, new].filterMap id | none
            let run ← runEnterpriseAtNode tree
            let owned ← ownedEnterpriseAtNode tree
            let [enterprise] := [run, owned].filterMap id | none
            let statute ← (statuteAtNode tree).join
            let prescription ← (prescriptionAtNode tree).join
            let leader ← leaderAtNode tree
            let leadership ← leadershipAtNode tree
            let issuer ← planIssuerAtNode tree
            let plan ← planAtNode tree
            let oldOperation ← oldOperationAtNode tree
            let newOperation ← operationAtNode tree
            let inLaw ← (tree.boundWordValueAt ⟨`right, .modifier⟩ "内" right).join
            let law ← (tree.boundWordValueAt ⟨`legalScope, .nominal⟩ "范围" legalScope).join
            let legacy ← tree.boundWordValueAt ⟨`legacyConditions, .modifier⟩ "下" legacyConditions
            let follow ← tree.boundWordValueAt ⟨`follow, .predicate⟩ "服从" follow
            let fulfill ← tree.boundWordValueAt ⟨`fulfill, .predicate⟩ "完成" fulfill
            let oldModality ← tree.boundWordValueAt ⟨`oldRight, .nominal⟩ "自主权" oldRight
            let newModality ← tree.boundWordValueAt ⟨`newRight, .predicate⟩ "有权" newRight
            let [modality] := [oldModality, newModality].filterMap id | none
            let mustBeLegacy := !(editionFamily.recordedFrom articleEditionDefaults.windows .amended1993).contains edition
            guard (old.isSome == mustBeLegacy && legacy.isSome == mustBeLegacy &&
                   follow.isSome == mustBeLegacy && fulfill.isSome == mustBeLegacy &&
                   oldModality.isSome == mustBeLegacy && run.isSome == mustBeLegacy &&
                   leader.isSome == mustBeLegacy && leadership.isSome == mustBeLegacy &&
                   issuer.isSome == mustBeLegacy && plan.isSome == mustBeLegacy &&
                   oldOperation.isSome == mustBeLegacy && newOperation.isSome != mustBeLegacy)
            let rule := { (inLaw mustBeLegacy) with effect := modality }
            return (ownerCategory, rule, fun (inScope : FactStatus)
                (category : ObjectId → ObjectId → FactStatus)
                (legal : ObjectId → ObjectId → ObjectId → FactStatus)
                (fulfills : ObjectId → ObjectId → OrgId → FactStatus) =>
              let follows := match follow, leadership, leader with
                | some act, some target, some who => fulfills act target who
                | _, _, _ => .established
              let meetsPlan := match fulfill, plan, issuer with
                | some act, some target, some who => fulfills act target who
                | _, _, _ => .established
              rule.activeStatus (inScope, category enterprise ownerCategory,
                legal statute prescription law, follows, meetsPlan))⟩)
    | ([node_version retained_from .enacted1982 through .amended1988 =>
          -- AI 层级原文：名词短语｜国营企业
          (| NOUN
            | NOUN "国营" =>
                model_word stateRun : ObjectId := ⟨"cn.constitution.art16.stateRunEnterprise"⟩
                  at_slot ⟨`stateRun, .nominal⟩ =>
                    { explanation := "该版适用的企业类别；具体企业身份须查证。"
                      value := .term stateRun }
            | NOUN "企业" =>
                model_word runEnterprise : ObjectId := ⟨"cn.constitution.art16.enterpriseCategory"⟩ at_slot ⟨`runEnterprise, .nominal⟩ =>
                  { explanation := "旧版的主体仍是企业，须按国营性质核对。", value := .term runEnterprise }
            , { formalization := fun node => export_term stateRunTerm => node }),
        node_version retained_from .amended1993 =>
          -- AI 层级原文：名词短语｜国有企业
          (| NOUN
            | NOUN "国有" =>
                model_word stateOwned : ObjectId := ⟨"cn.constitution.art16.stateOwnedEnterprise"⟩
                  at_slot ⟨`stateOwned, .nominal⟩ =>
                    { explanation := "该版适用的企业类别；具体企业身份须查证。"
                      value := .term stateOwned }
            | NOUN "企业" =>
                model_word ownedEnterprise : ObjectId := ⟨"cn.constitution.art16.enterpriseCategory"⟩ at_slot ⟨`ownedEnterprise, .nominal⟩ =>
                  { explanation := "新版的主体仍是企业，不能以国有资产代替。", value := .term ownedEnterprise }
            , { formalization := fun node => export_term stateOwnedTerm => node })])
    | ([node_version retained_from .enacted1982 through .amended1988 =>
          -- AI 层级原文：介词短语·修饰｜在服从国家的统一领导和全面完成国家计划的前提下，
          (| ADP .adjunction
            | ADP "在"
            -- AI 层级原文：名词短语｜服从国家的统一领导和全面完成国家计划的前提
            | NOUN
              -- AI 层级原文：动词短语·修饰｜服从国家的统一领导和全面完成国家计划的
              | VERB .adjunction
                -- AI 层级原文：动词短语｜服从国家的统一领导
                | VERB
                  | VERB "服从" =>
                      model_word follow : ObjectId := ⟨"cn.constitution.art16.followUnifiedStateLeadership"⟩
                        at_slot ⟨`follow, .predicate⟩ =>
                          { explanation := "服从国家统一领导是旧版独立条件。", value := .term follow }
                  -- AI 层级原文：名词短语｜国家的统一领导
                  | NOUN
                    -- AI 层级原文：名词短语·修饰｜国家的
                    | NOUN .adjunction
                      | NOUN "国家" =>
                          model_word leader : OrgId := stateNature.subject.id at_slot ⟨`leader, .modifier⟩ =>
                            { explanation := "旧版服从的是国家的统一领导。", value := .term leader }
                      | PART "的"
                    | ADJ "统一" =>
                        model_word unity : ObjectId := ⟨"cn.constitution.art16.unifiedLeadership"⟩ at_slot ⟨`unity, .nominal⟩ =>
                          { explanation := "限定被服从的领导的统一性。", value := .term unity }
                    | NOUN "领导" =>
                        model_word leadership : ObjectId := ⟨"cn.constitution.art16.stateLeadership"⟩ at_slot ⟨`leadership, .nominal⟩ =>
                          { explanation := "旧版第一项前提的客体。", value := .term leadership }
                | CCONJ "和"
                -- AI 层级原文：动词短语｜全面完成国家计划
                | VERB .conj
                  | ADV "全面"
                  | VERB "完成" =>
                      model_word fulfill : ObjectId := ⟨"cn.constitution.art16.fulfillStatePlanCompletely"⟩
                        at_slot ⟨`fulfill, .predicate⟩ =>
                          { explanation := "全面完成国家计划是另一项旧版条件。", value := .term fulfill }
                  -- AI 层级原文：名词短语｜国家计划
                  | NOUN
                    | NOUN "国家" =>
                        model_word planIssuer : OrgId := stateNature.subject.id at_slot ⟨`planIssuer, .nominal⟩ =>
                          { explanation := "限定计划所属的主体，而非完成计划的企业。", value := .term planIssuer }
                    | NOUN "计划" =>
                        model_word plan : ObjectId := ⟨"cn.constitution.art16.statePlan"⟩ at_slot ⟨`plan, .nominal⟩ =>
                          { explanation := "另一旧版前提要求全面完成国家计划。", value := .term plan }
                | PART "的"
              | NOUN "前提" =>
                  model_word precondition : ObjectId := ⟨"cn.constitution.art16.historicalPreconditions"⟩ at_slot ⟨`precondition, .nominal⟩ =>
                    { explanation := "旧版并列的两个前提，不能只查其一。", value := .term precondition }
            | ADP "下" =>
                model_word legacyConditions : Bool := true at_slot ⟨`legacyConditions, .modifier⟩ =>
                  { explanation := "旧版明确要求两项共同成立；此处不引用别条同形的「领导」解释。",
                    value := .term legacyConditions }
            | PUNCT "，"),
        node_version retained_from .amended1993 absent])
    -- AI 层级原文：动词短语｜在法律规定的范围内，有经营管理的自主权
    | VERB
      -- AI 层级原文：介词短语·修饰｜在法律规定的范围内
      | ADP .adjunction
        | ADP "在"
        -- AI 层级原文：名词短语｜法律规定的范围
        | NOUN
          -- AI 层级原文：名词短语·修饰｜法律规定的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜法律规定
            | NOUN
              | NOUN "法律" =>
                  model_word statute : ObjectId := ⟨"cn.constitution.art16.managementStatute"⟩ at_slot ⟨`statute, .nominal⟩ =>
                    { explanation := "法定范围来自适用的法律。", value := .term statute }
              | NOUN "规定" =>
                  model_word prescription : ObjectId := ⟨"cn.constitution.art16.managementPrescription"⟩ at_slot ⟨`prescription, .nominal⟩ =>
                    { explanation := "须有适用于经营的规定。", value := .term prescription }
            | PART "的"
          | NOUN "范围" =>
              model_word legalScope : ObjectId := ⟨"cn.constitution.art16.statutoryManagementScope"⟩
                at_slot ⟨`legalScope, .nominal⟩ =>
                  { explanation := "新版仍须在法律规定的范围内。", value := .term legalScope }
        | ADP "内" =>
            model_word right :
              (Bool → CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              (fun hasLegacy =>
                { applies := fun (inScope, enterprise, withinLaw, follows, fulfills) =>
                    let legacy := if hasLegacy then follows.and fulfills else .established
                    inScope.and ((enterprise.and withinLaw).and legacy)
                  blocked := fun _ => .negated
                  effect := .right })
              at_slot ⟨`right, .modifier⟩ =>
                { explanation := "各版均保留法律范围条件；旧版另要求服从统一领导并全面完成国家计划。",
                  value := .term right }
      | ([node_version retained_from .enacted1982 through .amended1988 =>
            -- AI 层级原文：动词短语｜，有经营管理的自主权
            (| VERB
              | PUNCT "，"
              | VERB "有" =>
                  model_word holding : ObjectId := ⟨"cn.constitution.art16.holdsAutonomy"⟩ at_slot ⟨`holding, .predicate⟩ =>
                    { explanation := "动词指向旧版的自主权。", value := .term holding }
              -- AI 层级原文：名词短语｜经营管理的自主权
              | NOUN
                -- AI 层级原文：动词短语·修饰｜经营管理的
                | VERB .adjunction
                  | VERB "经营" =>
                      model_word oldOperation : ObjectId := ⟨"cn.constitution.art16.enterpriseOperation"⟩ at_slot ⟨`oldOperation, .modifier⟩ =>
                        { explanation := "旧版自主权的经营方面。", value := .term oldOperation }
                  | VERB "管理" =>
                      model_word oldManagement : ObjectId := ⟨"cn.constitution.art16.enterpriseManagement"⟩ at_slot ⟨`oldManagement, .modifier⟩ =>
                        { explanation := "旧版自主权的管理方面。", value := .term oldManagement }
                  | PART "的"
                | NOUN "自主权" =>
                    model_word oldRight : NKind := .right at_slot ⟨`oldRight, .nominal⟩ =>
                      { explanation := "旧版以名词「自主权」明示权利；条件仍由原文限定。"
                        value := .term oldRight }),
          node_version retained_from .amended1993 =>
            -- AI 层级原文：动词短语｜有权自主经营
            (| VERB
              | AUX "有权" =>
                  model_word newRight : NKind := .right at_slot ⟨`newRight, .predicate⟩ =>
                    { explanation := "新版在法定范围内有自主经营的权利。", value := .term newRight }
              | ADV "自主"
              | VERB "经营" =>
                  model_word operation : ObjectId := ⟨"cn.constitution.art16.enterpriseOperation"⟩ at_slot ⟨`operation, .predicate⟩ =>
                    { explanation := "新版明确的是在法定范围内自主经营。", value := .term operation })])
    | PUNCT "。"

  -- AI 层级原文：句子｜国营企业依照法律规定，通过职工代表大会和其他形式，实行民主管理。
  | S democraticManagement source
      (open democraticManagement in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 16 2 0
            return {
              source := source
              methods := [.literal]
              conclusion := "当版所指企业通过职工代表大会和其他形式依法实行民主管理。"
              scopeNote := "方式开放；某种未列方式是否适用须依法核对，不以本款决定个案效力。"
            },
         fun edition tree => do
            let old ← tree.boundWordValueAt ⟨`stateRun, .nominal⟩ "国营" stateRun
            let new ← tree.boundWordValueAt ⟨`stateOwned, .nominal⟩ "国有" stateOwned
            let [enterprise] := [old, new].filterMap id | none
            let modern := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1993).contains edition
            guard (new.isSome == modern)
            let duty ← (tree.boundWordValueAt ⟨`democracy, .predicate⟩ "实行" democracy).join
            let methods ← (tree.boundWordValueAt ⟨`methods, .nominal⟩ "管理" methods).join
            let law ← (tree.boundWordValueAt ⟨`law, .nominal⟩ "规定" law).join
            let statute ← (statuteAtNode tree).join
            let oldEnterprise ← runEnterpriseAtNode tree
            let newEnterprise ← ownedEnterpriseAtNode tree
            let [kind] := [oldEnterprise, newEnterprise].filterMap id | none
            let workers ← (workersAtNode tree).join
            let representation ← (representationAtNode tree).join
            let openForm ← (openFormAtNode tree).join
            let democratic ← (democraticCharacterAtNode tree).join
            let congress ← (tree.boundWordValueAt ⟨`congress, .nominal⟩ "大会" congress).join
            let other ← (tree.boundWordValueAt ⟨`others, .nominal⟩ "形式" others).join
            return (enterprise, duty, methods, fun (scope : FactStatus)
                (classify legal modes : ObjectId → ObjectId → FactStatus) =>
              let covered := classify kind enterprise
              let congressForWorkers := (modes congress workers).and (modes congress representation)
              (duty.activeStatus (scope, covered),
                methods (scope.and (covered.and (legal statute law)),
                  (modes congress democratic).and congressForWorkers,
                  (modes other democratic).and (modes other openForm))))⟩)
    | ([node_version retained_from .enacted1982 through .amended1988 =>
          -- AI 层级原文：名词短语｜国营企业
          (| NOUN
            | NOUN "国营" =>
                model_word stateRun : ObjectId := operateAutonomously.stateRun
                  at_slot ⟨`stateRun, .nominal⟩ =>
                    { explanation := "该版适用的企业类别；具体企业身份须查证。"
                      value := .term stateRun }
            | NOUN "企业" =>
                model_word runEnterprise : ObjectId := ⟨"cn.constitution.art16.enterpriseCategory"⟩ at_slot ⟨`runEnterprise, .nominal⟩ =>
                  { explanation := "第二区分旧版国营企业和新版国有企业。", value := .term runEnterprise }
            , { formalization := fun node => use_term operateAutonomously.stateRunTerm => node }),
        node_version retained_from .amended1993 =>
          -- AI 层级原文：名词短语｜国有企业
          (| NOUN
            | NOUN "国有" =>
                model_word stateOwned : ObjectId := operateAutonomously.stateOwned
                  at_slot ⟨`stateOwned, .nominal⟩ =>
                    { explanation := "该版适用的企业类别；具体企业身份须查证。"
                      value := .term stateOwned }
            | NOUN "企业" =>
                model_word ownedEnterprise : ObjectId := ⟨"cn.constitution.art16.enterpriseCategory"⟩ at_slot ⟨`ownedEnterprise, .nominal⟩ =>
                  { explanation := "仍须核对具体企业身份。", value := .term ownedEnterprise }
            , { formalization := fun node => use_term operateAutonomously.stateOwnedTerm => node })])
    | VERB
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照"
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律" =>
              model_word statute : ObjectId := ⟨"cn.constitution.art16.democraticManagementStatute"⟩ at_slot ⟨`statute, .nominal⟩ =>
                { explanation := "此法源约束实际管理方式。", value := .term statute }
          | NOUN "规定" =>
              model_word law : ObjectId := ⟨"cn.constitution.art16.democraticManagementLegalBasis"⟩
                at_slot ⟨`law, .nominal⟩ =>
                  { explanation := "具体方式合法所依据的规定，区别于实行民主管理的职责。"
                    value := .term law }
      | PUNCT "，"
      -- AI 层级原文：介词短语·修饰｜通过职工代表大会和其他形式
      | ADP .adjunction
        | ADP "通过"
        -- AI 层级原文：名词短语｜职工代表大会和其他形式
        | NOUN
          -- AI 层级原文：名词短语｜职工代表大会
          | NOUN export_term workersCongressTerm
            | NOUN "职工" =>
                model_word workers : ObjectId := ⟨"cn.constitution.art16.congressWorkers"⟩ at_slot ⟨`workers, .nominal⟩ =>
                  { explanation := "大会所代表的职工群体。", value := .term workers }
            | NOUN "代表" =>
                model_word representation : ObjectId := ⟨"cn.constitution.art16.congressRepresentation"⟩ at_slot ⟨`representation, .nominal⟩ =>
                  { explanation := "大会须具有职工代表关系，而非任意会议。", value := .term representation }
            | NOUN "大会" =>
                model_word congress : ObjectId := ⟨"cn.constitution.art16.workersCongress"⟩
                  at_slot ⟨`congress, .nominal⟩ =>
                    { explanation := "职工代表大会是明列方式，不是唯一方式。", value := .term congress }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜其他形式
          | NOUN .conj
            | ADJ "其他" =>
                model_word openForm : ObjectId := ⟨"cn.constitution.art16.openManagementMethod"⟩ at_slot ⟨`openForm, .nominal⟩ =>
                  { explanation := "方式开放，但具体其他方式仍须核证。", value := .term openForm }
            | NOUN "形式" =>
                model_word others : ObjectId := ⟨"cn.constitution.art16.otherDemocraticManagementMethod"⟩
                  at_slot ⟨`others, .nominal⟩ =>
                    { explanation := "是否存在并依法适用其他方式须取证，不列封闭清单。"
                      value := .term others }
        , { description := "职工代表大会是明列方式；其他方式开放但仍须合法。" }
      | PUNCT "，"
      | VERB "实行" =>
          model_word democracy :
            (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
            { applies := fun (inScope, enterprise) => inScope.and enterprise
              blocked := fun _ => .negated
              effect := .duty }
            at_slot ⟨`democracy, .predicate⟩ =>
              { explanation := "实行民主管理是一项职责，不以某次选择何种方式作为职责是否存在的前提。",
                value := .term democracy }
      -- AI 层级原文：名词短语｜民主管理
      | NOUN export_term democraticManagementTerm
        | ADJ "民主" =>
            model_word democraticCharacter : ObjectId := ⟨"cn.constitution.art16.democraticManagementCharacter"⟩ at_slot ⟨`democraticCharacter, .nominal⟩ =>
              { explanation := "限定管理方式；不是企业权属。", value := .term democraticCharacter }
        | NOUN "管理" =>
            model_word methods : (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (withinLaw, congress, other) => withinLaw.and (congress.or other))
              at_slot ⟨`methods, .nominal⟩ =>
                { explanation := "区分职责本身与具体方式的合法适用；未知的其他方式不能视为被否定。",
                  value := .term methods }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateEnterprise

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.StateEnterprise

private def sentences := article16.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard operateAutonomously.stateRun != operateAutonomously.stateOwned

#guard (operateAutonomously.modelAt .enacted1982).any (fun m =>
  m.expected.2.1.effect == .right &&
  m.expected.2.1.activeStatus (.established, .established, .established, .established, .negated) == .negated)
#guard (operateAutonomously.modelAt .amended1988).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .established, .undetermined, .established)
    == .undetermined)
#guard (operateAutonomously.modelAt .amended1993).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .established, .undetermined, .negated) == .established)
#guard (operateAutonomously.modelAt .amended2018).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .undetermined, .established, .established)
    == .undetermined)

#guard (democraticManagement.modelAt .enacted1982).any (fun m => m.expected.1 == operateAutonomously.stateRun)
#guard (democraticManagement.modelAt .amended2018).any (fun m =>
  m.expected.1 == operateAutonomously.stateOwned && m.expected.2.1.effect == .duty &&
  m.expected.2.1.activeStatus (.established, .established) == .established &&
  m.expected.2.2.1 (.established, .negated, .established) == .established &&
  m.expected.2.2.1 (.established, .negated, .undetermined) == .undetermined &&
  m.expected.2.2.1 (.negated, .established, .negated) == .negated)

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2].all fun p =>
      let rs := sentences.filter (fun r =>
        r.source.provision.edition == ref.key && r.source.provision.paragraph == toString p)
      (sourceAt? ref 16 p).any fun original =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == original.quotation)

private def autonomy (e : Edition) (law leads plan : FactStatus) :=
  (operateAutonomously.modelAt e).map fun m =>
    m.expected.2.2 .established
      (fun kind id => if kind == operateAutonomously.runEnterprise && id == m.expected.1 then .established else .negated)
      (fun statute prescription id => if id == operateAutonomously.legalScope && statute == operateAutonomously.statute &&
        prescription == operateAutonomously.prescription then law else .negated)
      (fun id object who =>
        if id == operateAutonomously.follow && object == operateAutonomously.leadership &&
          who == operateAutonomously.leader then leads
        else if id == operateAutonomously.fulfill && object == operateAutonomously.plan &&
          who == operateAutonomously.planIssuer then plan else .negated)

#guard autonomy .amended1988 .established .negated .established == some .negated
#guard autonomy .amended1988 .established .established .undetermined == some .undetermined
#guard autonomy .amended1993 .established .negated .undetermined == some .established
#guard autonomy .amended2018 .undetermined .established .established == some .undetermined

private def management (e : Edition) (law congress other : FactStatus) :=
  (democraticManagement.modelAt e).map fun m =>
    m.expected.2.2.2 .established
      (fun kind id => if kind == democraticManagement.runEnterprise && id == m.expected.1 then .established else .negated)
      (fun statute id => if id == democraticManagement.law && statute == democraticManagement.statute
        then law else .negated)
      (fun id facet => if id == democraticManagement.congress &&
          [democraticManagement.workers, democraticManagement.representation, democraticManagement.democraticCharacter].contains facet
        then congress
        else if id == democraticManagement.others &&
          [democraticManagement.openForm, democraticManagement.democraticCharacter].contains facet then other else .negated)

#guard management .amended2018 .established .negated .established == some (.established, .established)
#guard management .amended2018 .undetermined .established .negated == some (.established, .undetermined)
#guard management .enacted1982 .established .established .negated == some (.established, .established)
#guard management .amended1993 .negated .established .established == some (.established, .negated)

#guard (operateAutonomously.termOccurrencesAt .enacted1982).any fun e =>
  e.declaresTerm && e.spelling == "国营企业"
#guard (operateAutonomously.termOccurrencesAt .amended1993).any fun e =>
  e.declaresTerm && e.spelling == "国有企业"
#guard (democraticManagement.termOccurrencesAt .amended2018).any fun e =>
  !e.declaresTerm && e.spelling == "国有企业"
#guard (democraticManagement.termOccurrencesAt .enacted1982).any fun e =>
  e.declaresTerm && e.spelling == "民主管理"

private def removeBound (slot : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal category token =>
        if category.anchor.any (·.slot == slot) then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else label
      | _ => label
    RoseTree.node result children

#guard [`follow, `fulfill, `oldRight].all fun slot =>
  ((operateAutonomously.retainedSyntax .enacted1982).join).any fun real =>
    let bad := removeBound slot real
    (real.components.map (·.text)) == (bad.components.map (·.text)) &&
    (operateAutonomously.retainedSource.evaluate .enacted1982 bad).isNone
#guard ((democraticManagement.retainedSyntax .amended2018).join).any fun real =>
  let bad := removeBound `others real
  (real.components.map (·.text)) == (bad.components.map (·.text)) &&
  (democraticManagement.retainedSource.evaluate .amended2018 bad).isNone


#guard ((operateAutonomously.retainedSyntax .amended1993).join).any fun real =>
  let bad := removeBound `newRight real
  (real.components.map (·.text)) == (bad.components.map (·.text)) &&
  (operateAutonomously.retainedSource.evaluate .amended1993 bad).isNone

#guard (operateAutonomously.modelAt .amended1988).any (fun m =>
  m.expected.2.2 .established (fun _ _ => .established) (fun _ _ _ => .established)
    (fun act target _ =>
      if act == operateAutonomously.follow && target == operateAutonomously.plan then .established
      else if act == operateAutonomously.fulfill && target == operateAutonomously.plan then .established
      else .negated) == .negated)
#guard (democraticManagement.modelAt .amended2018).any (fun m =>
  m.expected.2.2.2 .established (fun _ _ => .established) (fun _ _ => .established)
    (fun mode facet =>
      if mode == democraticManagement.congress then
        if facet == democraticManagement.representation then .undetermined else .established
      else .negated) == (.established, .undetermined))
#guard ((operateAutonomously.retainedSyntax .amended1988).join).any fun real =>
  let bad := removeBound `plan real
  (real.components.map (·.text)) == (bad.components.map (·.text)) &&
  (operateAutonomously.retainedSource.evaluate .amended1988 bad).isNone
CNLAW-END-TESTS -/
