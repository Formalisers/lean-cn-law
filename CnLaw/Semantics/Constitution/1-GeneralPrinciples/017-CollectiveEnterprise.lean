import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»

/-!
# 宪法总纲：集体经济组织的自主与民主管理

1993 年删除接受国家计划指导的前提，保留遵守有关法律。
同年改写第二款主体及「依照法律规定」的位置；不把旧版明确的全体劳动者主体自动带入新版。
-/
namespace CnLaw.Semantics.Constitution.CollectiveEnterprise

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.StateEnterprise

formalized_article article17
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜集体经济组织在接受国家计划指导和遵守有关法律的前提下，有独立进行经济活动的自主权。
  | S economicAutonomy source
      (open economicAutonomy in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 17 1 0
            return {
              source := source
              methods := [.literal]
              conclusion := "符合当版所列条件的集体经济组织有独立进行经济活动的自主权。"
              scopeNote := "1993 年删除接受国家计划指导的前提；保留须遵守有关法律。"
            },
         fun e tree => do
            let group ← (tree.boundWordValueAt ⟨`organization, .nominal⟩ "组织" organization).join
            let rule ← (tree.boundWordValueAt ⟨`autonomy, .predicate⟩ "有" autonomy).join
            let kind ← (tree.boundWordValueAt ⟨`right, .nominal⟩ "自主权" autonomyModality).join
            let obey ← (tree.boundWordValueAt ⟨`compatibleLaw, .predicate⟩ "遵守" compatibleLaw).join
            let old ← tree.boundWordValueAt ⟨`planDirection, .predicate⟩ "接受" planDirection
            let legacy := !(editionFamily.recordedFrom articleEditionDefaults.windows .amended1993).contains e
            guard (old.isSome == legacy)
            let effective := { (rule legacy) with effect := kind }
            return (group, effective, fun (scope : FactStatus) (identity evidence : ObjectId → FactStatus) =>
              effective.activeStatus (scope, identity group, evidence obey, old.elim .established evidence))⟩)
    -- AI 层级原文：名词短语｜集体经济组织
    | NOUN export_term collectiveOrganizationTerm
      | ADJ "集体"
      | NOUN "经济"
      | NOUN "组织" =>
          model_word organization : ObjectId := ⟨"cn.constitution.art17.collectiveEconomicOrganization"⟩
            at_slot ⟨`organization, .nominal⟩ =>
              { explanation := "这里是一般组织类别，不限于第八条农村经济组织，也不由名称推定已归类。",
                value := .term organization }
    -- AI 层级原文：介词短语·修饰｜在接受国家计划指导和遵守有关法律的前提下
    | ADP .adjunction
      | ADP "在"
      -- AI 层级原文：名词短语｜接受国家计划指导和遵守有关法律的前提
      | NOUN
        -- AI 层级原文：动词短语·修饰｜接受国家计划指导和遵守有关法律的
        | VERB .adjunction
          | ([node_version retained_from .enacted1982 through .amended1988 =>
                -- AI 层级原文：动词短语｜接受国家计划指导
                (| VERB
                  | VERB "接受" =>
                      model_word planDirection : ObjectId := ⟨"cn.constitution.art17.planGuidance"⟩
                        at_slot ⟨`planDirection, .predicate⟩ =>
                        { explanation := "旧版额外要求接受国家计划指导，删除后不再是本句条件。",
                          value := .term planDirection }
                  -- AI 层级原文：名词短语｜国家计划指导
                  | NOUN
                    | NOUN "国家"
                    | NOUN "计划"
                    | NOUN "指导"),
              node_version retained_from .amended1993 absent])
          | ([node_version retained_from .enacted1982 through .amended1988 =>
                ClauseTree.writtenToken .CCONJ "和",
              node_version retained_from .amended1993 absent])
          -- AI 层级原文：动词短语｜遵守有关法律
          | VERB
            | VERB "遵守" =>
                model_word compatibleLaw : ObjectId := ⟨"cn.constitution.art17.complyRelevantLaw"⟩
                  at_slot ⟨`compatibleLaw, .predicate⟩ =>
                    { explanation := "各版均要求遵守有关法律。", value := .term compatibleLaw }
            -- AI 层级原文：名词短语｜有关法律
            | NOUN
              | ADJ "有关"
              | NOUN "法律"
          | PART "的"
        | NOUN "前提"
      | ADP "下"
    | PUNCT "，"
    -- AI 层级原文：动词短语｜有独立进行经济活动的自主权
    | VERB
      | VERB "有" =>
          model_word autonomy :
            (Bool → CnLaw.RulePair.Rule
              (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
            (fun requiresPlan =>
              { applies := fun (inScope, collectiveOrganization, observesLaw, acceptsPlan) =>
                  let plan := if requiresPlan then acceptsPlan else .established
                  inScope.and ((collectiveOrganization.and observesLaw).and plan)
                blocked := fun _ => .negated
                effect := .right })
            at_slot ⟨`autonomy, .predicate⟩ =>
              { explanation := "旧版两项前提须共同具备；新版不使用计划指导证据作为本句前提。",
                value := .term autonomy }
      -- AI 层级原文：名词短语｜独立进行经济活动的自主权
      | NOUN
        -- AI 层级原文：动词短语·修饰｜独立进行经济活动的
        | VERB .adjunction
          | ADV "独立"
          | VERB "进行"
          -- AI 层级原文：名词短语｜经济活动
          | NOUN
            | NOUN "经济"
            | NOUN "活动"
          | PART "的"
        | NOUN "自主权" =>
            model_word autonomyModality : NKind := .right at_slot ⟨`right, .nominal⟩ =>
              { explanation := "组织有独立进行经济活动的自主权，适用条件取各版原文。"
                value := .term autonomyModality }
    | PUNCT "。"

  -- AI 层级原文：句子｜集体经济组织依照法律规定实行民主管理，由它的全体劳动者选举和罢免管理人员，决定经营管理的重大问题。
  | S democraticGovernance source
      (open democraticGovernance in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 17 2 0
            return {
              source := source
              methods := [.literal]
              conclusion := "集体经济组织实行民主管理；选举、罢免与重大决策的行动者和限定按各版查证。"
              scopeNote := "旧版明列全体劳动者。新版不从本文直接确定参加主体，也不以引文位置代替法律依据。"
            },
         fun edition tree => do
            let group ← (tree.boundWordValueAt ⟨`organization, .nominal⟩ "组织" organization).join
            let duty ← (tree.boundWordValueAt ⟨`democracy, .predicate⟩ "实行" democracy).join
            let (operation, _) ← (tree.boundWordValueAt ⟨`decisions, .predicate⟩ "决定" decisions).join
            let before ← tree.boundWordValueAt ⟨`oldLaw, .nominal⟩ "规定" oldLaw
            let actor ← tree.boundWordValueAt ⟨`workers, .nominal⟩ "劳动者" workers
            let after ← tree.boundWordValueAt ⟨`newLaw, .nominal⟩ "规定" newLaw
            let election ← (tree.boundWordValueAt ⟨`elect, .coordination⟩ "选举" elect).join
            let removal ← (tree.boundWordValueAt ⟨`remove, .coordination⟩ "罢免" remove).join
            let selection ← (tree.boundWordValueAt ⟨`majorQuestion, .nominal⟩ "问题" majorQuestion).join
            let modern := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1993).contains edition
            guard (after.isSome == modern && before.isSome != modern && actor.isSome != modern)
            return (group, duty before.isSome, operation actor.isSome after.isSome,
              fun (majorRequiresBasis : Bool) (scope : FactStatus)
                  (identity legal conduct : ObjectId → FactStatus) =>
                let typedDuty := duty before.isSome
                let category := identity group
                let facts := (scope, category, actor.elim .established identity, after.elim .established legal,
                    conduct election, conduct removal, conduct selection)
                let defaultResult := operation actor.isSome after.isSome facts
                let major := if majorRequiresBasis then defaultResult.2.2
                  else (operation actor.isSome false facts).2.2
                (typedDuty.activeStatus (scope, category, before.elim .established legal),
                  (defaultResult.1, defaultResult.2.1, major)))⟩)
    -- AI 层级原文：名词短语｜集体经济组织
    | NOUN
      | ADJ "集体"
      | NOUN "经济"
      | NOUN "组织" =>
          model_word organization : ObjectId := economicAutonomy.organization
            at_slot ⟨`organization, .nominal⟩ =>
              { explanation := "直接复用首款的同一组织类别。", value := .term organization }
      , { formalization := fun node => use_term economicAutonomy.collectiveOrganizationTerm => node }
    -- AI 层级原文：动词短语｜依照法律规定实行民主管理
    | VERB
      | ([node_version retained_from .enacted1982 through .amended1988 =>
            -- AI 层级原文：介词短语·修饰｜依照法律规定
            (| ADP .adjunction
              | ADP "依照"
              -- AI 层级原文：名词短语｜法律规定
              | NOUN
                | NOUN "法律"
                | NOUN "规定" =>
                    model_word oldLaw : ObjectId := ⟨"cn.constitution.art17.managementLegalBasis"⟩
                      at_slot ⟨`oldLaw, .nominal⟩ =>
                      { explanation := "旧版「依照法律规定」直接连接实行民主管理。",
                        value := .term oldLaw }),
          node_version retained_from .amended1993 absent])
      | VERB "实行" =>
          model_word democracy :
            (Bool → CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
            (fun expressBasis =>
              { applies := fun (inScope, group, basis) =>
                  inScope.and (group.and (if expressBasis then basis else .established))
                blocked := fun _ => .negated
                effect := .duty })
            at_slot ⟨`democracy, .predicate⟩ =>
              { explanation := "新版仍有民主管理职责；「依照法律规定」在新版接后续人事与决策。",
                value := .term democracy }
      -- AI 层级原文：名词短语｜民主管理
      | NOUN
        | ADJ "民主"
        | NOUN "管理"
        , { formalization := fun node => use_term democraticManagement.democraticManagementTerm => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜由它的全体劳动者选举和罢免管理人员，决定经营管理的重大问题
    | VERB
      | ([node_version retained_from .enacted1982 through .amended1988 =>
            -- AI 层级原文：介词短语·修饰｜由它的全体劳动者
            (| ADP .adjunction
              | ADP "由"
              -- AI 层级原文：名词短语｜它的全体劳动者
              | NOUN
                | PRON "它"
                | PART "的"
                | DET "全体"
                | NOUN "劳动者" =>
                    model_word workers : ObjectId := ⟨"cn.constitution.art17.allWorkersOfOrganization"⟩
                      at_slot ⟨`workers, .nominal⟩ =>
                      { explanation := "旧版明列该组织全体劳动者共同参与，不指每一个人可单独决定。",
                        value := .term workers }),
          node_version retained_from .amended1993 =>
            -- AI 层级原文：介词短语·修饰｜依照法律规定
            (| ADP .adjunction
              | ADP "依照"
              -- AI 层级原文：名词短语｜法律规定
              | NOUN
                | NOUN "法律"
                | NOUN "规定" =>
                    model_word newLaw : ObjectId := ⟨"cn.constitution.art17.decisionLegalBasis"⟩
                      at_slot ⟨`newLaw, .nominal⟩ =>
                      { explanation := "新版明确给人事和重大决策组留下法定依据。"
                        value := .term newLaw }
              , { description := "新版「依照法律规定」的可比较修饰范围。"
                  syntaxCandidates := [{
                    key := some `personnelOnly
                    fromTargets := [`collectiveOperations]
                    target := `personnelOperations
                    reason := "近接「选举和罢免」允许较窄读法；默认把两个并列谓语都放入同一修饰范围。" }] })])
      -- AI 层级原文：动词短语｜选举和罢免管理人员，决定经营管理的重大问题
      | VERB
        -- AI 层级原文：动词短语｜选举和罢免管理人员
        | VERB
          -- AI 层级原文：动词短语｜选举和罢免
          | VERB
            | VERB "选举" =>
                model_word elect : ObjectId := ⟨"cn.constitution.art17.elect"⟩
                  at_slot ⟨`elect, .coordination⟩ =>
                    { explanation := "选举管理人员。", value := .term elect }
            | CCONJ "和"
            | VERB "罢免" .conj =>
                model_word remove : ObjectId := ⟨"cn.constitution.art17.remove"⟩
                  at_slot ⟨`remove, .coordination⟩ =>
                    { explanation := "罢免管理人员；与选举分开。", value := .term remove }
          -- AI 层级原文：名词短语｜管理人员
          | NOUN
            | NOUN "管理"
            | NOUN "人员"
          , { description := "选举、罢免共用管理人员这一对象。"
              syntaxRef := some `personnelOperations }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜决定经营管理的重大问题
        | VERB .conj
          | VERB "决定" =>
              model_word decisions :
                ((Bool → Bool →
                  FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus →
                  FactStatus × FactStatus × FactStatus) ×
                  SyntaxModelAlternative true
                    (fun requireBasis (basis : FactStatus) => if requireBasis then basis else .established)) :=
                ((fun namesWorkers expressBasis (inScope, group, workerBody, basis, election, removal, majorDecision) =>
                  let actor := if namesWorkers then workerBody else .established
                  let law := if expressBasis then basis else .established
                  let covered := inScope.and ((group.and actor).and law)
                  (covered.and election, covered.and removal, covered.and majorDecision)),
                 { key := `personnelOnly, model := false, evidence := .different .undetermined (by decide) })
                at_slot ⟨`decisions, .predicate⟩ =>
                  { explanation := "三项行动各自核对；共同限定不把选举、罢免和决定错误地写成互为条件。",
                    value := .term decisions }
          -- AI 层级原文：名词短语｜经营管理的重大问题
          | NOUN
            -- AI 层级原文：名词短语·修饰｜经营管理的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜经营管理
              | NOUN
                | NOUN "经营"
                | NOUN "管理"
              | PART "的"
            | ADJ "重大"
            | NOUN "问题" =>
                model_word majorQuestion : ObjectId := ⟨"cn.constitution.art17.majorQuestion"⟩
                  at_slot ⟨`majorQuestion, .nominal⟩ =>
                    { explanation := "决策限于经营管理的重大问题。", value := .term majorQuestion }
        , { description := "人事与重大经营决策构成并列谓语组。"
            syntaxRef := some `collectiveOperations }

    | PUNCT "。"

/-- A narrower syntax choice never licenses a decision: it only removes this
particular syntactic premise from the major-decision branch. -/
def governanceForSyntaxTree (tree : ClauseTree ReviewTypeBinding) (choice : Option Lean.Name := none) :
    Except SyntaxSelectionError Bool := do
  let personnelOnly := democraticGovernance.decisions.2
  if choice == some personnelOnly.key then
    let candidates ← tree.checkedSyntaxCandidates
    if (candidates.any fun c => c.key == choice) &&
        !tree.matchesSyntaxAttachment personnelOnly.key []
          ["选举和罢免管理人员，决定经营管理的重大问题"] "选举和罢免管理人员" then
      throw .invalidCandidateTree
  tree.selectSyntaxModel choice true [personnelOnly]

def governanceForSyntax (edition : Edition) (choice : Option Lean.Name := none) :
    Except SyntaxSelectionError
      (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
        FactStatus × FactStatus × FactStatus × FactStatus) := do
  let some tree := (democraticGovernance.retainedSyntax edition).join | throw .invalidCandidateTree
  let some model := democraticGovernance.modelAt edition | throw .invalidCandidateTree
  let majorBasis ← governanceForSyntaxTree tree choice
  return model.expected.2.2.2 majorBasis

end CnLaw.Semantics.Constitution.CollectiveEnterprise
