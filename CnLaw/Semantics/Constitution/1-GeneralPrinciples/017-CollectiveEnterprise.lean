import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

/-!
# 宪法总纲：集体经济组织的自主与民主管理

1993 年删除接受国家计划指导的前提，保留遵守有关法律。
同年改写第二款主体及「依照法律规定」的位置；不把旧版明确的全体劳动者主体自动带入新版。
-/
namespace CnLaw.Semantics.Constitution.CollectiveEnterprise

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.StateEnterprise
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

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
            let plan ← guidancePlanAtNode tree
            let issuer ← guidanceIssuerAtNode tree
            let guidance ← guidanceAtNode tree
            let requiredLaw ← (lawAtNode tree).join
            let lawfulScope ← (relevanceAtNode tree).join
            let [_, _, _] := [conductAtNode tree, activityDomainAtNode tree, activityAtNode tree].filterMap (·.join) | none
            let legacy := !(editionFamily.recordedFrom articleEditionDefaults.windows .amended1993).contains e
            guard (old.isSome == legacy && plan.isSome == legacy && issuer.isSome == legacy &&
              guidance.isSome == legacy)
            let effective := { (rule legacy) with effect := kind }
            return (group, effective, fun (scope : FactStatus) (identity : ObjectId → FactStatus)
                (lawEvidence : ObjectId → ObjectId → ObjectId → FactStatus)
                (planEvidence : ObjectId → ObjectId → ObjectId → OrgId → FactStatus) =>
              let planned := match old, guidance, plan, issuer with
                | some this, some target, some exactPlan, some source => planEvidence this target exactPlan source
                | _, _, _, _ => .established
              effective.activeStatus (scope, identity group, lawEvidence obey requiredLaw lawfulScope, planned))⟩)
    -- AI 层级原文：名词短语｜集体经济组织
    | NOUN export_term collectiveOrganizationTerm
      | ADJ "集体" =>
          model_word collectiveCharacter : ObjectId := ⟨"cn.constitution.art17.collectiveCharacter"⟩ at_slot ⟨`collectiveCharacter, .nominal⟩ =>
            { explanation := "限定组织的集体性质，不要求是第八条的农村组织。", value := .term collectiveCharacter }
      | NOUN "经济" =>
          model_word domain : ObjectId := publicOwnershipFoundation.economicDomain at_slot ⟨`domain, .nominal⟩ =>
            { explanation := "限定组织所在的经济领域。", value := .term domain }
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
                    | NOUN "国家" =>
                        model_word guidanceIssuer : OrgId := stateNature.subject.id at_slot ⟨`guidanceIssuer, .nominal⟩ =>
                          { explanation := "国家为旧版计划指导所属主体。", value := .term guidanceIssuer }
                    | NOUN "计划" =>
                        model_word guidancePlan : ObjectId := ⟨"cn.constitution.art17.guidancePlan"⟩ at_slot ⟨`guidancePlan, .nominal⟩ =>
                          { explanation := "旧版的计划对象，不延续到 1993 年后的本款条件。", value := .term guidancePlan }
                    | NOUN "指导" =>
                        model_word guidance : ObjectId := ⟨"cn.constitution.art17.nationalPlanGuidance"⟩ at_slot ⟨`guidance, .nominal⟩ =>
                          { explanation := "接受的客体是计划指导，不是全面完成计划。", value := .term guidance }),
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
              | ADJ "有关" =>
                  model_word relevance : ObjectId := ⟨"cn.constitution.art17.legalRelevance"⟩ at_slot ⟨`relevance, .nominal⟩ =>
                    { explanation := "只要求遵守有关法律，不把不相干的法律当证据。", value := .term relevance }
              | NOUN "法律" =>
                  model_word law : ObjectId := ⟨"cn.constitution.art17.relevantStatute"⟩ at_slot ⟨`law, .nominal⟩ =>
                    { explanation := "与该经济活动有关的法律。", value := .term law }
          | PART "的"
        | NOUN "前提" =>
            model_word precondition : ObjectId := ⟨"cn.constitution.art17.autonomyPrecondition"⟩ at_slot ⟨`precondition, .nominal⟩ =>
              { explanation := "新旧版列明的前提不同，不能自动沿用已删条件。", value := .term precondition }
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
          | VERB "进行" =>
              model_word conduct : ObjectId := ⟨"cn.constitution.art17.conductActivity"⟩ at_slot ⟨`conduct, .modifier⟩ =>
                { explanation := "自主权指行为的独立进行，不另设给付。", value := .term conduct }
          -- AI 层级原文：名词短语｜经济活动
          | NOUN
            | NOUN "经济" =>
                model_word activityDomain : ObjectId := publicOwnershipFoundation.economicDomain at_slot ⟨`activityDomain, .nominal⟩ =>
                  { explanation := "所进行的是经济活动。", value := .term activityDomain }
            | NOUN "活动" =>
                model_word activity : ObjectId := ⟨"cn.constitution.art17.economicActivity"⟩ at_slot ⟨`activity, .nominal⟩ =>
                  { explanation := "是权利指向的活动，不等同于企业身份。", value := .term activity }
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
            let oldStatute ← oldStatuteAtNode tree
            let newStatute ← newStatuteAtNode tree
            let personnel ← (personnelAtNode tree).join
            let role ← (personnelRoleAtNode tree).join
            let major ← (majorAtNode tree).join
            let election ← (tree.boundWordValueAt ⟨`elect, .coordination⟩ "选举" elect).join
            let removal ← (tree.boundWordValueAt ⟨`remove, .coordination⟩ "罢免" remove).join
            let selection ← (tree.boundWordValueAt ⟨`majorQuestion, .nominal⟩ "问题" majorQuestion).join
            let modern := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1993).contains edition
            guard (after.isSome == modern && before.isSome != modern && actor.isSome != modern &&
              oldStatute.isSome != modern && newStatute.isSome == modern)
            return (group, duty before.isSome, operation actor.isSome after.isSome,
              fun (majorRequiresBasis : Bool) (scope : FactStatus)
                  (identity : ObjectId → FactStatus) (legal : ObjectId → ObjectId → FactStatus)
                  (conduct : ObjectId → ObjectId → ObjectId → FactStatus) =>
                let typedDuty := duty before.isSome
                let category := identity group
                let legalFor := fun written statute =>
                  match written, statute with
                  | some cited, some source => legal source cited
                  | _, _ => .established
                let facts := (scope, category, actor.elim .established identity, legalFor after newStatute,
                    conduct election personnel role, conduct removal personnel role, conduct selection selection major)
                let defaultResult := operation actor.isSome after.isSome facts
                let major := if majorRequiresBasis then defaultResult.2.2
                  else (operation actor.isSome false facts).2.2
                (typedDuty.activeStatus (scope, category, legalFor before oldStatute),
                  (defaultResult.1, defaultResult.2.1, major)))⟩)
    -- AI 层级原文：名词短语｜集体经济组织
    | NOUN
      | ADJ "集体" =>
          model_word collectiveCharacter : ObjectId := economicAutonomy.collectiveCharacter at_slot ⟨`collectiveCharacter, .nominal⟩ =>
            { explanation := "复用首款的集体性质。", value := .term collectiveCharacter }
      | NOUN "经济" =>
          model_word domain : ObjectId := publicOwnershipFoundation.economicDomain at_slot ⟨`domain, .nominal⟩ =>
            { explanation := "与首款是同一组织所属领域。", value := .term domain }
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
                | NOUN "法律" =>
                    model_word oldStatute : ObjectId := ⟨"cn.constitution.art17.managementStatute"⟩ at_slot ⟨`oldStatute, .nominal⟩ =>
                      { explanation := "旧版法律限定实行民主管理这一支。", value := .term oldStatute }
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
        | ADJ "民主" =>
            model_word democraticCharacter : ObjectId := ⟨"cn.constitution.art17.democraticCharacter"⟩ at_slot ⟨`democraticCharacter, .nominal⟩ =>
              { explanation := "限定实行的是民主管理。", value := .term democraticCharacter }
        | NOUN "管理" =>
            model_word management : ObjectId := ⟨"cn.constitution.art17.democraticManagement"⟩ at_slot ⟨`management, .nominal⟩ =>
              { explanation := "制度性管理不代替具体人事和经营管理决定。", value := .term management }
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
                | NOUN "法律" =>
                    model_word newStatute : ObjectId := ⟨"cn.constitution.art17.decisionStatute"⟩ at_slot ⟨`newStatute, .nominal⟩ =>
                      { explanation := "新版法律依据关联后续人事与决定。", value := .term newStatute }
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
            | NOUN "管理" =>
                model_word personnelRole : ObjectId := ⟨"cn.constitution.art17.managingPersonnelRole"⟩ at_slot ⟨`personnelRole, .nominal⟩ =>
                  { explanation := "选任和罢免限于具有管理角色的人员。", value := .term personnelRole }
            | NOUN "人员" =>
                model_word personnel : ObjectId := ⟨"cn.constitution.art17.managingPersonnel"⟩ at_slot ⟨`personnel, .nominal⟩ =>
                  { explanation := "两项人事行为共享这个客体。", value := .term personnel }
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
                | NOUN "经营" =>
                    model_word operations : ObjectId := ⟨"cn.constitution.art17.businessOperations"⟩ at_slot ⟨`operations, .nominal⟩ =>
                      { explanation := "限定重大问题涉及经营管理。", value := .term operations }
                | NOUN "管理" =>
                    model_word administration : ObjectId := ⟨"cn.constitution.art17.businessAdministration"⟩ at_slot ⟨`administration, .nominal⟩ =>
                      { explanation := "与经营共同限定重大问题。", value := .term administration }
              | PART "的"
            | ADJ "重大" =>
                model_word major : ObjectId := ⟨"cn.constitution.art17.majorCharacter"⟩ at_slot ⟨`major, .nominal⟩ =>
                  { explanation := "不是任意日常经营管理问题。", value := .term major }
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
      (FactStatus → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
        (ObjectId → ObjectId → ObjectId → FactStatus) →
        FactStatus × FactStatus × FactStatus × FactStatus) := do
  let some tree := (democraticGovernance.retainedSyntax edition).join | throw .invalidCandidateTree
  let some model := democraticGovernance.modelAt edition | throw .invalidCandidateTree
  let majorBasis ← governanceForSyntaxTree tree choice
  return model.expected.2.2.2 majorBasis

end CnLaw.Semantics.Constitution.CollectiveEnterprise

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.CollectiveEnterprise

private def sentences := article17.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

#guard (economicAutonomy.modelAt .enacted1982).any (fun m =>
  m.expected.2.1.effect == .right &&
  m.expected.2.1.activeStatus (.established, .established, .established, .negated) == .negated)
#guard (economicAutonomy.modelAt .amended1993).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .established, .negated) == .established)
#guard (economicAutonomy.modelAt .amended2018).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .undetermined, .established) == .undetermined)

#guard (democraticGovernance.modelAt .amended1988).any (fun m =>
  m.expected.2.2.1 (.established, .established, .undetermined, .established, .established, .negated, .negated)
    == (.undetermined, .negated, .negated))
#guard (democraticGovernance.modelAt .amended1993).any (fun m =>
  m.expected.2.2.1 (.established, .established, .undetermined, .established, .negated, .established, .established)
    == (.negated, .established, .established))
#guard (democraticGovernance.modelAt .amended2018).any (fun m =>
  m.expected.2.1.effect == .duty &&
  m.expected.2.1.activeStatus (.established, .established, .undetermined) == .established &&
  m.expected.2.2.1 (.established, .established, .established, .undetermined, .established, .negated, .established)
    == (.undetermined, .negated, .undetermined))

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2].all fun p =>
      let rs := sentences.filter (fun r =>
        r.source.provision.edition == ref.key && r.source.provision.paragraph == toString p)
      (sourceAt? ref 17 p).any fun original =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == original.quotation)

private def economicActivity (e : Edition) (law plan : FactStatus) :=
  (economicAutonomy.modelAt e).map fun m =>
    m.expected.2.2 .established (fun id => if id == economicAutonomy.organization then .established else .negated)
      (fun condition statute scope =>
        if condition == economicAutonomy.compatibleLaw && statute == economicAutonomy.law &&
          scope == economicAutonomy.relevance then law else .negated)
      (fun condition guidance planId issuer =>
        if condition == economicAutonomy.planDirection && guidance == economicAutonomy.guidance &&
          planId == economicAutonomy.guidancePlan && issuer == economicAutonomy.guidanceIssuer then plan else .negated)

#guard economicActivity .enacted1982 .established .undetermined == some .undetermined
#guard economicActivity .amended1993 .established .undetermined == some .established
#guard economicActivity .amended2018 .undetermined .established == some .undetermined
#guard (economicAutonomy.termOccurrencesAt .enacted1982).any
  (fun e => e.declaresTerm && e.spelling == "集体经济组织")
#guard (democraticGovernance.termOccurrencesAt .amended2018).any
  (fun e => !e.declaresTerm && e.spelling == "民主管理")

private def governance (edition : Edition) (which : Option Lean.Name) (basis workers : FactStatus) :=
  (governanceForSyntax edition which).toOption.map fun run =>
    run .established (fun id => if id == economicAutonomy.organization then .established
      else if id == democraticGovernance.workers then workers else .negated)
      (fun statute law => if (law == democraticGovernance.oldLaw && statute == democraticGovernance.oldStatute) ||
          (law == democraticGovernance.newLaw && statute == democraticGovernance.newStatute)
        then basis else .negated)
      (fun act obj role => if obj == democraticGovernance.personnel && role == democraticGovernance.personnelRole &&
          [democraticGovernance.elect, democraticGovernance.remove].contains act then .established
        else if act == democraticGovernance.majorQuestion && obj == democraticGovernance.majorQuestion &&
          role == democraticGovernance.major then .established else .negated)

#guard governance .enacted1982 none .negated .established ==
  some (.negated, .established, .established, .established)
#guard governance .amended1993 none .undetermined .negated ==
  some (.established, .undetermined, .undetermined, .undetermined)
#guard governance .amended1993 (some `personnelOnly) .undetermined .negated ==
  some (.established, .undetermined, .undetermined, .established)
#guard governance .enacted1982 (some `personnelOnly) .established .established == none
#guard governance .amended2018 (some `unknown) .established .established == none

private def removeSlot (slot : Lean.Name) (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let newLabel := match label with
      | .terminal cat token =>
        if cat.anchor.any (·.slot == slot) then
          .terminal { cat with tokenLayout := .token, anchor := none } token else label
      | _ => label
    RoseTree.node newLabel children

#guard ((democraticGovernance.retainedSyntax .amended2018).join).any fun original =>
  let bad := removeSlot `newLaw original
  (original.components.map (·.text)) == (bad.components.map (·.text)) &&
  (democraticGovernance.retainedSource.evaluate .amended2018 bad).isNone

private def redirectPersonnelTarget (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let text := String.join (children.flatMap fun (part : ClauseTree ReviewTypeBinding) =>
      part.components.map (·.text))
    let note := label.cat.note.getD { description := "" }
    let updated := if note.syntaxRef == some `personnelOperations then
      some { note with syntaxRef := none }
      else if text == "决定经营管理的重大问题" then some { note with syntaxRef := some `personnelOperations }
      else label.cat.note
    let result := match label with
      | .phrase category kind => .phrase { category with note := updated } kind
      | _ => label
    RoseTree.node result children

#guard ((democraticGovernance.retainedSyntax .amended2018).join).any fun original =>
  let redirected := redirectPersonnelTarget original
  (original.components.map (·.text)) == (redirected.components.map (·.text)) &&
  redirected.syntaxReferenceProblems.isEmpty &&
  match governanceForSyntaxTree redirected (some `personnelOnly) with
  | .error .invalidCandidateTree => true
  | _ => false

#guard (governanceForSyntax .amended2018 none).toOption.any (fun query =>
  query .established
    (fun id => if id == economicAutonomy.organization then .established else .negated)
    (fun _ _ => .established)
    (fun act target kind =>
      if act == democraticGovernance.elect && target == democraticGovernance.majorQuestion then .established
      else if act == democraticGovernance.remove && target == democraticGovernance.personnel &&
          kind == democraticGovernance.personnelRole then .undetermined else .negated)
    == (.established, .negated, .undetermined, .negated))
#guard ((economicAutonomy.retainedSyntax .enacted1982).join).any fun original =>
  let damaged := removeSlot `guidance original
  (original.components.map (·.text)) == (damaged.components.map (·.text)) &&
  (economicAutonomy.retainedSource.evaluate .enacted1982 damaged).isNone
CNLAW-END-TESTS -/
