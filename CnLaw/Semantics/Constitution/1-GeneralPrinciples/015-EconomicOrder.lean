import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»

/-!
# 宪法总纲：经济体制、宏观调控与经济秩序

1993 年由计划经济改为社会主义市场经济，重写调控方式，并将禁令改写为国家依法禁止扰乱经济秩序。
保留禁令共用的行为与主体结构；旧版单列破坏国家经济计划，新版不再单列。
-/
namespace CnLaw.Semantics.Constitution.EconomicOrder

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature prohibitUndermine)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.StateOwnershipEconomy

formalized_article article15
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家在社会主义公有制基础上实行计划经济。
  | S establishSystem source
      (open establishSystem in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 15 1 0
            return {
              source := source
              methods := [.literal]
              conclusion := "国家实行当版规定的经济体制。"
              scopeNote := "旧版计划经济的制度基础不能自动套用于 1993 年的新句。"
            },
         fun edition tree => do
            let state ← (tree.boundWordValueAt ⟨`state, .sentence⟩ "国家" state).join
            let basis ← tree.boundWordValueAt ⟨`basis, .modifier⟩ "公有制" basis
            let planned ← tree.boundWordValueAt ⟨`planned, .nominal⟩ "计划" planned
            let market ← tree.boundWordValueAt ⟨`market, .nominal⟩ "市场" market
            let action ← (implementAtNode tree).join
            let oldIdeology ← oldIdeologyAtNode tree
            let marketIdeology ← marketIdeologyAtNode tree
            let foundation ← institutionalBasisAtNode tree
            let originalDomain ← plannedDomainAtNode tree
            let recentDomain ← marketDomainAtNode tree
            let modern := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1993).contains edition
            guard (market.isSome == modern && planned.isSome != modern && basis.isSome != modern)
            guard (oldIdeology.isSome != modern && marketIdeology.isSome == modern &&
              foundation.isSome != modern && originalDomain.isSome != modern && recentDomain.isSome == modern)
            let [system] := [planned, market].filterMap id | none
            guard (action == implement)
            return (state, system, basis)⟩)
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "历版共用的规范主体。", value := .term state }
    | ([node_version retained_from .enacted1982 through .amended1988 =>
          -- AI 层级原文：介词短语·修饰｜在社会主义公有制基础上
          (| ADP .adjunction
            | ADP "在"
            -- AI 层级原文：名词短语｜社会主义公有制基础
            | NOUN
              -- AI 层级原文：名词短语·修饰｜社会主义公有制
              | NOUN .adjunction
                | NOUN "社会主义" =>
                    model_word oldIdeology : ObjectId := stateNature.ideology at_slot ⟨`oldIdeology, .modifier⟩ =>
                      { explanation := "修饰旧句的公有制基础。", value := .term oldIdeology }
                | NOUN "公有制" =>
                    model_word basis : ObjectId := publicOwnershipFoundation.publicOwnership
                      at_slot ⟨`basis, .modifier⟩ =>
                        { explanation := "旧版明确的制度基础，复用第六条所指的社会主义公有制。",
                          value := .term basis }
              | NOUN "基础" =>
                  model_word institutionalBasis : ObjectId := ⟨"cn.constitution.art15.institutionalBasis"⟩ at_slot ⟨`institutionalBasis, .nominal⟩ =>
                    { explanation := "旧句说明实行体制的制度基础。", value := .term institutionalBasis }
            | ADP "上"),
        node_version retained_from .amended1993 absent])
    -- AI 层级原文：动词短语｜实行计划经济
    | VERB
      | VERB "实行" =>
          model_word implement : ObjectId := ⟨"cn.constitution.art15.implementEconomicSystem"⟩ at_slot ⟨`implement, .predicate⟩ =>
            { explanation := "是国家实行制度，而非允许某一主体自行选择制度。", value := .term implement }
      | ([node_version retained_from .enacted1982 through .amended1988 =>
              -- AI 层级原文：名词短语｜计划经济
              (| NOUN
                | NOUN "计划" =>
                    model_word planned : ObjectId := ⟨"cn.constitution.art15.plannedEconomy"⟩
                      at_slot ⟨`planned, .nominal⟩ =>
                        { explanation := "整个计划经济是旧版实行的体制。", value := .term planned }
                | NOUN "经济" =>
                    model_word plannedDomain : ObjectId := publicOwnershipFoundation.economicDomain at_slot ⟨`plannedDomain, .nominal⟩ =>
                      { explanation := "计划经济属于经济体制。", value := .term plannedDomain }
                , { formalization := fun node => export_term plannedEconomyTerm => node }),
            node_version retained_from .amended1993 =>
              -- AI 层级原文：名词短语｜社会主义市场经济
              (| NOUN
                | NOUN "社会主义" =>
                    model_word marketIdeology : ObjectId := stateNature.ideology at_slot ⟨`marketIdeology, .nominal⟩ =>
                      { explanation := "只修饰本分支所实行的市场经济，不恢复旧版公有制基础状语。", value := .term marketIdeology }
                | NOUN "市场" =>
                    model_word market : ObjectId := ⟨"cn.constitution.art11.socialistMarketEconomy"⟩
                      at_slot ⟨`market, .nominal⟩ =>
                        { explanation := "1993 年首次在宪法正文使用这一术语；保留已有术语标识，使用处各取本条法源。"
                          value := .term market }
                | NOUN "经济" =>
                    model_word marketDomain : ObjectId := publicOwnershipFoundation.economicDomain at_slot ⟨`marketDomain, .nominal⟩ =>
                      { explanation := "是实行的经济体制。", value := .term marketDomain }
                , { formalization := fun node => export_term _root_.CnLaw.Semantics.Constitution.NonPublicEconomy.marketComponent.marketEconomyTerm => node })])
    | PUNCT "。"

  -- AI 层级原文：句子｜国家通过经济计划的综合平衡和市场调节的辅助作用，保证国民经济按比例地协调发展。
  | S coordinateWithPlanning source 15 "1" retained_from .enacted1982 through .amended1988
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "国家为两项途径与保证目的的共同主体。", value := .term state }
    -- AI 层级原文：介词短语·修饰｜通过经济计划的综合平衡和市场调节的辅助作用
    | ADP .adjunction
      | ADP "通过" =>
          model_word through : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
            { explanation := "相关途径须有各自的事实依据，不以目标已经达到作为途径成立的证据。",
              value := .term through }
      -- AI 层级原文：名词短语｜经济计划的综合平衡和市场调节的辅助作用
      | NOUN
        -- AI 层级原文：名词短语｜经济计划的综合平衡
        | NOUN
          -- AI 层级原文：名词短语·修饰｜经济计划的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜经济计划
            | NOUN
              | NOUN "经济" =>
                  model_word planningDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                    { explanation := "说明计划为经济领域的计划。", value := .term planningDomain }
              | NOUN "计划" =>
                  model_word planning : ObjectId := ⟨"cn.constitution.art15.planningAsMeans"⟩ =>
                    { explanation := "计划提供综合平衡的依据，不等于实行一种体制的同一行为。", value := .term planning }
            | PART "的"
          -- AI 层级原文：名词短语｜综合平衡
          | NOUN
            | ADJ "综合" =>
                model_word integrated : ObjectId := ⟨"cn.constitution.art15.integratedBalance"⟩ =>
                  { explanation := "衡量平衡是否综合，不预设数值标准。", value := .term integrated }
            | NOUN "平衡" =>
                model_word root_field planningBalance : ObjectId := ⟨"cn.constitution.art15.planningBalance"⟩ =>
                  { explanation := "经济计划的综合平衡是旧版所列的调控途径。", value := .term planningBalance }
        | CCONJ "和" =>
            model_word keepBoth :
              ((ObjectId × FactStatus) → (ObjectId × FactStatus) → List (ObjectId × FactStatus)) :=
              (fun planning market => [planning, market]) =>
              { explanation := "计划平衡和市场辅助并列，各自保留证据状态，不以一方替代另一方。",
                value := .term keepBoth }
        -- AI 层级原文：名词短语｜市场调节的辅助作用
        | NOUN .conj
          -- AI 层级原文：名词短语·修饰｜市场调节的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜市场调节
            | NOUN
              | NOUN "市场" =>
                  model_word market : ObjectId := ⟨"cn.constitution.art15.marketAsMeans"⟩ =>
                    { explanation := "在旧版的辅助途径中，不是实行的市场经济制度。", value := .term market }
              | VERB "调节" =>
                  model_word adjust : ObjectId := ⟨"cn.constitution.art15.marketAdjust"⟩ =>
                    { explanation := "旧版市场机制做调节，和计划综合平衡各自发挥作用。", value := .term adjust }
            | PART "的"
          -- AI 层级原文：名词短语｜辅助作用
          | NOUN
            | ADJ "辅助" =>
                model_word assistance : ObjectId := ⟨"cn.constitution.art15.auxiliaryRole"⟩ =>
                  { explanation := "规定此处市场调节为辅助，不替代另一途径。", value := .term assistance }
            | NOUN "作用" =>
                model_word root_field marketAid : ObjectId := ⟨"cn.constitution.art15.marketAdjustmentAid"⟩ =>
                  { explanation := "市场调节在旧版表述中有辅助作用，不能等同为新款的市场经济体制。",
                    value := .term marketAid }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜保证国民经济按比例地协调发展
    | VERB
      | VERB "保证" =>
          model_word ensure : ObjectId := ⟨"cn.constitution.art15.ensureEconomicGrowth"⟩ =>
            { explanation := "目的限定国民经济的协调发展，不能从保证推出目标已经达到。", value := .term ensure }
      -- AI 层级原文：从句｜国民经济按比例地协调发展
      | S
        -- AI 层级原文：名词短语｜国民经济
        | NOUN
          | NOUN "国民" =>
              model_word nationalScope : ObjectId := ⟨"cn.constitution.art15.nationalEconomyScope"⟩ =>
                { explanation := "修饰整个经济，不是公民资格判定。", value := .term nationalScope }
          | NOUN "经济" =>
              model_word economy : ObjectId := economicRole.context =>
                { explanation := "沿用第七条国民经济概念。", value := .term economy }
          , { formalization := fun node => use_term economicRole.nationalEconomyTerm => node }
        -- AI 层级原文：动词短语｜按比例地协调发展
        | VERB
          -- AI 层级原文：介词短语·修饰｜按比例地
          | ADP .adjunction
            | ADP "按" =>
                model_word inProportion :
                  ((ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                    ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :=
                  (fun evidence guarantee economy development ratio =>
                    evidence guarantee economy development ratio) =>
                  { explanation := "比例只限定国民经济协调发展的方式，不限定前述两种调控途径。",
                    value := .term inProportion }
            | NOUN "比例" =>
                model_word proportion : ObjectId := ⟨"cn.constitution.art15.proportionality"⟩ =>
                  { explanation := "比例限定协调发展的方式，未制定比例数值。", value := .term proportion }
            | PART "地"
          | ADV "协调"
          | VERB "发展" =>
              model_word development : ObjectId := ⟨"cn.constitution.art15.coordinatedDevelopment"⟩ =>
                { explanation := "目的从句指国民经济的发展。", value := .term development }
      , { description := "「按比例」限定协调发展，不从本句推出具体比例或各行业配额。",
          formalization := fun node =>
            model_phrase root_field modality : NKind := .purpose =>
            model_phrase planningMeasures :
              (FactStatus → OrgId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                List (ObjectId × FactStatus) × FactStatus) :=
              (fun inScope who measures purpose =>
                let status := if who == coordinateWithPlanning.state then inScope else .negated
                (coordinateWithPlanning.keepBoth
                  (coordinateWithPlanning.planningBalance, coordinateWithPlanning.through status
                    (measures coordinateWithPlanning.planningBalance coordinateWithPlanning.planning
                      coordinateWithPlanning.integrated))
                  (coordinateWithPlanning.marketAid, coordinateWithPlanning.through status
                    (measures coordinateWithPlanning.marketAid coordinateWithPlanning.adjust
                      coordinateWithPlanning.assistance)),
                status.and (coordinateWithPlanning.inProportion purpose coordinateWithPlanning.ensure
                  coordinateWithPlanning.economy coordinateWithPlanning.development
                  coordinateWithPlanning.proportion))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家加强经济立法，完善宏观调控。
  | S regulateEconomy source 15 "2" retained_from .amended1993
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "两项职责的国家主体，不是个案授权机关。", value := .term state }
    -- AI 层级原文：动词短语｜加强经济立法，完善宏观调控
    | VERB
      -- AI 层级原文：动词短语｜加强经济立法
      | VERB
        | VERB "加强" =>
            model_word strengthen : ObjectId := ⟨"cn.constitution.art15.strengthenLegislation"⟩ =>
              { explanation := "支配经济立法这一项，不支配下一并列项。", value := .term strengthen }
        -- AI 层级原文：名词短语｜经济立法
        | NOUN
          | NOUN "经济" =>
              model_word legislationDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                { explanation := "限定立法的领域。", value := .term legislationDomain }
          | NOUN "立法" =>
              model_word legislation : ObjectId := ⟨"cn.constitution.art15.economicLegislation"⟩ =>
                { explanation := "加强经济立法是国家职责，未授权某一主体采取具体措施。",
                  value := .term legislation }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜完善宏观调控
      | VERB .conj
        | VERB "完善" =>
            model_word improve : ObjectId := ⟨"cn.constitution.art15.improveMacroRegulation"⟩ =>
              { explanation := "支配宏观调控，是与前项不同的动作。", value := .term improve }
        -- AI 层级原文：名词短语｜宏观调控
        | NOUN
          | ADJ "宏观" =>
              model_word macroScope : ObjectId := ⟨"cn.constitution.art15.macroScope"⟩ =>
                { explanation := "限定调控的层级，不把微观经营活动当本条的整体调控。", value := .term macroScope }
          | NOUN "调控" =>
              model_word coordination : ObjectId := ⟨"cn.constitution.art15.macroRegulation"⟩ =>
                { explanation := "完善宏观调控与加强经济立法并列，不替代后者的法源依据。",
                  value := .term coordination }
      , { formalization := fun node =>
            model_phrase root_field duty :
              (CnLaw.RulePair.Rule FactStatus NKind FactStatus) :=
              { applies := id, blocked := fun _ => .negated, effect := .duty } =>
            model_phrase root_field duties :
              (FactStatus → OrgId → List (NKind × ObjectId × FactStatus)) :=
              (fun inScope who =>
                let rule := regulateEconomy.duty
                let applies := if who == regulateEconomy.state then rule.activeStatus inScope else .negated
                [(rule.effect, regulateEconomy.legislation, applies),
                 (rule.effect, regulateEconomy.coordination, applies)]) =>
            model_phrase assessDuties :
              (FactStatus → OrgId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                List (NKind × ObjectId × FactStatus)) :=
              (fun applies who evidence =>
                let rule := regulateEconomy.duty
                let scope := if who == regulateEconomy.state then rule.activeStatus applies else .negated
                [(rule.effect, regulateEconomy.legislation, scope.and (evidence regulateEconomy.strengthen
                   regulateEconomy.legislation regulateEconomy.legislationDomain)),
                 (rule.effect, regulateEconomy.coordination, scope.and (evidence regulateEconomy.improve
                   regulateEconomy.coordination regulateEconomy.macroScope))]) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜禁止任何组织或者个人扰乱社会经济秩序，破坏国家经济计划。
  | S prohibitDisorder source
      (open prohibitDisorder in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let newer := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1993).contains edition
            let source ← fullStopSentenceAt? ref 15 (if newer then 3 else 2) 0
            return {
              source := source
              methods := [.literal]
              conclusion := "禁止任一类主体扰乱社会经济秩序，旧版另列破坏国家经济计划。"
              scopeNote := "新版「依法」约束国家的禁止，不把法条写成针对行为人另加的动作条件。"
            },
         fun edition tree => do
            let rule ← (tree.boundWordValueAt ⟨`rule, .predicate⟩ "禁止" rule).join
            let legal ← tree.boundWordValueAt ⟨`legalBasis, .modifier⟩ "法" legalBasis
            let state ← tree.boundWordValueAt ⟨`prohibitingState, .sentence⟩ "国家" prohibitingState
            let plan ← tree.boundWordValueAt ⟨`planHarm, .predicate⟩ "破坏" planHarm
            let disruption ← (tree.boundWordValueAt ⟨`disruption, .predicate⟩ "扰乱" disruption).join
            let economyOrder ← (socialOrderAtNode tree).join
            let sourcePlan ← nationalPlanAtNode tree
            let orderScope ← (orderSocialScopeAtNode tree).join
            let orderField ← (orderEconomicDomainAtNode tree).join
            let plansOf ← planningStateAtNode tree
            let planField ← planEconomicDomainAtNode tree
            let organization ← (tree.boundWordValueAt ⟨`organization, .coordination⟩ "组织" organization).join
            let person ← (tree.boundWordValueAt ⟨`person, .coordination⟩ "个人" person).join
            let modern := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1993).contains edition
            guard (legal.isSome == modern && state.isSome == modern && plan.isSome != modern &&
              sourcePlan.isSome == plan.isSome && plansOf.isSome == plan.isSome &&
              planField.isSome == plan.isSome && orderScope == orderSocialScope && orderField == orderEconomicDomain)
            let effective := rule modern plan.isSome
            return (effective, fun (inScope : FactStatus) (authority : OrgId → ObjectId → FactStatus)
                (actor : ObjectId → FactStatus) (actions : ObjectId → ObjectId → FactStatus) =>
              let legalStatus := match state, legal with
                | some issuer, some basis => authority issuer basis
                | _, _ => .established
              effective.activeStatus
                (inScope, legalStatus, actor organization, actor person, actions disruption economyOrder,
                  match plan, sourcePlan with | some verb, some target => actions verb target | _, _ => .negated))⟩)
    | ([node_version retained_from .enacted1982 through .amended1988 absent,
        node_version retained_from .amended1993 =>
          (ClauseTree.writtenTokenUsing .NOUN "国家" fun spelling =>
            model_word prohibitingState : OrgId := stateNature.subject.id
              at_slot ⟨`prohibitingState, .sentence⟩ =>
                (let text := spelling
                 { text := text, category := ""
                   explanation := "新版「国家依法禁止」的主体；不是下层的行为人。"
                   value := .term prohibitingState }))])
    -- AI 层级原文：动词短语｜禁止任何组织或者个人扰乱社会经济秩序，破坏国家经济计划
    | VERB
      | ([node_version retained_from .enacted1982 through .amended1988 absent,
          node_version retained_from .amended1993 =>
            -- AI 层级原文：介词短语·修饰｜依法
            (| ADP .adjunction
              | ADP "依"
              | NOUN "法" =>
                  model_word legalBasis : ObjectId := ⟨"cn.constitution.art15.prohibitionLegalBasis"⟩
                    at_slot ⟨`legalBasis, .modifier⟩ =>
                    { explanation := "「依法」修饰国家禁止这一规范层的行为。",
                      value := .term legalBasis })])
      | VERB "禁止" =>
          model_word rule :
            (Bool → Bool → CnLaw.RulePair.Rule
              (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
            (fun requiresBasis listsPlan =>
              { applies := fun (inScope, hasBasis, organization, person, disrupts, harmsPlan) =>
                  let acts := disrupts.or (if listsPlan then harmsPlan else .negated)
                  let basis := if requiresBasis then hasBasis else .established
                  inScope.and (basis.and ((organization.or person).and acts))
                blocked := fun _ => .negated
                effect := .prohibition })
            at_slot ⟨`rule, .predicate⟩ =>
              { explanation := "一项经证成的列明行为足以进入本款禁止判断；不据此认定刑罚或执法机关。",
                value := .term rule }
      -- AI 层级原文：从句｜任何组织或者个人扰乱社会经济秩序，破坏国家经济计划
      | S
        -- AI 层级原文：名词短语｜任何组织或者个人
        | NOUN
          | DET "任何" .det
          -- AI 层级原文：名词短语｜组织或者个人
          | NOUN
            | NOUN "组织" =>
                use_term prohibitUndermine.organizationTerm =>
                  model_word organization : ObjectId := ⟨"cn.constitution.art15.organization"⟩
                    at_slot ⟨`organization, .coordination⟩ =>
                      { explanation := "与个人择一的行为主体。", value := .term organization }
            | CCONJ "或者"
            | NOUN "个人" .conj =>
                use_term prohibitUndermine.personTerm =>
                  model_word person : ObjectId := ⟨"cn.constitution.art15.person"⟩
                    at_slot ⟨`person, .coordination⟩ =>
                      { explanation := "与组织并列；不从此处判断国家机关身份。", value := .term person }
        -- AI 层级原文：动词短语｜扰乱社会经济秩序
        | VERB
          | VERB "扰乱" =>
              model_word disruption : ObjectId := ⟨"cn.constitution.art15.economicDisruption"⟩
                at_slot ⟨`disruption, .predicate⟩ =>
                  { explanation := "各版保留的扰乱社会经济秩序行为。", value := .term disruption }
          -- AI 层级原文：名词短语｜社会经济秩序
          | NOUN
            | NOUN "社会" =>
                model_word orderSocialScope : ObjectId := ⟨"cn.constitution.art15.orderSocialScope"⟩
                  at_slot ⟨`orderSocialScope, .nominal⟩ =>
                  { explanation := "对象为社会范围的经济秩序，非任意会场秩序。", value := .term orderSocialScope }
            | NOUN "经济" =>
                model_word orderEconomicDomain : ObjectId := publicOwnershipFoundation.economicDomain
                  at_slot ⟨`orderEconomicDomain, .nominal⟩ =>
                  { explanation := "限制秩序的具体领域。", value := .term orderEconomicDomain }
            | NOUN "秩序" =>
                model_word socialOrder : ObjectId := ⟨"cn.constitution.art15.socialEconomicOrder"⟩
                  at_slot ⟨`socialOrder, .nominal⟩ =>
                    { explanation := "扰乱的客体是该经济秩序，不用经济计划代替。", value := .term socialOrder }

        | ([node_version retained_from .enacted1982 through .amended1988 =>
              -- AI 层级原文：动词短语｜，破坏国家经济计划
              (| VERB .conj
                | PUNCT "，"
                | VERB "破坏" =>
                    model_word planHarm : ObjectId := ⟨"cn.constitution.art15.planDisruption"⟩
                      at_slot ⟨`planHarm, .predicate⟩ =>
                      { explanation := "旧版另一项受禁止行为；逗号不把两项写成缺一不可。",
                        value := .term planHarm }
                -- AI 层级原文：名词短语｜国家经济计划
                | NOUN
                  | NOUN "国家" =>
                      model_word planningState : OrgId := stateNature.subject.id
                        at_slot ⟨`planningState, .nominal⟩ =>
                        { explanation := "此处修饰计划，是计划所属主体，不是破坏行为的行为人。",
                          value := .term planningState }
                  | NOUN "经济" =>
                      model_word planEconomicDomain : ObjectId := publicOwnershipFoundation.economicDomain
                        at_slot ⟨`planEconomicDomain, .nominal⟩ =>
                        { explanation := "旧版另列的对象是经济领域的计划。", value := .term planEconomicDomain }
                  | NOUN "计划" =>
                      model_word nationalPlan : ObjectId := ⟨"cn.constitution.art15.nationalEconomicPlan"⟩
                        at_slot ⟨`nationalPlan, .nominal⟩ =>
                          { explanation := "旧版的独立禁止对象；不把经济秩序和经济计划混同。",
                            value := .term nationalPlan }),
            node_version retained_from .amended1993 absent])
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EconomicOrder

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.EconomicOrder
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

private def sentences := article15.reviewProjection.sentences
#guard sentences.length == 18
private def prohibitions := sentences.filter (·.legacyDeclarationKey == `prohibitDisorder)
#guard prohibitions.length == 6
#guard prohibitions.map (·.source.provision.paragraph) == ["2", "2", "3", "3", "3", "3"]

#guard (establishSystem.modelAt .enacted1982).any (fun m =>
  m.expected.2.1 == establishSystem.planned && m.expected.2.2 == some publicOwnershipFoundation.publicOwnership)
#guard (establishSystem.modelAt .amended1993).any (fun m =>
  m.expected.2.1 == establishSystem.market && m.expected.2.2.isNone)
#guard establishSystem.planned != establishSystem.market
#guard coordinateWithPlanning.model.expected.planningBalance != coordinateWithPlanning.model.expected.marketAid
#guard regulateEconomy.model.expected.duty.effect == .duty

#guard (prohibitDisorder.modelAt .amended1988).any (fun m =>
  m.expected.1.activeStatus (.established, .undetermined, .established, .negated, .negated, .established)
    == .established)
#guard (prohibitDisorder.modelAt .amended1988).any (fun m =>
  m.expected.1.activeStatus (.established, .undetermined, .negated, .established, .established, .negated)
    == .established)
#guard (prohibitDisorder.modelAt .amended1993).any (fun m =>
  m.expected.1.activeStatus (.established, .established, .established, .negated, .negated, .established)
    == .negated)
#guard (prohibitDisorder.modelAt .amended2018).any (fun m =>
  m.expected.1.activeStatus (.established, .undetermined, .negated, .established, .established, .negated)
    == .undetermined)
#guard (prohibitDisorder.modelAt .amended2018).any (fun m =>
  m.expected.1.effect == .prohibition &&
  m.expected.1.activeStatus (.established, .established, .negated, .established, .established, .negated)
    == .established)

-- Retaining an alternative inside an embedded S must not flatten the clause
-- or leave a phantom plan-disruption node in the amended edition.
private def subordinateQuotes (edition : CnLaw.Semantics.Constitution.Edition) : List String :=
  ((prohibitDisorder.retainedSyntax edition).join.map fun tree =>
    tree.subtrees.filterMap fun part =>
      if part.value.cat.kind == some .sentence then
        some (String.join ((CnLaw.Syntax.ClauseTree.components part).map CnLaw.LegalModel.SourceComponent.text))
      else none).getD []

#guard (subordinateQuotes .enacted1982).contains "任何组织或者个人扰乱社会经济秩序，破坏国家经济计划"
#guard (subordinateQuotes .amended2018).contains "任何组织或者个人扰乱社会经济秩序"
#guard !(subordinateQuotes .amended2018).contains "任何组织或者个人扰乱社会经济秩序，破坏国家经济计划"

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2, 3].all fun p =>
      let rs := sentences.filter (fun r =>
        r.source.provision.edition == ref.key && r.source.provision.paragraph == toString p)
      match sourceAt? ref 15 p with
      | none => rs.isEmpty
      | some source => !rs.isEmpty && String.join (rs.map (·.source.quotation)) == source.quotation)

#guard establishSystem.market == (⟨"cn.constitution.art11.socialistMarketEconomy"⟩ : ObjectId)
#guard (establishSystem.termOccurrencesAt .enacted1982).any (fun e =>
  e.declaresTerm && e.spelling == "计划经济" && e.source.provision.edition == "1982-12-04")
#guard !(establishSystem.termOccurrencesAt .amended1993).any (fun e => e.spelling == "计划经济")
#guard (establishSystem.termOccurrencesAt .amended1993).any (fun e =>
  e.declaresTerm && e.spelling == "社会主义市场经济" && e.source.provision.edition == "1993-03-29")
#guard !(establishSystem.termOccurrencesAt .amended1988).any (fun e => e.spelling == "社会主义市场经济")
#guard CnLaw.Semantics.Constitution.NonPublicEconomy.marketComponent.marketEconomyTerm.declaration ==
  `CnLaw.Semantics.Constitution.NonPublicEconomy.marketComponent.marketEconomyTerm
#guard regulateEconomy.model.expected.duties .established regulateEconomy.state
  == [(.duty, regulateEconomy.legislation, .established), (.duty, regulateEconomy.coordination, .established)]

private def queriedDisorder (e : Edition) (s : FactStatus) (action : ObjectId)
    (target : ObjectId := if action == prohibitDisorder.planHarm then prohibitDisorder.nationalPlan
      else prohibitDisorder.socialOrder) :=
  (prohibitDisorder.modelAt e).map fun m =>
    m.expected.2 .established
      (fun who basis => if who == prohibitDisorder.prohibitingState && basis == prohibitDisorder.legalBasis
        then s else .negated)
      (fun who => if who == prohibitDisorder.person then .established else .negated)
      (fun fact object => if fact == action && object == target then .established else .negated)

#guard queriedDisorder .amended1988 .negated prohibitDisorder.planHarm == some .established
#guard queriedDisorder .amended1993 .established prohibitDisorder.planHarm == some .negated
#guard queriedDisorder .amended2018 .undetermined prohibitDisorder.disruption == some .undetermined
#guard queriedDisorder .amended2018 .established prohibitDisorder.disruption == some .established

private def deleteBinding (field : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let edited := match label with
      | .terminal category token =>
        if category.anchor.any (·.slot == field) then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else label
      | _ => label
    RoseTree.node edited children

private def rejectsMissingBinding (edition : Edition) (slot : Lean.Name) : Bool :=
  ((prohibitDisorder.retainedSyntax edition).join).any fun tree =>
    let damaged := deleteBinding slot tree
    (tree.components.map (·.text)) == (damaged.components.map (·.text)) &&
    (prohibitDisorder.retainedSource.evaluate edition damaged).isNone

#guard rejectsMissingBinding .amended1993 `prohibitingState
#guard rejectsMissingBinding .amended1993 `legalBasis
#guard rejectsMissingBinding .amended1988 `planHarm
#guard rejectsMissingBinding .amended1988 `nationalPlan
#guard rejectsMissingBinding .amended1993 `socialOrder

#guard ((establishSystem.retainedSyntax .enacted1982).join).any fun tree =>
  let damaged := deleteBinding `basis tree
  (damaged.components.map (·.text)) == (tree.components.map (·.text)) &&
  (establishSystem.retainedSource.evaluate .enacted1982 damaged).isNone

-- The published identifier survives relocation, while indexed auto-imports now
-- resolve to the module holding the 1993 definition, not the old 1999 use.
open Lean Elab Command in
run_cmd do
  let key := CnLaw.Semantics.Constitution.NonPublicEconomy.marketComponent.marketEconomyTerm.declaration
  -- findModuleOf? checks existence first. Only a declaration in this live
  -- document has no import index; the expected owner remains the same.
  let owner := (← findModuleOf? key).getD (← getEnv).mainModule
  unless owner == `CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder» do
    throwError "wrong module for the retained public term identifier"

#guard (sentences.filter (·.legacyDeclarationKey == `coordinateWithPlanning)).map
  (·.source.provision.edition) == ["1982-12-04", "1988-04-12"]
#guard coordinateWithPlanning.planningMeasures .established coordinateWithPlanning.state
  (fun means action aspect =>
    if means == coordinateWithPlanning.planningBalance && action == coordinateWithPlanning.planning &&
      aspect == coordinateWithPlanning.integrated then .established
    else if means == coordinateWithPlanning.marketAid && action == coordinateWithPlanning.adjust &&
      aspect == coordinateWithPlanning.assistance then .undetermined else .negated)
  (fun action economy development proportion =>
    if action == coordinateWithPlanning.ensure && economy == coordinateWithPlanning.economy &&
      development == coordinateWithPlanning.development && proportion == coordinateWithPlanning.proportion
      then .established else .negated)
  == ([(coordinateWithPlanning.planningBalance, .established), (coordinateWithPlanning.marketAid, .undetermined)],
    .established)
#guard coordinateWithPlanning.planningMeasures .established coordinateWithPlanning.state
  (fun means _ _ => if means == coordinateWithPlanning.marketAid then .established else .negated)
  (fun _ _ _ _ => .undetermined)
  == ([(coordinateWithPlanning.planningBalance, .negated), (coordinateWithPlanning.marketAid, .established)],
    .undetermined)
#guard regulateEconomy.assessDuties .established regulateEconomy.state
  (fun action object aspect =>
    if action == regulateEconomy.strengthen && object == regulateEconomy.legislation &&
      aspect == regulateEconomy.legislationDomain then .established
    else if action == regulateEconomy.improve && object == regulateEconomy.coordination &&
      aspect == regulateEconomy.macroScope then .undetermined else .negated)
  == [(.duty, regulateEconomy.legislation, .established), (.duty, regulateEconomy.coordination, .undetermined)]

#guard queriedDisorder .amended1988 .established prohibitDisorder.planHarm prohibitDisorder.socialOrder
  == some .negated
#guard queriedDisorder .amended2018 .established prohibitDisorder.disruption prohibitDisorder.nationalPlan
  == some .negated
CNLAW-END-TESTS -/
