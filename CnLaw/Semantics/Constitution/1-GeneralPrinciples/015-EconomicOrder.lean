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
            let modern := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1993).contains edition
            guard (market.isSome == modern && planned.isSome != modern && basis.isSome != modern)
            let [system] := [planned, market].filterMap id | none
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
                | NOUN "社会主义"
                | NOUN "公有制" =>
                    model_word basis : ObjectId := publicOwnershipFoundation.publicOwnership
                      at_slot ⟨`basis, .modifier⟩ =>
                        { explanation := "旧版明确的制度基础，复用第六条所指的社会主义公有制。",
                          value := .term basis }
              | NOUN "基础"
            | ADP "上"),
        node_version retained_from .amended1993 absent])
    -- AI 层级原文：动词短语｜实行计划经济
    | VERB
      | VERB "实行"
      | ([node_version retained_from .enacted1982 through .amended1988 =>
              -- AI 层级原文：名词短语｜计划经济
              (| NOUN
                | NOUN "计划" =>
                    model_word planned : ObjectId := ⟨"cn.constitution.art15.plannedEconomy"⟩
                      at_slot ⟨`planned, .nominal⟩ =>
                        { explanation := "整个计划经济是旧版实行的体制。", value := .term planned }
                | NOUN "经济"
                , { formalization := fun node => export_term plannedEconomyTerm => node }),
            node_version retained_from .amended1993 =>
              -- AI 层级原文：名词短语｜社会主义市场经济
              (| NOUN
                | NOUN "社会主义"
                | NOUN "市场" =>
                    model_word market : ObjectId := ⟨"cn.constitution.art11.socialistMarketEconomy"⟩
                      at_slot ⟨`market, .nominal⟩ =>
                        { explanation := "1993 年首次在宪法正文使用这一术语；保留已有术语标识，使用处各取本条法源。"
                          value := .term market }
                | NOUN "经济"
                , { formalization := fun node => export_term _root_.CnLaw.Semantics.Constitution.NonPublicEconomy.marketComponent.marketEconomyTerm => node })])
    | PUNCT "。"

  -- AI 层级原文：句子｜国家通过经济计划的综合平衡和市场调节的辅助作用，保证国民经济按比例地协调发展。
  | S coordinateWithPlanning source 15 "1" retained_from .enacted1982 through .amended1988
    | NOUN "国家"
    -- AI 层级原文：介词短语·修饰｜通过经济计划的综合平衡和市场调节的辅助作用
    | ADP .adjunction
      | ADP "通过"
      -- AI 层级原文：名词短语｜经济计划的综合平衡和市场调节的辅助作用
      | NOUN
        -- AI 层级原文：名词短语｜经济计划的综合平衡
        | NOUN
          -- AI 层级原文：名词短语·修饰｜经济计划的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜经济计划
            | NOUN
              | NOUN "经济"
              | NOUN "计划"
            | PART "的"
          -- AI 层级原文：名词短语｜综合平衡
          | NOUN
            | ADJ "综合"
            | NOUN "平衡" =>
                model_word root_field planningBalance : ObjectId := ⟨"cn.constitution.art15.planningBalance"⟩ =>
                  { explanation := "经济计划的综合平衡是旧版所列的调控途径。", value := .term planningBalance }
        | CCONJ "和"
        -- AI 层级原文：名词短语｜市场调节的辅助作用
        | NOUN .conj
          -- AI 层级原文：名词短语·修饰｜市场调节的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜市场调节
            | NOUN
              | NOUN "市场"
              | VERB "调节"
            | PART "的"
          -- AI 层级原文：名词短语｜辅助作用
          | NOUN
            | ADJ "辅助"
            | NOUN "作用" =>
                model_word root_field marketAid : ObjectId := ⟨"cn.constitution.art15.marketAdjustmentAid"⟩ =>
                  { explanation := "市场调节在旧版表述中有辅助作用，不能等同为新款的市场经济体制。",
                    value := .term marketAid }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜保证国民经济按比例地协调发展
    | VERB
      | VERB "保证"
      -- AI 层级原文：从句｜国民经济按比例地协调发展
      | S
        -- AI 层级原文：名词短语｜国民经济
        | NOUN
          | NOUN "国民"
          | NOUN "经济"
          , { formalization := fun node => use_term economicRole.nationalEconomyTerm => node }
        -- AI 层级原文：动词短语｜按比例地协调发展
        | VERB
          -- AI 层级原文：介词短语·修饰｜按比例地
          | ADP .adjunction
            | ADP "按"
            | NOUN "比例"
            | PART "地"
          | ADV "协调"
          | VERB "发展"
      , { description := "「按比例」限定协调发展，不从本句推出具体比例或各行业配额。",
          formalization := fun node => model_phrase root_field modality : NKind := .purpose => node }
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
        | VERB "加强"
        -- AI 层级原文：名词短语｜经济立法
        | NOUN
          | NOUN "经济"
          | NOUN "立法" =>
              model_word legislation : ObjectId := ⟨"cn.constitution.art15.economicLegislation"⟩ =>
                { explanation := "加强经济立法是国家职责，未授权某一主体采取具体措施。",
                  value := .term legislation }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜完善宏观调控
      | VERB .conj
        | VERB "完善"
        -- AI 层级原文：名词短语｜宏观调控
        | NOUN
          | ADJ "宏观"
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
                 (rule.effect, regulateEconomy.coordination, applies)]) => node }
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
            let organization ← (tree.boundWordValueAt ⟨`organization, .coordination⟩ "组织" organization).join
            let person ← (tree.boundWordValueAt ⟨`person, .coordination⟩ "个人" person).join
            let modern := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1993).contains edition
            guard (legal.isSome == modern && state.isSome == modern && plan.isSome != modern)
            let effective := rule modern plan.isSome
            return (effective, fun (inScope : FactStatus) (authority : OrgId → ObjectId → FactStatus)
                (actor actions : ObjectId → FactStatus) =>
              let legalStatus := match state, legal with
                | some issuer, some basis => authority issuer basis
                | _, _ => .established
              effective.activeStatus
                (inScope, legalStatus, actor organization, actor person, actions disruption,
                  plan.elim .negated actions))⟩)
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
            | NOUN "社会"
            | NOUN "经济"
            | NOUN "秩序"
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
                  | NOUN "国家"
                  | NOUN "经济"
                  | NOUN "计划"),
            node_version retained_from .amended1993 absent])
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EconomicOrder
