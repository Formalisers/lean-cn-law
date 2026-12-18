import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：国有企业经营自主与民主管理

1993 年两款均由「国营企业」改为「国有企业」，首款不再列原有的两项前提。
不据这处改文断言跨法等义，也不把第二款保障民主管理的方式清单读成封闭列举。
-/
namespace CnLaw.Semantics.Constitution.StateEnterprise

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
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
         fun _ tree => do
            let old ← stateRunAtNode tree
            let new ← stateOwnedAtNode tree
            let [ownerCategory] := [old, new].filterMap id | none
            let inLaw ← (rightAtNode tree).join
            let legacy ← legacyConditionsAtNode tree
            return (ownerCategory, inLaw legacy.isSome)⟩)
    -- AI 层级原文：名词短语｜国营企业
    | NOUN
      | ([node_version retained_from .enacted1982 through .amended1988 =>
            -- AI 层级原文：名词短语｜国营
            (| NOUN
              | NOUN "国营" =>
                  model_word stateRun : ObjectId := ⟨"cn.constitution.art16.stateRunEnterprise"⟩
                    at_slot ⟨`stateRun, .nominal⟩ =>
                      { explanation := "旧版企业类名；不据词面推定某一家企业的经营或权属。",
                        value := .term stateRun }),
          node_version retained_from .amended1993 =>
            -- AI 层级原文：名词短语｜国有
            (| NOUN
              | NOUN "国有" =>
                  model_word stateOwned : ObjectId := ⟨"cn.constitution.art16.stateOwnedEnterprise"⟩
                    at_slot ⟨`stateOwned, .nominal⟩ =>
                      { explanation := "新版企业类名；不把旧版经营条件导入新版。",
                        value := .term stateOwned })])
      | NOUN "企业"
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
                  | VERB "服从"
                  -- AI 层级原文：名词短语｜国家的统一领导
                  | NOUN
                    -- AI 层级原文：名词短语·修饰｜国家的
                    | NOUN .adjunction
                      | NOUN "国家"
                      | PART "的"
                    | ADJ "统一"
                    | NOUN "领导"
                | CCONJ "和"
                -- AI 层级原文：动词短语｜全面完成国家计划
                | VERB .conj
                  | ADV "全面"
                  | VERB "完成"
                  -- AI 层级原文：名词短语｜国家计划
                  | NOUN
                    | NOUN "国家"
                    | NOUN "计划"
                | PART "的"
              | NOUN "前提"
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
              | NOUN "法律"
              | NOUN "规定"
            | PART "的"
          | NOUN "范围"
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
              | VERB "有"
              -- AI 层级原文：名词短语｜经营管理的自主权
              | NOUN
                -- AI 层级原文：动词短语·修饰｜经营管理的
                | VERB .adjunction
                  | VERB "经营"
                  | VERB "管理"
                  | PART "的"
                | NOUN "自主权"),
          node_version retained_from .amended1993 =>
            -- AI 层级原文：动词短语｜有权自主经营
            (| VERB
              | AUX "有权"
              | ADV "自主"
              | VERB "经营")])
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
         fun _ tree => do
            let old ← stateRunAtNode tree
            let new ← stateOwnedAtNode tree
            let [enterprise] := [old, new].filterMap id | none
            let duty ← (democracyAtNode tree).join
            let methods ← (methodsAtNode tree).join
            return (enterprise, duty, methods)⟩)
    -- AI 层级原文：名词短语｜国营企业
    | NOUN
      | ([node_version retained_from .enacted1982 through .amended1988 =>
            -- AI 层级原文：名词短语｜国营
            (| NOUN
              | NOUN "国营" =>
                  model_word stateRun : ObjectId := operateAutonomously.stateRun
                    at_slot ⟨`stateRun, .nominal⟩ =>
                      { explanation := "复用首款旧版类名。", value := .term stateRun }),
          node_version retained_from .amended1993 =>
            -- AI 层级原文：名词短语｜国有
            (| NOUN
              | NOUN "国有" =>
                  model_word stateOwned : ObjectId := operateAutonomously.stateOwned
                    at_slot ⟨`stateOwned, .nominal⟩ =>
                      { explanation := "复用首款新版类名。", value := .term stateOwned })])
      | NOUN "企业"
    -- AI 层级原文：动词短语｜依照法律规定，通过职工代表大会和其他形式，实行民主管理
    | VERB
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照"
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律"
          | NOUN "规定"
      | PUNCT "，"
      -- AI 层级原文：介词短语·修饰｜通过职工代表大会和其他形式
      | ADP .adjunction
        | ADP "通过"
        -- AI 层级原文：名词短语｜职工代表大会和其他形式
        | NOUN
          -- AI 层级原文：名词短语｜职工代表大会
          | NOUN
            | NOUN "职工"
            | NOUN "代表"
            | NOUN "大会"
          | CCONJ "和"
          -- AI 层级原文：名词短语｜其他形式
          | NOUN .conj
            | ADJ "其他"
            | NOUN "形式"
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
      | NOUN
        | ADJ "民主"
        | NOUN "管理" =>
            model_word methods : (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (withinLaw, congress, other) => withinLaw.and (congress.or other))
              at_slot ⟨`methods, .nominal⟩ =>
                { explanation := "区分职责本身与具体方式的合法适用；未知的其他方式不能视为被否定。",
                  value := .term methods }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateEnterprise
