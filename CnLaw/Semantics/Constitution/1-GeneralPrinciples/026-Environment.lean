import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-!
# 宪法总纲：环境保护与绿化

保护和改善共用两类环境对象；防治覆盖污染及其他公害。
组织、鼓励植树造林与保护林木并列，不由本条直接设立责任追究或采伐许可。
-/
namespace CnLaw.Semantics.Constitution.Environment

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article26
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家保护和改善生活环境和生态环境，防治污染和其他公害。
  | S protectEnvironment source 26 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "环境职责的共同国家主体，不直接指定调查、管理或执法机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜保护和改善生活环境和生态环境，防治污染和其他公害
    | VERB
      -- AI 层级原文：动词短语｜保护和改善生活环境和生态环境
      | VERB
        -- AI 层级原文：动词短语｜保护和改善
        | VERB
          | VERB "保护" =>
              model_word protect : ObjectId := ⟨"cn.constitution.art26.protect"⟩ =>
                { explanation := "保护两类环境。", value := .term protect }
          | CCONJ "和"
          | VERB "改善" .conj =>
              model_word improve : ObjectId := ⟨"cn.constitution.art26.improve"⟩ =>
                { explanation := "改善两类环境，不必与保护同时为一个行动。", value := .term improve }
        -- AI 层级原文：名词短语｜生活环境和生态环境
        | NOUN
          -- AI 层级原文：名词短语｜生活环境
          | NOUN export_term livingEnvironmentTerm
            | NOUN "生活"
            | NOUN "环境" =>
                model_word livingEnvironment : ObjectId := ⟨"cn.constitution.art26.livingEnvironment"⟩ =>
                  { explanation := "保护及改善的生活环境对象。", value := .term livingEnvironment }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜生态环境
          | NOUN .conj export_term ecologicalEnvironmentTerm
            | NOUN "生态"
            | NOUN "环境" =>
                model_word ecologicalEnvironment : ObjectId := ⟨"cn.constitution.art26.ecologicalEnvironment"⟩ =>
                  { explanation := "保护及改善的生态环境对象。", value := .term ecologicalEnvironment }
        , { description := "保护、改善均作用于两类环境；查询某项职责无需同时证明两种动作或两种环境。",
            formalization := fun node =>
              model_phrase root_field protection :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, protects, improves, living, ecological) =>
                    inScope.and ((protects.or improves).and (living.or ecological))
                  blocked := fun _ => .negated
                  effect := .duty } => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜防治污染和其他公害
      | VERB .conj
        -- AI 层级原文：动词短语｜防治
        | VERB
          | VERB "防" =>
              model_word prevent : ObjectId := ⟨"cn.constitution.art26.prevent"⟩ =>
                { explanation := "防治中的预防行动。", value := .term prevent }
          | VERB "治" =>
              model_word remedy : ObjectId := ⟨"cn.constitution.art26.remedy"⟩ =>
                { explanation := "防治中的治理行动。", value := .term remedy }
        -- AI 层级原文：名词短语｜污染和其他公害
        | NOUN
          | NOUN "污染" export_term pollutionTerm =>
              model_word pollution : ObjectId := ⟨"cn.constitution.art26.pollution"⟩ =>
                { explanation := "防治对象之一。", value := .term pollution }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜其他公害
          | NOUN .conj
            | ADJ "其他"
            | NOUN "公害" =>
                model_word otherHazard : ObjectId := ⟨"cn.constitution.art26.otherHazard"⟩ =>
                  { explanation := "其他公害的开放类别，须逐案核证。", value := .term otherHazard }
        , { description := "预防和治理均涵盖污染与其他经核证的公害；不得把缺证的事项记成未发生。",
            formalization := fun node =>
              model_phrase root_field abatement :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, prevention, remedy, pollution, otherHazard) =>
                    inScope.and ((prevention.or remedy).and (pollution.or otherHazard))
                  blocked := fun _ => .negated
                  effect := .duty } => node }
      , { description := "两组职责的动作和对象分别组合；不推断某项法定许可、处罚或治理结果。"
          formalization := fun node =>
            model_phrase root_field inquiries :
              (FactStatus → OrgId → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                List (NKind × ObjectId × ObjectId × FactStatus)) :=
              (fun scope actor classify act =>
                let active := if actor == protectEnvironment.state then scope else .negated
                let relate := fun (actions targets : List ObjectId) => actions.flatMap fun action => targets.map fun target =>
                  (NKind.duty, action, target, active.and ((classify target).and (act action target)))
                relate [protectEnvironment.protect, protectEnvironment.improve]
                  [protectEnvironment.livingEnvironment, protectEnvironment.ecologicalEnvironment] ++
                relate [protectEnvironment.prevent, protectEnvironment.remedy]
                  [protectEnvironment.pollution, protectEnvironment.otherHazard]) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家组织和鼓励植树造林，保护林木。
  | S forests source 26 "2"
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "组织、鼓励与保护的共同国家主体。", value := .term state }
    -- AI 层级原文：动词短语｜组织和鼓励植树造林，保护林木
    | VERB
      -- AI 层级原文：动词短语｜组织和鼓励植树造林
      | VERB
        -- AI 层级原文：动词短语｜组织和鼓励
        | VERB
          | VERB "组织" =>
              model_word organizePlanting : ObjectId := ⟨"cn.constitution.art26.organizePlanting"⟩ =>
                { explanation := "组织植树造林，与鼓励分开。", value := .term organizePlanting }
          | CCONJ "和"
          | VERB "鼓励" .conj =>
              model_word encouragePlanting : ObjectId := ⟨"cn.constitution.art26.encouragePlanting"⟩ =>
                { explanation := "鼓励不等于授予个案补贴。", value := .term encouragePlanting }
        -- AI 层级原文：动词短语｜植树造林
        | VERB
          | VERB "植"
          | NOUN "树"
          | VERB "造"
          | NOUN "林" =>
              model_word plantingTrees : ObjectId := ⟨"cn.constitution.art26.plantingTrees"⟩ =>
                { explanation := "组织或鼓励的完整植树造林活动。", value := .term plantingTrees }
        , { description := "组织和鼓励共同作用于植树造林，不在这里设定实际批准或给付。",
            formalization := fun node =>
              model_phrase root_field planting :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, organize, encourage, plantingTrees) =>
                    inScope.and ((organize.or encourage).and plantingTrees)
                  blocked := fun _ => .negated
                  effect := .duty } => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜保护林木
      | VERB .conj
        | VERB "保护" =>
            model_word protectTrees : ObjectId := ⟨"cn.constitution.art26.protectTrees"⟩ =>
              { explanation := "保护林木与植树造林各为一道规范。", value := .term protectTrees }
        | NOUN "林木" =>
            model_word trees : ObjectId := ⟨"cn.constitution.art26.trees"⟩ =>
              { explanation := "保育的特定对象；不推断个案采伐权。", value := .term trees }
        , { description := "保护林木另为一项职责，不以已开展植树造林为前提。",
            formalization := fun node =>
              model_phrase root_field conservation :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, forests) => inScope.and forests
                  blocked := fun _ => .negated
                  effect := .duty } => node }
      , { description := "保护林木不以前两项植树造林的证据为前提。"
          formalization := fun node =>
            model_phrase root_field duties :
              (FactStatus → OrgId → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                List (NKind × ObjectId × ObjectId × FactStatus)) :=
              (fun scope actor classify act =>
                let active := if actor == forests.state then scope else .negated
                [(forests.organizePlanting, forests.plantingTrees),
                 (forests.encouragePlanting, forests.plantingTrees),
                 (forests.protectTrees, forests.trees)].map fun (action, target) =>
                  (NKind.duty, action, target, active.and ((classify target).and (act action target)))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Environment
