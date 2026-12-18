import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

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
          | VERB "保护"
          | CCONJ "和"
          | VERB "改善" .conj
        -- AI 层级原文：名词短语｜生活环境和生态环境
        | NOUN
          -- AI 层级原文：名词短语｜生活环境
          | NOUN
            | NOUN "生活"
            | NOUN "环境"
          | CCONJ "和"
          -- AI 层级原文：名词短语｜生态环境
          | NOUN .conj
            | NOUN "生态"
            | NOUN "环境"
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
          | VERB "防"
          | VERB "治"
        -- AI 层级原文：名词短语｜污染和其他公害
        | NOUN
          | NOUN "污染"
          | CCONJ "和"
          -- AI 层级原文：名词短语｜其他公害
          | NOUN .conj
            | ADJ "其他"
            | NOUN "公害"
        , { description := "预防和治理均涵盖污染与其他经核证的公害；不得把缺证的事项记成未发生。",
            formalization := fun node =>
              model_phrase root_field abatement :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, prevention, remedy, pollution, otherHazard) =>
                    inScope.and ((prevention.or remedy).and (pollution.or otherHazard))
                  blocked := fun _ => .negated
                  effect := .duty } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家组织和鼓励植树造林，保护林木。
  | S forests source 26 "2"
    | NOUN "国家"
    -- AI 层级原文：动词短语｜组织和鼓励植树造林，保护林木
    | VERB
      -- AI 层级原文：动词短语｜组织和鼓励植树造林
      | VERB
        -- AI 层级原文：动词短语｜组织和鼓励
        | VERB
          | VERB "组织"
          | CCONJ "和"
          | VERB "鼓励" .conj
        -- AI 层级原文：动词短语｜植树造林
        | VERB
          | VERB "植"
          | NOUN "树"
          | VERB "造"
          | NOUN "林"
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
        | VERB "保护"
        | NOUN "林木"
        , { description := "保护林木另为一项职责，不以已开展植树造林为前提。",
            formalization := fun node =>
              model_phrase root_field conservation :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, forests) => inScope.and forests
                  blocked := fun _ => .negated
                  effect := .duty } => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Environment
