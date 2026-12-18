import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：人口政策及其发展目标

本条陈述国家的人口政策及其协调目标，不设定个人生育数量、行政手段、给付资格或处罚。
-/
namespace CnLaw.Semantics.Constitution.PopulationPolicy

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article25
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家推行计划生育，使人口的增长同经济和社会发展计划相适应。
  | S populationPolicy source 25 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "政策的国家主体，不能据此指定具体执法机关。", value := .term state }
    -- AI 层级原文：动词短语｜推行计划生育，使人口的增长同经济和社会发展计划相适应
    | VERB
      -- AI 层级原文：动词短语｜推行计划生育
      | VERB
        | VERB "推行"
        -- AI 层级原文：名词短语｜计划生育
        | NOUN
          | NOUN "计划"
          | VERB "生育" =>
              model_word root_field policy : ObjectId := ⟨"cn.constitution.art25.familyPlanning"⟩ =>
                { explanation := "本句推行的政策；不从中推断某一时期的具体生育数量规定。",
                  value := .term policy }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜使人口的增长同经济和社会发展计划相适应
      | VERB .conj
        | VERB "使"
        -- AI 层级原文：从句｜人口的增长同经济和社会发展计划相适应
        | S
          -- AI 层级原文：名词短语｜人口的增长
          | NOUN
            -- AI 层级原文：名词短语·修饰｜人口的
            | NOUN .adjunction
              | NOUN "人口"
              | PART "的"
            | NOUN "增长" =>
                model_word root_field populationGrowth : ObjectId := ⟨"cn.constitution.art25.populationGrowth"⟩ =>
                  { explanation := "协调关系的一方，不是已经测得的增长率或个案事实。",
                    value := .term populationGrowth }
          -- AI 层级原文：动词短语｜同经济和社会发展计划相适应
          | VERB
            -- AI 层级原文：介词短语·修饰｜同经济和社会发展计划
            | ADP .adjunction
              | ADP "同"
              -- AI 层级原文：名词短语｜经济和社会发展计划
              | NOUN
                -- AI 层级原文：名词短语·修饰｜经济和社会
                | NOUN .adjunction
                  | NOUN "经济"
                  | CCONJ "和"
                  | NOUN "社会" .conj
                | NOUN "发展"
                | NOUN "计划" =>
                    model_word root_field developmentPlan : ObjectId :=
                      ⟨"cn.constitution.art25.economicAndSocialDevelopmentPlan"⟩ =>
                        { explanation := "经济和社会共享「发展计划」，未指定具体计划、年份或指标。",
                          value := .term developmentPlan }
            | ADV "相"
            | VERB "适应"
            , { description := "适应关系需要已知的增长、发展计划以及二者相符的独立证据，不从推行政策推出已成事实。",
                formalization := fun node =>
                  model_phrase root_field alignment :
                    (FactStatus × FactStatus × FactStatus → FactStatus) :=
                    (fun (growth, plan, compatible) => growth.and (plan.and compatible)) => node }
      , { formalization := fun node => model_phrase root_field modality : NKind := .purpose => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PopulationPolicy
