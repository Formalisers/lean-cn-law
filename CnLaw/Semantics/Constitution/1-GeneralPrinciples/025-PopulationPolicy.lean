import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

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
        | VERB "推行" =>
            model_word promote : ObjectId := ⟨"cn.constitution.art25.implementPolicy"⟩ =>
              { explanation := "国家推行政策的行动，与政策目标是否已经实现分别核对。"
                value := .term promote }
        -- AI 层级原文：名词短语｜计划生育
        | NOUN export_term familyPlanningTerm
          | NOUN "计划"
          | VERB "生育" =>
              model_word policy : ObjectId := ⟨"cn.constitution.art25.familyPlanning"⟩ =>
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
                model_word populationGrowth : ObjectId := ⟨"cn.constitution.art25.populationGrowth"⟩ =>
                  { explanation := "协调关系的一方，不是已经测得的增长率或个案事实。",
                    value := .term populationGrowth }
          -- AI 层级原文：动词短语｜同经济和社会发展计划相适应
          | VERB
            -- AI 层级原文：介词短语·修饰｜同经济和社会发展计划
            | ADP .adjunction
              | ADP "同"
              -- AI 层级原文：名词短语｜经济和社会发展计划
              | NOUN export_term developmentPlanTerm
                -- AI 层级原文：名词短语·修饰｜经济和社会
                | NOUN .adjunction
                  | NOUN "经济"
                  | CCONJ "和"
                  | NOUN "社会" .conj
                | NOUN "发展"
                | NOUN "计划" =>
                    model_word developmentPlan : ObjectId :=
                      ⟨"cn.constitution.art25.economicAndSocialDevelopmentPlan"⟩ =>
                        { explanation := "经济和社会共享「发展计划」，未指定具体计划、年份或指标。",
                          value := .term developmentPlan }
            | ADV "相"
            | VERB "适应" =>
                model_word compatibility : ObjectId := ⟨"cn.constitution.art25.growthPlanCompatibility"⟩ =>
                  { explanation := "关系的一端是人口增长，另一端是经济社会发展计划；须核二者是否相符。"
                    value := .term compatibility }
            , { description := "适应关系需要已知的增长、发展计划以及二者相符的独立证据，不从推行政策推出已成事实。",
                formalization := fun node =>
                  model_phrase root_field alignment :
                    (FactStatus × FactStatus × FactStatus → FactStatus) :=
                    (fun (growth, plan, compatible) => growth.and (plan.and compatible)) => node }
      , { description := "「使」引出推行政策所要达到的目的，不陈述已经达到的事实。"
          formalization := fun node =>
            model_phrase root_field modality : NKind := .purpose =>
              node.withClauseLink .purpose (some 2) (some 0) }
    | PUNCT "。"

/-- Reject a mismatched purpose edge rather than inferring an achieved outcome
from the implementation of the policy alone. -/
def assessPopulationPolicy (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding)
    (actor : OrgId) (present : ObjectId → FactStatus)
    (implementation : ObjectId → ObjectId → FactStatus)
    (relation : ObjectId → ObjectId → ObjectId → FactStatus) : Option (FactStatus × FactStatus) := do
  let [goal] := tree.subtrees.filter (fun part =>
    match part.value.cat.link with
    | some (.purpose, some 2, some 0) => true
    | _ => false) | none
  let [action, _, purpose] := goal.children | none
  let spell := fun part => String.join ((ClauseTree.components part).map (·.text))
  guard (spell action == "推行计划生育" && spell purpose == "使人口的增长同经济和社会发展计划相适应")
  let scope := if actor == populationPolicy.state then FactStatus.established else .negated
  return (scope.and (implementation populationPolicy.promote populationPolicy.policy),
    scope.and (populationPolicy.model.expected.alignment
      (present populationPolicy.populationGrowth, present populationPolicy.developmentPlan,
       relation populationPolicy.compatibility populationPolicy.populationGrowth populationPolicy.developmentPlan)))

end CnLaw.Semantics.Constitution.PopulationPolicy
