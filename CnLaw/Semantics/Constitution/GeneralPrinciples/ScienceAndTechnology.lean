import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：科学技术发展、普及与奖励

国家的三项职责分别指向科学事业、知识普及和成果奖励。
本条列出奖励对象类别，并不设立某一奖项、直接确认个人获奖资格或指定颁奖机关。
-/
namespace CnLaw.Semantics.Constitution.ScienceAndTechnology

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article20
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家发展自然科学和社会科学事业，普及科学和技术知识，奖励科学研究成果和技术发明创造。
  | S scienceAndTechnology source 20 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "发展、普及及奖励的共同规范主体；现实中的执行机关须另有法源。",
            value := .term state }
    -- AI 层级原文：动词短语｜发展自然科学和社会科学事业，普及科学和技术知识，奖励科学研究成果和技术发明创造
    | VERB
      -- AI 层级原文：动词短语｜发展自然科学和社会科学事业
      | VERB
        | VERB "发展"
        -- AI 层级原文：名词短语｜自然科学和社会科学事业
        | NOUN
          -- AI 层级原文：名词短语·修饰｜自然科学和社会科学
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜自然科学
            | NOUN
              | ADJ "自然"
              | NOUN "科学" =>
                  model_word root_field naturalScience : ObjectId := ⟨"cn.constitution.art20.naturalScience"⟩ =>
                    { explanation := "发展对象之一，与社会科学共享中心词「事业」。",
                      value := .term naturalScience }
            | CCONJ "和"
            -- AI 层级原文：名词短语｜社会科学
            | NOUN .conj
              | ADJ "社会"
              | NOUN "科学" =>
                  model_word root_field socialScience : ObjectId := ⟨"cn.constitution.art20.socialScience"⟩ =>
                    { explanation := "另一发展领域，不与自然科学等义。", value := .term socialScience }
          | NOUN "事业"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜普及科学和技术知识
      | VERB .conj
        | VERB "普及"
        -- AI 层级原文：名词短语｜科学和技术知识
        | NOUN
          -- AI 层级原文：名词短语·修饰｜科学和技术
          | NOUN .adjunction
            | NOUN "科学" =>
                model_word root_field scienceKnowledge : ObjectId := ⟨"cn.constitution.art20.scienceKnowledge"⟩ =>
                  { explanation := "科学知识是普及对象，不限于前半句的某一个学科。",
                    value := .term scienceKnowledge }
            | CCONJ "和"
            | NOUN "技术" .conj =>
                model_word root_field technicalKnowledge : ObjectId := ⟨"cn.constitution.art20.technicalKnowledge"⟩ =>
                  { explanation := "技术与科学共享中心词「知识」，不把知识当作获奖成果。",
                    value := .term technicalKnowledge }
          | NOUN "知识"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜奖励科学研究成果和技术发明创造
      | VERB .conj
        | VERB "奖励" =>
            model_word root_field awardPolicy :
              (CnLaw.RulePair.Rule FactStatus NKind FactStatus) :=
              { applies := id, blocked := fun _ => .negated, effect := .duty } =>
                { explanation := "本句规定国家奖励职责，不直接决定个案授奖或奖项金额。",
                  value := .term awardPolicy }
        -- AI 层级原文：名词短语｜科学研究成果和技术发明创造
        | NOUN
          -- AI 层级原文：名词短语｜科学研究成果
          | NOUN
            -- AI 层级原文：名词短语·修饰｜科学研究
            | NOUN .adjunction
              | NOUN "科学"
              | NOUN "研究"
            | NOUN "成果"
          | CCONJ "和"
          -- AI 层级原文：名词短语｜技术发明创造
          | NOUN .conj
            | NOUN "技术"
            -- AI 层级原文：名词短语｜发明创造
            | NOUN
              | NOUN "发明"
              | NOUN "创造"
          , { description := "两类奖励对象并列：科学研究成果、技术发明创造；未确定属于其中一类时保留未知。",
              formalization := fun node =>
                model_phrase root_field awardTarget : (FactStatus → FactStatus → FactStatus) :=
                  FactStatus.or => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ScienceAndTechnology
