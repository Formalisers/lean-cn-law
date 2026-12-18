import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：专业人才与知识分子

培养对象的服务方向与知识分子在现代化建设中的作用分别落在原句各自层级。
「创造条件」和「发挥作用」有目的关联，不确认某人已作出贡献或已获任职资格。
-/
namespace CnLaw.Semantics.Constitution.ProfessionalTalent

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article23
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家培养为社会主义服务的各种专业人才，扩大知识分子的队伍，创造条件，充分发挥他们在社会主义现代化建设中的作用。
  | S developTalent source 23 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "培养、扩大队伍及创造条件均为国家层面的职责。",
            value := .term state }
    -- AI 层级原文：动词短语｜培养为社会主义服务的各种专业人才，扩大知识分子的队伍，创造条件，充分发挥他们在社会主义现代化建设中的作用
    | VERB
      -- AI 层级原文：动词短语｜培养为社会主义服务的各种专业人才
      | VERB
        | VERB "培养"
        -- AI 层级原文：名词短语｜为社会主义服务的各种专业人才
        | NOUN
          -- AI 层级原文：动词短语·修饰｜为社会主义服务的
          | VERB .adjunction
            -- AI 层级原文：介词短语·修饰｜为社会主义
            | ADP .adjunction
              | ADP "为"
              | NOUN "社会主义"
            | VERB "服务"
            | PART "的"
            , { description := "服务方向直接限定本项培养对象，不自动改写下文的知识分子类别。" }
          | DET "各种"
          -- AI 层级原文：名词短语｜专业人才
          | NOUN
            | ADJ "专业"
            | NOUN "人才" =>
                model_word root_field professionals : ObjectId := ⟨"cn.constitution.art23.professionals"⟩ =>
                  { explanation := "培养对象不因「各种」成为封闭专业名单，也不等同于知识分子队伍。",
                    value := .term professionals }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜扩大知识分子的队伍
      | VERB .conj
        | VERB "扩大"
        -- AI 层级原文：名词短语｜知识分子的队伍
        | NOUN
          -- AI 层级原文：名词短语·修饰｜知识分子的
          | NOUN .adjunction
            | NOUN "知识分子" =>
                model_word root_field intellectuals : ObjectId := ⟨"cn.constitution.art23.intellectuals"⟩ =>
                  { explanation := "被扩大的队伍所指人员类别；不按某一个职业或学历自动认定身份。",
                    value := .term intellectuals }
            | PART "的"
          | NOUN "队伍"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜创造条件
      | VERB .conj
        | VERB "创造"
        | NOUN "条件" =>
            model_word root_field conditions : ObjectId := ⟨"cn.constitution.art23.enablingConditions"⟩ =>
              { explanation := "为后项发挥作用创造条件；不由此确定给付、岗位或既有贡献。",
                value := .term conditions }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜充分发挥他们在社会主义现代化建设中的作用
      | VERB .conj
        | ADV "充分"
        | VERB "发挥"
        -- AI 层级原文：名词短语｜他们在社会主义现代化建设中的作用
        | NOUN
          -- AI 层级原文：动词短语·修饰｜他们在社会主义现代化建设中的
          | VERB .adjunction
            | PRON "他们" =>
                model_word root_field referent : ObjectId := intellectuals =>
                  { explanation := "采用就近回指知识分子的读法；也可宽读涵盖前项人才，不能因此把两个类别等同。",
                    value := .term referent }
            -- AI 层级原文：动词短语｜在社会主义现代化建设中
            | VERB
              -- AI 层级原文：介词短语·修饰｜在社会主义现代化建设
              | ADP .adjunction
                | ADP "在"
                -- AI 层级原文：名词短语｜社会主义现代化建设
                | NOUN
                  | NOUN "社会主义"
                  | NOUN "现代化"
                  | NOUN "建设"
              | ADP "中"
            | PART "的"
          | NOUN "作用" =>
              model_word root_field role : ObjectId := ⟨"cn.constitution.art23.modernizationRole"⟩ =>
                { explanation := "发挥作用发生在社会主义现代化建设中的制度性目标。",
                  value := .term role }
      , { formalization := fun node => model_phrase root_field modality : NKind := .duty => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ProfessionalTalent
