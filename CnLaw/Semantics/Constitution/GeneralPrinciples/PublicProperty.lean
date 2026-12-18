import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：公共财产保护

区分公共财产不可侵犯的原则、国家保护职责和侵占或破坏的禁令。
末句按国家或集体财产核对客体，不由财产名称推定个案权属，也不由禁令推出处罚。
-/
namespace CnLaw.Semantics.Constitution.PublicProperty

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature prohibitUndermine)

formalized_article article12
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜社会主义的公共财产神圣不可侵犯。
  | S inviolability source 12 "1"
    -- AI 层级原文：名词短语｜社会主义的公共财产
    | NOUN
      -- AI 层级原文：名词短语·修饰｜社会主义的
      | NOUN .adjunction
        | NOUN "社会主义"
        | PART "的"
      -- AI 层级原文：名词短语｜公共财产
      | NOUN
        | ADJ "公共" .amod
        | NOUN "财产" =>
            model_word root_field property : ObjectId := ⟨"cn.constitution.art12.socialistPublicProperty"⟩ =>
              { explanation := "本句的财产类别；不能据字面判断个案属于此类。",
                value := .term property }
    -- AI 层级原文：形容词短语｜神圣不可侵犯
    | ADJ
      | ADJ "神圣"
      -- AI 层级原文：动词短语｜不可侵犯
      | VERB
        | ADV "不"
        | AUX "可"
        | VERB "侵犯"
      , { description := "本句陈述不可侵犯原则；具体行为、主体和客体由下款禁令另行判断。",
          formalization := fun node =>
            model_phrase root_field principle : NKind := .purpose => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护社会主义的公共财产。
  | S protectProperty source 12 "2"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "国家负保护职责，不指定一个具体机关承担个案措施。", value := .term state }
    -- AI 层级原文：动词短语｜保护社会主义的公共财产
    | VERB
      | VERB "保护"
      -- AI 层级原文：名词短语｜社会主义的公共财产
      | NOUN
        -- AI 层级原文：名词短语·修饰｜社会主义的
        | NOUN .adjunction
          | NOUN "社会主义"
          | PART "的"
        -- AI 层级原文：名词短语｜公共财产
        | NOUN
          | ADJ "公共" .amod
          | NOUN "财产" =>
              model_word root_field property : ObjectId := inviolability.property =>
                { explanation := "复用首款所指财产类别，未给出认定某项财产的单独标准。",
                  value := .term property }
      , { formalization := fun node =>
            model_phrase root_field rule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, protectedProperty) => inScope.and protectedProperty
                blocked := fun _ => .negated
                effect := .duty } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜禁止任何组织或者个人用任何手段侵占或者破坏国家的和集体的财产。
  | S prohibitPropertyHarm source 12 "2"
    -- AI 层级原文：动词短语｜禁止任何组织或者个人用任何手段侵占或者破坏国家的和集体的财产
    | VERB
      | VERB "禁止"
      -- AI 层级原文：从句｜任何组织或者个人用任何手段侵占或者破坏国家的和集体的财产
      | S
        -- AI 层级原文：名词短语｜任何组织或者个人
        | NOUN
          | DET "任何" .det
          -- AI 层级原文：名词短语｜组织或者个人
          | NOUN
            | NOUN "组织" =>
                use_term prohibitUndermine.organizationTerm => ClauseTree.writtenToken .NOUN spelling
            | CCONJ "或者"
            | NOUN "个人" .conj =>
                use_term prohibitUndermine.personTerm => ClauseTree.writtenToken .NOUN spelling
        -- AI 层级原文：动词短语｜用任何手段侵占或者破坏国家的和集体的财产
        | VERB
          -- AI 层级原文：介词短语·修饰｜用任何手段
          | ADP .adjunction
            | ADP "用"
            -- AI 层级原文：名词短语｜任何手段
            | NOUN
              | DET "任何"
              | NOUN "手段"
            , { description := "作用于侵占与破坏两项，不设手段限制。" }
          -- AI 层级原文：动词短语｜侵占或者破坏
          | VERB
            | VERB "侵占"
            | CCONJ "或者"
            | VERB "破坏" .conj
          -- AI 层级原文：名词短语｜国家的和集体的财产
          | NOUN
            -- AI 层级原文：名词短语·修饰｜国家的和集体的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜国家的
              | NOUN
                | NOUN "国家"
                | PART "的"
              | CCONJ "和"
              -- AI 层级原文：名词短语｜集体的
              | NOUN .conj
                | NOUN "集体"
                | PART "的"
            | NOUN "财产"
            , { description := "两个修饰语共享「财产」，保护两类财产，不要求个案同时属于国家和集体。" }
      , { description := "两类主体、两项行为、两类权属各自择一；缺乏证据不当作不成立。",
          formalization := fun node =>
            model_phrase root_field rule :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (inScope, organization, person, encroaches, damages, stateAsset, collectiveAsset) =>
                  inScope.and ((organization.or person).and
                    ((encroaches.or damages).and (stateAsset.or collectiveAsset)))
                blocked := fun _ => .negated
                effect := .prohibition } => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PublicProperty
