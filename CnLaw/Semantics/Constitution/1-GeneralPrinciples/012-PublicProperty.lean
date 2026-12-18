import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

import CnLaw.Syntax.SharedAdjunct
/-!
# 宪法总纲：公共财产保护

区分公共财产不可侵犯的原则、国家保护职责和侵占或破坏的禁令。
末句按国家或集体财产核对客体，不由财产名称推定个案权属，也不由禁令推出处罚。
-/
namespace CnLaw.Semantics.Constitution.PublicProperty

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature prohibitUndermine)

formalized_article article12
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜社会主义的公共财产神圣不可侵犯。
  | S inviolability source 12 "1"
    -- AI 层级原文：名词短语｜社会主义的公共财产
    | NOUN export_term socialistPublicPropertyTerm
      -- AI 层级原文：名词短语·修饰｜社会主义的
      | NOUN .adjunction
        | NOUN "社会主义"
        | PART "的"
      -- AI 层级原文：名词短语｜公共财产
      | NOUN
        | ADJ "公共" .amod
        | NOUN "财产"
      , { description := "原文所称社会主义的公共财产；不由字面认定具体权属。"
          formalization := fun node =>
            model_phrase root_field property : ObjectId :=
              ⟨"cn.constitution.art12.socialistPublicProperty"⟩ => node }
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
      | VERB "保护" =>
          model_word protection : ObjectId := ⟨"cn.constitution.art12.protectPublicProperty"⟩ =>
            { explanation := "国家对首款所涉公共财产负保护职责。", value := .term protection }
      -- AI 层级原文：名词短语｜社会主义的公共财产
      | NOUN
        -- AI 层级原文：名词短语·修饰｜社会主义的
        | NOUN .adjunction
          | NOUN "社会主义"
          | PART "的"
        -- AI 层级原文：名词短语｜公共财产
        | NOUN
          | ADJ "公共" .amod
          | NOUN "财产"
        , { formalization := fun node => use_term inviolability.socialistPublicPropertyTerm => node }
      , { formalization := fun node =>
            model_phrase root_field rule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, protectedProperty) => inScope.and protectedProperty
                blocked := fun _ => .negated
                effect := .duty } =>
            model_phrase root_field dutyFor :
              (FactStatus → OrgId → (ObjectId → FactStatus) → FactStatus × NKind × ObjectId) :=
              (fun inScope actor classify =>
                (protectProperty.rule.activeStatus
                    (if actor == protectProperty.state then inScope else .negated,
                     classify inviolability.property),
                 protectProperty.rule.effect, protectProperty.protection)) => node }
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
          | DET "任何" .det =>
              model_word anyActor : ScopeQuantifier := .universal =>
                { explanation := "组织和个人共用同一个全称主体范围。", value := .term anyActor }
          -- AI 层级原文：名词短语｜组织或者个人
          | NOUN
            | NOUN "组织" =>
                use_term prohibitUndermine.organizationTerm =>
                  model_word organization : ObjectId := ⟨"cn.constitution.art12.organization"⟩ =>
                    { explanation := "本禁令的法定主体类别之一。", value := .term organization }
            | CCONJ "或者"
            | NOUN "个人" .conj =>
                use_term prohibitUndermine.personTerm =>
                  model_word person : ObjectId := ⟨"cn.constitution.art12.person"⟩ =>
                    { explanation := "本禁令的法定主体类别之一。", value := .term person }
        -- AI 层级原文：动词短语｜用任何手段侵占或者破坏国家的和集体的财产
        | VERB
          -- AI 层级原文：介词短语·修饰｜用任何手段
          | ADP .adjunction
            | ADP "用"
            -- AI 层级原文：名词短语｜任何手段
            | NOUN
              | DET "任何" =>
                  model_word anyMeans : ScopeQuantifier := .universal =>
                    { explanation := "手段不限；不要求某一种手段已有证据。", value := .term anyMeans }
              | NOUN "手段"
            , { description := "作用于侵占与破坏两项，不设手段限制。", adjunctDistribution := .distributive }
          -- AI 层级原文：动词短语｜侵占或者破坏
          | VERB
            | VERB "侵占" =>
                model_word encroach : ObjectId := ⟨"cn.constitution.art12.encroach"⟩ =>
                  { explanation := "与破坏择一，使用同一个财产范围。", value := .term encroach }
            | CCONJ "或者"
            | VERB "破坏" .conj =>
                model_word destroy : ObjectId := ⟨"cn.constitution.art12.destroy"⟩ =>
                  { explanation := "与侵占择一，适用同样的主体和客体。", value := .term destroy }
          -- AI 层级原文：名词短语｜国家的和集体的财产
          | NOUN
            -- AI 层级原文：名词短语·修饰｜国家的和集体的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜国家的
              | NOUN
                | NOUN "国家" =>
                    model_word stateAssets : ObjectId := ⟨"cn.constitution.art12.stateAssets"⟩ =>
                      { explanation := "国家财产这一权属分支，不据名称推定权属。", value := .term stateAssets }
                | PART "的"
              | CCONJ "和"
              -- AI 层级原文：名词短语｜集体的
              | NOUN .conj
                | NOUN "集体" =>
                    model_word collectiveAssets : ObjectId := ⟨"cn.constitution.art12.collectiveAssets"⟩ =>
                      { explanation := "集体财产是独立分支，不要求同时属于国家。", value := .term collectiveAssets }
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
                effect := .prohibition } =>
            model_phrase root_field decision :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                (ObjectId → FactStatus) → Option (FactStatus × NKind)) :=
              (fun inScope actor conduct ownership => do
                guard (prohibitPropertyHarm.anyActor == .universal &&
                  prohibitPropertyHarm.anyMeans == .universal)
                let rule := prohibitPropertyHarm.rule
                return (rule.activeStatus
                  (inScope, actor prohibitPropertyHarm.organization, actor prohibitPropertyHarm.person,
                   conduct prohibitPropertyHarm.encroach, conduct prohibitPropertyHarm.destroy,
                   ownership prohibitPropertyHarm.stateAssets, ownership prohibitPropertyHarm.collectiveAssets),
                  rule.effect)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PublicProperty
