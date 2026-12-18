import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：自然资源的归属、保护和禁令

区别自然资源的开放列举、依法集体所有的例外、国家的两项义务和对侵占或破坏的禁令。
不以资源名称代替权属证据，也不由禁令推定执法权限或处罚。
-/
namespace CnLaw.Semantics.Constitution.NaturalResources

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature prohibitUndermine)

formalized_article article9
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜矿藏、水流、森林、山岭、草原、荒地、滩涂等自然资源，都属于国家所有，即全民所有；由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂除外。
  | S resourceOwnership source 9 "1"
    -- AI 层级原文：从句｜矿藏、水流、森林、山岭、草原、荒地、滩涂等自然资源，都属于国家所有，即全民所有
    | S
      -- AI 层级原文：名词短语｜矿藏、水流、森林、山岭、草原、荒地、滩涂等自然资源
      | NOUN
        -- AI 层级原文：名词短语·修饰｜矿藏、水流、森林、山岭、草原、荒地、滩涂等
        | NOUN .adjunction
          | NOUN "矿藏"
          | PUNCT "、" []
          | NOUN "水流" .conj
          | PUNCT "、" []
          | NOUN "森林" .conj
          | PUNCT "、" []
          | NOUN "山岭" .conj
          | PUNCT "、" []
          | NOUN "草原" .conj
          | PUNCT "、" []
          | NOUN "荒地" .conj
          | PUNCT "、" []
          | NOUN "滩涂" .conj
          | PART "等"
          , { description := "「等」是开放列举，未列名不等于不是自然资源。" }
        | ADJ "自然"
        | NOUN "资源" =>
            model_word root_field resources : ObjectId := ⟨"cn.constitution.art9.naturalResources"⟩ =>
              { explanation := "归属、利用和禁令所指的资源；具体对象是否属此类仍须证据。", value := .term resources }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜都属于国家所有，即全民所有
      | VERB
        | ADV "都"
        | VERB "属于"
        -- AI 层级原文：名词短语｜国家所有
        | NOUN
          | NOUN "国家" =>
              model_word root_field state : OrgId := stateNature.subject.id =>
                { explanation := "国家所有在本句由「即全民所有」说明。", value := .term state }
          | NOUN "所有"
        | PUNCT "，"
        | ADV "即"
        -- AI 层级原文：名词短语｜全民所有
        | NOUN
          | NOUN "全民"
          | NOUN "所有"
        , { description := "「全民所有」同位说明本句中的国家所有，不增加并列所有人。" }
    | PUNCT "；"
    -- AI 层级原文：从句｜由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂除外
    | S
      -- AI 层级原文：名词短语｜由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂
      | NOUN
        -- AI 层级原文：动词短语·修饰｜由法律规定属于集体所有的
        | VERB .adjunction
          -- AI 层级原文：介词短语·修饰｜由法律
          | ADP .adjunction
            | ADP "由"
            | NOUN "法律"
          | VERB "规定"
          -- AI 层级原文：动词短语｜属于集体所有
          | VERB
            | VERB "属于"
            -- AI 层级原文：名词短语｜集体所有
            | NOUN
              | NOUN "集体"
              | NOUN "所有"
          | PART "的"
        -- AI 层级原文：名词短语｜森林和山岭、草原、荒地、滩涂
        | NOUN
          | NOUN "森林"
          | CCONJ "和" []
          | NOUN "山岭" .conj
          | PUNCT "、" []
          | NOUN "草原" .conj
          | PUNCT "、" []
          | NOUN "荒地" .conj
          | PUNCT "、" []
          | NOUN "滩涂" .conj
        , { description := "依法认定集体所有的限定覆盖所列五类；不是只有森林带这个限定。" }
      | VERB "除外" =>
          model_word root_field ownership :
            ((FactStatus × FactStatus × FactStatus) → FactStatus × FactStatus) :=
            (fun (inScopeResource, listedType, collectiveByLaw) =>
              let exception := listedType.and collectiveByLaw
              (inScopeResource.and exception.not, inScopeResource.and exception)) =>
            { explanation := "输入是属本句范围的资源、属例外五类、依法确认集体所有；输出依次为默认归属与集体例外。",
              value := .term ownership }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保障自然资源的合理利用，保护珍贵的动物和植物。
  | S protectResources source 9 "2"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "两项职责共用主体；本句不分派给特定机关。", value := .term state }
    -- AI 层级原文：动词短语｜保障自然资源的合理利用，保护珍贵的动物和植物
    | VERB
      -- AI 层级原文：动词短语｜保障自然资源的合理利用
      | VERB
        | VERB "保障"
        -- AI 层级原文：名词短语｜自然资源的合理利用
        | NOUN
          -- AI 层级原文：名词短语·修饰｜自然资源的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜自然资源
            | NOUN
              | ADJ "自然"
              | NOUN "资源"
              , { formalization := fun node =>
                    model_phrase root_field resources : ObjectId := resourceOwnership.resources => node }
            | PART "的"
          | ADJ "合理" .amod
          | VERB "利用" =>
              model_word root_field reasonableUse :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, resource) => inScope.and resource
                  blocked := fun _ => .negated
                  effect := .duty } =>
                { explanation := "保障合理利用是国家职责，不等于某项利用已获许可。",
                  value := .term reasonableUse }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜保护珍贵的动物和植物
      | VERB .conj
        | VERB "保护"
        -- AI 层级原文：名词短语｜珍贵的动物和植物
        | NOUN
          -- AI 层级原文：形容词短语·修饰｜珍贵的
          | ADJ .adjunction
            | ADJ "珍贵"
            | PART "的"
          -- AI 层级原文：名词短语｜动物和植物
          | NOUN
            | NOUN "动物"
            | CCONJ "和" []
            | NOUN "植物" .conj
          , { description := "「珍贵」共同限定动物和植物。", formalization := fun node =>
              model_phrase root_field preserve :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, animal, plant, precious) =>
                    inScope.and ((animal.or plant).and precious)
                  blocked := fun _ => .negated
                  effect := .duty } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜禁止任何组织或者个人用任何手段侵占或者破坏自然资源。
  | S prohibitEncroachment source 9 "2"
    -- AI 层级原文：动词短语｜禁止任何组织或者个人用任何手段侵占或者破坏自然资源
    | VERB
      | VERB "禁止"
      -- AI 层级原文：从句｜任何组织或者个人用任何手段侵占或者破坏自然资源
      | S
        -- AI 层级原文：名词短语｜任何组织或者个人
        | NOUN
          | DET "任何" .det
          -- AI 层级原文：名词短语｜组织或者个人
          | NOUN
            | NOUN "组织" =>
                use_term prohibitUndermine.organizationTerm => ClauseTree.writtenToken .NOUN spelling
            | CCONJ "或者" []
            | NOUN "个人" .conj =>
                use_term prohibitUndermine.personTerm => ClauseTree.writtenToken .NOUN spelling
        -- AI 层级原文：动词短语｜用任何手段侵占或者破坏自然资源
        | VERB
          -- AI 层级原文：介词短语·修饰｜用任何手段
          | ADP .adjunction
            | ADP "用"
            -- AI 层级原文：名词短语｜任何手段
            | NOUN
              | DET "任何"
              | NOUN "手段"
            , { description := "「任何手段」共辖侵占和破坏；不增加限于某种手段的条件。" }
          -- AI 层级原文：动词短语｜侵占或者破坏
          | VERB
            | VERB "侵占"
            | CCONJ "或者" []
            | VERB "破坏" .conj
          -- AI 层级原文：名词短语｜自然资源
          | NOUN
            | ADJ "自然"
            | NOUN "资源"
            , { formalization := fun node =>
                model_phrase root_field resources : ObjectId := resourceOwnership.resources => node }
      , { description := "主体与行为各为析取，资源和法源适用性仍须证据；不推出处罚或执行的授权。",
          formalization := fun node =>
            model_phrase root_field rule :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, organization, person, encroaches, damages, resource) =>
                  inScope.and ((organization.or person).and ((encroaches.or damages).and resource))
                blocked := fun _ => .negated
                effect := .prohibition } => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NaturalResources
