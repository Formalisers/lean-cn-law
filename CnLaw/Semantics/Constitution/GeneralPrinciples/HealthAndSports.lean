import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：医疗卫生与体育

分别记录发展医疗卫生和医药、支持举办设施、开展卫生活动、保护健康以及体育职责。
支持兴办医疗卫生设施不等于准予营业，也不由医药类别判定具体治疗的效果或准入。
-/
namespace CnLaw.Semantics.Constitution.HealthAndSports

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article21
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家发展医疗卫生事业，发展现代医药和我国传统医药，鼓励和支持农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施，开展群众性的卫生活动，保护人民健康。
  | S promotePublicHealth source 21 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "各项医疗卫生职责和支持政策共用主体；不指定个案执行机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜发展医疗卫生事业，发展现代医药和我国传统医药，鼓励和支持农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施，开展群众性的卫生活动，保护人民健康
    | VERB
      -- AI 层级原文：动词短语｜发展医疗卫生事业
      | VERB
        | VERB "发展"
        -- AI 层级原文：名词短语｜医疗卫生事业
        | NOUN
          -- AI 层级原文：名词短语｜医疗卫生
          | NOUN
            | NOUN "医疗"
            | NOUN "卫生"
          | NOUN "事业" =>
              model_word root_field healthServices : ObjectId := ⟨"cn.constitution.art21.healthServices"⟩ =>
                { explanation := "医疗卫生事业的发展任务，不直接产生给付资格。",
                  value := .term healthServices }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜发展现代医药和我国传统医药
      | VERB .conj
        | VERB "发展"
        -- AI 层级原文：名词短语｜现代医药和我国传统医药
        | NOUN
          -- AI 层级原文：名词短语｜现代医药
          | NOUN
            | ADJ "现代"
            | NOUN "医药" =>
                model_word root_field modernMedicine : ObjectId := ⟨"cn.constitution.art21.modernMedicine"⟩ =>
                  { explanation := "发展医药的对象之一，和本国传统医药并列。",
                    value := .term modernMedicine }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜我国传统医药
          | NOUN .conj
            | PRON "我国"
            | ADJ "传统"
            | NOUN "医药" =>
                model_word root_field traditionalMedicine : ObjectId := ⟨"cn.constitution.art21.traditionalMedicine"⟩ =>
                  { explanation := "「我国」直接限定此项；并列不代表对任一疗法作同等效果认定。",
                    value := .term traditionalMedicine }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜鼓励和支持农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施
      | VERB .conj
        -- AI 层级原文：动词短语｜鼓励和支持
        | VERB
          | VERB "鼓励"
          | CCONJ "和"
          | VERB "支持" .conj
        -- AI 层级原文：从句｜农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施
        | S
          -- AI 层级原文：名词短语｜农村集体经济组织、国家企业事业组织和街道组织
          | NOUN
            -- AI 层级原文：名词短语｜农村集体经济组织
            | NOUN
              | ADJ "农村"
              | ADJ "集体"
              | NOUN "经济"
              | NOUN "组织"
            | PUNCT "、"
            -- AI 层级原文：名词短语｜国家企业事业组织
            | NOUN .conj
              | NOUN "国家"
              | NOUN "企业"
              | NOUN "事业"
              | NOUN "组织"
            | CCONJ "和"
            -- AI 层级原文：名词短语｜街道组织
            | NOUN .conj
              | NOUN "街道"
              | NOUN "组织"
          -- AI 层级原文：动词短语｜举办各种医疗卫生设施
          | VERB
            | VERB "举办"
            -- AI 层级原文：名词短语｜各种医疗卫生设施
            | NOUN
              | DET "各种"
              -- AI 层级原文：名词短语｜医疗卫生
              | NOUN
                | NOUN "医疗"
                | NOUN "卫生"
              | NOUN "设施"
        , { description := "鼓励和支持共同作用于三类组织办设施；街道组织不径行等同于街道办事处。",
            formalization := fun node =>
              model_phrase root_field support :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, ruralCollective, stateEnterpriseOrInstitution, streetOrg, hostsFacility) =>
                    inScope.and ((ruralCollective.or (stateEnterpriseOrInstitution.or streetOrg)).and hostsFacility)
                  blocked := fun _ => .negated
                  effect := .purpose } => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜开展群众性的卫生活动
      | VERB .conj
        | VERB "开展"
        -- AI 层级原文：名词短语｜群众性的卫生活动
        | NOUN
          -- AI 层级原文：形容词短语·修饰｜群众性的
          | ADJ .adjunction
            | ADJ "群众性"
            | PART "的"
          | NOUN "卫生"
          | NOUN "活动" =>
              model_word root_field healthActivities : ObjectId := ⟨"cn.constitution.art21.healthActivities"⟩ =>
                { explanation := "国家开展的群众性卫生活动，不是前项所支持的唯一设施类型。",
                  value := .term healthActivities }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜保护人民健康
      | VERB .conj
        | VERB "保护"
        -- AI 层级原文：名词短语｜人民健康
        | NOUN
          | NOUN "人民"
          | NOUN "健康" =>
              model_word root_field publicHealth : ObjectId := ⟨"cn.constitution.art21.publicHealth"⟩ =>
                { explanation := "保护对象是人民健康；不能由此直接判定个案措施已经实现该目的。",
                  value := .term publicHealth }
      , { formalization := fun node => model_phrase root_field modality : NKind := .duty => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家发展体育事业，开展群众性的体育活动，增强人民体质。
  | S promoteSports source 21 "2"
    | NOUN "国家"
    -- AI 层级原文：动词短语｜发展体育事业，开展群众性的体育活动，增强人民体质
    | VERB
      -- AI 层级原文：动词短语｜发展体育事业
      | VERB
        | VERB "发展"
        -- AI 层级原文：名词短语｜体育事业
        | NOUN
          | NOUN "体育"
          | NOUN "事业" =>
              model_word root_field sportServices : ObjectId := ⟨"cn.constitution.art21.sportServices"⟩ =>
                { explanation := "体育事业是第二款独立的职责领域。", value := .term sportServices }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜开展群众性的体育活动
      | VERB .conj
        | VERB "开展"
        -- AI 层级原文：名词短语｜群众性的体育活动
        | NOUN
          -- AI 层级原文：形容词短语·修饰｜群众性的
          | ADJ .adjunction
            | ADJ "群众性"
            | PART "的"
          | NOUN "体育"
          | NOUN "活动" =>
              model_word root_field sportsActivities : ObjectId := ⟨"cn.constitution.art21.sportsActivities"⟩ =>
                { explanation := "群众性在本款限定体育活动，不复用上款卫生活动的对象。",
                  value := .term sportsActivities }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜增强人民体质
      | VERB .conj
        | VERB "增强"
        -- AI 层级原文：名词短语｜人民体质
        | NOUN
          | NOUN "人民"
          | NOUN "体质" =>
              model_word root_field physique : ObjectId := ⟨"cn.constitution.art21.physique"⟩ =>
                { explanation := "第三项以增强人民体质为目标，不推出具体公民的结果。",
                  value := .term physique }
      , { formalization := fun node => model_phrase root_field modality : NKind := .duty => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.HealthAndSports
