import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：发展生产力、民生与社会保障

「通过」统领发展生产力的措施；改善民生须区分发展生产的基础与其他政策安排。
2004 年单独新增社会保障第四款，不把制度层面的职责当作已成立的个案待遇。
-/
namespace CnLaw.Semantics.Constitution.EconomicDevelopment

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article14
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家通过提高劳动者的积极性和技术水平，推广先进的科学技术，完善经济管理体制和企业经营管理制度，实行各种形式的社会主义责任制，改进劳动组织，以不断提高劳动生产率和经济效益，发展社会生产力。
  | S developProductivity source 14 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "措施、目标及发展生产力的共同主体。", value := .term state }
    -- AI 层级原文：介词短语·修饰｜通过提高劳动者的积极性和技术水平，推广先进的科学技术，完善经济管理体制和企业经营管理制度，实行各种形式的社会主义责任制，改进劳动组织
    | ADP .adjunction
      | ADP "通过"
      -- AI 层级原文：动词短语｜提高劳动者的积极性和技术水平，推广先进的科学技术，完善经济管理体制和企业经营管理制度，实行各种形式的社会主义责任制，改进劳动组织
      | VERB
        -- AI 层级原文：动词短语｜提高劳动者的积极性和技术水平
        | VERB
          | VERB "提高" =>
              model_word root_field developWorkers : ObjectId := ⟨"cn.constitution.art14.developWorkers"⟩ =>
                { explanation := "措施作用于劳动者积极性和技术水平两方面。", value := .term developWorkers }
          -- AI 层级原文：名词短语｜劳动者的积极性和技术水平
          | NOUN
            -- AI 层级原文：名词短语·修饰｜劳动者的
            | NOUN .adjunction
              | NOUN "劳动者"
              | PART "的"
            -- AI 层级原文：名词短语｜积极性和技术水平
            | NOUN
              | NOUN "积极性"
              | CCONJ "和"
              -- AI 层级原文：名词短语｜技术水平
              | NOUN .conj
                | NOUN "技术"
                | NOUN "水平"
        | PUNCT "，"
        -- AI 层级原文：动词短语｜推广先进的科学技术
        | VERB .conj
          | VERB "推广" =>
              model_word root_field diffuseScience : ObjectId := ⟨"cn.constitution.art14.diffuseScience"⟩ =>
                { explanation := "推广先进科学技术是一项措施。", value := .term diffuseScience }
          -- AI 层级原文：名词短语｜先进的科学技术
          | NOUN
            -- AI 层级原文：形容词短语·修饰｜先进的
            | ADJ .adjunction
              | ADJ "先进"
              | PART "的"
            | NOUN "科学"
            | NOUN "技术"
        | PUNCT "，"
        -- AI 层级原文：动词短语｜完善经济管理体制和企业经营管理制度
        | VERB .conj
          | VERB "完善" =>
              model_word root_field improveManagement : ObjectId := ⟨"cn.constitution.art14.improveManagement"⟩ =>
                { explanation := "同时面向经济管理体制与企业经营管理制度。", value := .term improveManagement }
          -- AI 层级原文：名词短语｜经济管理体制和企业经营管理制度
          | NOUN
            -- AI 层级原文：名词短语｜经济管理体制
            | NOUN
              | NOUN "经济"
              | NOUN "管理"
              | NOUN "体制"
            | CCONJ "和"
            -- AI 层级原文：名词短语｜企业经营管理制度
            | NOUN .conj
              | NOUN "企业"
              | VERB "经营"
              | NOUN "管理"
              | NOUN "制度"
        | PUNCT "，"
        -- AI 层级原文：动词短语｜实行各种形式的社会主义责任制
        | VERB .conj
          | VERB "实行" =>
              model_word root_field useAccountability : ObjectId := ⟨"cn.constitution.art14.useAccountability"⟩ =>
                { explanation := "实行各种形式的社会主义责任制，不列封闭形式清单。",
                  value := .term useAccountability }
          -- AI 层级原文：名词短语｜各种形式的社会主义责任制
          | NOUN
            -- AI 层级原文：名词短语·修饰｜各种形式的
            | NOUN .adjunction
              | DET "各种"
              | NOUN "形式"
              | PART "的"
            -- AI 层级原文：名词短语｜社会主义责任制
            | NOUN
              | NOUN "社会主义"
              | NOUN "责任制"
        | PUNCT "，"
        -- AI 层级原文：动词短语｜改进劳动组织
        | VERB .conj
          | VERB "改进" =>
              model_word root_field improveWork : ObjectId := ⟨"cn.constitution.art14.improveWork"⟩ =>
                { explanation := "作用于劳动组织安排，不把这里的「组织」认作具体法人。",
                  value := .term improveWork }
          -- AI 层级原文：名词短语｜劳动组织
          | NOUN
            | NOUN "劳动"
            | NOUN "组织"
      , { description := "五个谓语并列，全部受「通过」统领；不是五个相互排斥的行为选项。" }
    | PUNCT "，"
    -- AI 层级原文：介词短语·修饰｜以不断提高劳动生产率和经济效益
    | ADP .adjunction
      | ADP "以"
      -- AI 层级原文：动词短语｜不断提高劳动生产率和经济效益
      | VERB
        | ADV "不断"
        | VERB "提高"
        -- AI 层级原文：名词短语｜劳动生产率和经济效益
        | NOUN
          -- AI 层级原文：名词短语｜劳动生产率
          | NOUN
            | NOUN "劳动"
            | NOUN "生产率" =>
                model_word root_field productivity : ObjectId := ⟨"cn.constitution.art14.productivity"⟩ =>
                  { explanation := "目的之一，劳动生产率与后项经济效益不等同。", value := .term productivity }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜经济效益
          | NOUN .conj
            | NOUN "经济"
            | NOUN "效益" =>
                model_word root_field economicBenefit : ObjectId := ⟨"cn.constitution.art14.economicBenefit"⟩ =>
                  { explanation := "目的之二；并列不代表一个指标同时证明两个目标。",
                    value := .term economicBenefit }
      , { description := "「以」引出前述措施的目的；在本读法中不越过下一逗号统领「发展社会生产力」。" }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜发展社会生产力
    | VERB
      | VERB "发展"
      -- AI 层级原文：名词短语｜社会生产力
      | NOUN
        | NOUN "社会"
        | NOUN "生产力" =>
            model_word root_field productiveForces : ObjectId := ⟨"cn.constitution.art14.productiveForces"⟩ =>
              { explanation := "主干所指的发展目标；与用来评价措施的生产率和效益分别记录。",
                value := .term productiveForces }
      , { description := "主读作国家发展生产力的谓语。也可把它读为与前项共用「以」的目的项；两读法均不证明目标已实现。",
          formalization := fun node => model_phrase root_field modality : NKind := .purpose => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家厉行节约，反对浪费。
  | S economize source 14 "2"
    | NOUN "国家"
    -- AI 层级原文：动词短语｜厉行节约，反对浪费
    | VERB
      -- AI 层级原文：动词短语｜厉行节约
      | VERB
        | VERB "厉行"
        | NOUN "节约" =>
            model_word root_field thrift : ObjectId := ⟨"cn.constitution.art14.thrift"⟩ =>
              { explanation := "国家厉行的政策目的；未指明具体限额或处罚。", value := .term thrift }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜反对浪费
      | VERB .conj
        | VERB "反对"
        | NOUN "浪费" =>
            model_word root_field waste : ObjectId := ⟨"cn.constitution.art14.waste"⟩ =>
              { explanation := "与节约相配合，不从反对推得任何机关享有处罚权。", value := .term waste }
      , { formalization := fun node => model_phrase root_field modality : NKind := .purpose => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家合理安排积累和消费，兼顾国家、集体和个人的利益，在发展生产的基础上，逐步改善人民的物质生活和文化生活。
  | S improveLiving source 14 "3"
    | NOUN "国家"
    -- AI 层级原文：动词短语｜合理安排积累和消费，兼顾国家、集体和个人的利益，在发展生产的基础上，逐步改善人民的物质生活和文化生活
    | VERB
      -- AI 层级原文：动词短语｜合理安排积累和消费
      | VERB
        | ADV "合理"
        | VERB "安排"
        -- AI 层级原文：名词短语｜积累和消费
        | NOUN
          | NOUN "积累" =>
              model_word root_field accumulation : ObjectId := ⟨"cn.constitution.art14.accumulation"⟩ =>
                { explanation := "安排的一个对象，与消费并列，不预定配比。", value := .term accumulation }
          | CCONJ "和"
          | NOUN "消费" .conj =>
              model_word root_field consumption : ObjectId := ⟨"cn.constitution.art14.consumption"⟩ =>
                { explanation := "安排的另一个对象。", value := .term consumption }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜兼顾国家、集体和个人的利益
      | VERB .conj
        | VERB "兼顾"
        -- AI 层级原文：名词短语｜国家、集体和个人的利益
        | NOUN
          -- AI 层级原文：名词短语·修饰｜国家、集体和个人的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜国家、集体和个人
            | NOUN
              | NOUN "国家"
              | PUNCT "、"
              | NOUN "集体" .conj
              | CCONJ "和"
              | NOUN "个人" .conj
            | PART "的"
          | NOUN "利益"
        , { description := "三类利益都纳入兼顾，不得仅凭并列顺序推出优先级。" }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜在发展生产的基础上，逐步改善人民的物质生活和文化生活
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜在发展生产的基础上
        | ADP .adjunction
          | ADP "在"
          -- AI 层级原文：名词短语｜发展生产的基础
          | NOUN
            -- AI 层级原文：动词短语·修饰｜发展生产的
            | VERB .adjunction
              | VERB "发展"
              | NOUN "生产"
              | PART "的"
            | NOUN "基础"
          | ADP "上"
        | PUNCT "，"
        | ADV "逐步"
        | VERB "改善"
        -- AI 层级原文：名词短语｜人民的物质生活和文化生活
        | NOUN
          -- AI 层级原文：名词短语·修饰｜人民的
          | NOUN .adjunction
            | NOUN "人民"
            | PART "的"
          -- AI 层级原文：名词短语｜物质生活和文化生活
          | NOUN
            -- AI 层级原文：名词短语｜物质生活
            | NOUN
              | ADJ "物质"
              | NOUN "生活"
            | CCONJ "和"
            -- AI 层级原文：名词短语｜文化生活
            | NOUN .conj
              | ADJ "文化"
              | NOUN "生活"
        , { description := "发展生产是改善两类生活的基础；不作为安排积累消费或兼顾利益的前置条件。",
            formalization := fun node =>
              model_phrase root_field improvement :
                (FactStatus × FactStatus × FactStatus → FactStatus × FactStatus) :=
                (fun (productionBasis, material, cultural) =>
                  (productionBasis.and material, productionBasis.and cultural)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家建立健全同经济发展水平相适应的社会保障制度。
  | S establishSocialSecurity source 14 "4" retained_from .amended2004
    | NOUN "国家"
    -- AI 层级原文：动词短语｜建立健全同经济发展水平相适应的社会保障制度
    | VERB
      | VERB "建立"
      | VERB "健全"
      -- AI 层级原文：名词短语｜同经济发展水平相适应的社会保障制度
      | NOUN
        -- AI 层级原文：动词短语·修饰｜同经济发展水平相适应的
        | VERB .adjunction
          -- AI 层级原文：介词短语·修饰｜同经济发展水平
          | ADP .adjunction
            | ADP "同"
            -- AI 层级原文：名词短语｜经济发展水平
            | NOUN
              | NOUN "经济"
              | VERB "发展"
              | NOUN "水平"
          | ADV "相"
          | VERB "适应"
          | PART "的"
        -- AI 层级原文：名词短语｜社会保障制度
        | NOUN
          | NOUN "社会"
          | NOUN "保障"
          | NOUN "制度"
      , { description := "适应经济发展水平是制度所应达到的标准，不是国家职责产生的前提；未指定待遇或个人资格。",
          formalization := fun node =>
            model_phrase root_field duty :
              (CnLaw.RulePair.Rule FactStatus NKind FactStatus) :=
              { applies := id, blocked := fun _ => .negated, effect := .duty } =>
            model_phrase root_field suitability : (FactStatus → FactStatus → FactStatus) :=
              FactStatus.and => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EconomicDevelopment
