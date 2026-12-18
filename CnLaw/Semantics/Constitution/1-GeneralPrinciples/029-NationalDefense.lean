import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

/-!
# 宪法总纲：武装力量的归属、任务与国家职责

归属原则、第一款的任务列举、第二款的建设职责分别表达。
本条的任务和职责不直接赋予某个机关具体命令权，也不确认某项执行行动。
-/
namespace CnLaw.Semantics.Constitution.NationalDefense

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature popularSovereignty)
open CnLaw.Semantics.Constitution.RuleOfLaw

formalized_article article29
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国的武装力量属于人民。
  | S armedForcesBelong source 29 "1"
    -- AI 层级原文：名词短语｜中华人民共和国的武装力量
    | NOUN
      -- AI 层级原文：名词短语·修饰｜中华人民共和国的
      | NOUN .adjunction
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm =>
              model_word root_field state : OrgId := stateNature.subject.id =>
                { explanation := "复用第一条的国家组织身份。", value := .term state }
        | PART "的"
      -- AI 层级原文：名词短语｜武装力量
      | NOUN
        | ADJ "武装"
        | NOUN "力量" =>
            model_word root_field forces : ObjectId := complianceDuty.armedForces =>
              { explanation := "本款所指武装力量整体，不能由类别名称推出具体机关或指挥关系。",
                value := .term forces }
        , { formalization := fun node => use_term complianceDuty.armedForcesTerm => node }
    -- AI 层级原文：动词短语｜属于人民
    | VERB
      | VERB "属于"
      | NOUN "人民" =>
          use_term popularSovereignty.peopleTerm =>
            model_word holder : ObjectId := popularSovereignty.holder =>
              { explanation := "以人民为整体确认制度归属，不是个人对特定资产的私有权。",
                value := .term holder }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .purpose =>
            model_phrase root_field belonging : (ObjectId × ObjectId) :=
              (armedForcesBelong.forces, armedForcesBelong.holder) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜它的任务是巩固国防，抵抗侵略，保卫祖国，保卫人民的和平劳动，参加国家建设事业，努力为人民服务。
  | S constitutionalMissions source 29 "1"
    -- AI 层级原文：名词短语｜它的任务
    | NOUN
      -- AI 层级原文：名词短语·修饰｜它的
      | NOUN .adjunction
        | PRON "它" =>
            model_word root_field forces : ObjectId := armedForcesBelong.forces =>
              { explanation := "直接回指同款上一句的武装力量，不回指人民或国家机关。",
                value := .term forces }
        | PART "的"
      | NOUN "任务"
    | AUX "是"
    -- AI 层级原文：动词短语｜巩固国防，抵抗侵略，保卫祖国，保卫人民的和平劳动，参加国家建设事业，努力为人民服务
    | VERB
      -- AI 层级原文：动词短语｜巩固国防
      | VERB
        | VERB "巩固"
        | NOUN "国防" =>
            model_word consolidate : ObjectId := ⟨"cn.constitution.art29.consolidateDefense"⟩ =>
              { explanation := "按条文记录任务种类，不规定操作方案。", value := .term consolidate }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜抵抗侵略
      | VERB .conj
        | VERB "抵抗"
        | NOUN "侵略" =>
            model_word resist : ObjectId := ⟨"cn.constitution.art29.resistAggression"⟩ =>
              { explanation := "按条文记录防御性任务，不确认个案发生或谁能行动。",
                value := .term resist }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜保卫祖国
      | VERB .conj
        | VERB "保卫"
        | NOUN "祖国" =>
            model_word homeland : ObjectId := ⟨"cn.constitution.art29.protectHomeland"⟩ =>
              { explanation := "祖国是这一项的保护对象。", value := .term homeland }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜保卫人民的和平劳动
      | VERB .conj
        | VERB "保卫"
        -- AI 层级原文：名词短语｜人民的和平劳动
        | NOUN
          -- AI 层级原文：名词短语·修饰｜人民的
          | NOUN .adjunction
            | NOUN "人民" =>
                use_term popularSovereignty.peopleTerm => ClauseTree.writtenToken .NOUN spelling
            | PART "的"
          | ADJ "和平"
          | NOUN "劳动" =>
              model_word peacefulLabor : ObjectId := ⟨"cn.constitution.art29.peacefulLabor"⟩ =>
                { explanation := "此项明确保护人民的和平劳动，与前一项对象不同。",
                  value := .term peacefulLabor }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜参加国家建设事业
      | VERB .conj
        | VERB "参加"
        -- AI 层级原文：名词短语｜国家建设事业
        | NOUN
          | NOUN "国家"
          | NOUN "建设"
          | NOUN "事业" =>
              model_word nationBuilding : ObjectId := ⟨"cn.constitution.art29.nationBuilding"⟩ =>
                { explanation := "另列参加国家建设的任务，不是具体项目的授权。",
                  value := .term nationBuilding }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜努力为人民服务
      | VERB .conj
        | ADV "努力"
        -- AI 层级原文：介词短语·修饰｜为人民
        | ADP .adjunction
          | ADP "为"
          | NOUN "人民" =>
              use_term popularSovereignty.peopleTerm => ClauseTree.writtenToken .NOUN spelling
        | VERB "服务" =>
            model_word publicService : ObjectId := ⟨"cn.constitution.art29.publicService"⟩ =>
              { explanation := "另列为人民服务；「努力」只限定这一项。",
                value := .term publicService }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .purpose =>
            model_phrase root_field missionsFor : (ObjectId → List (NKind × ObjectId)) :=
              (fun candidate => if candidate == constitutionalMissions.forces then
                [constitutionalMissions.consolidate, constitutionalMissions.resist, constitutionalMissions.homeland,
                 constitutionalMissions.peacefulLabor, constitutionalMissions.nationBuilding,
                 constitutionalMissions.publicService].map (fun duty => (.purpose, duty)) else []) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家加强武装力量的革命化、现代化、正规化的建设，增强国防力量。
  | S buildDefenseInstitutions source 29 "2"
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "加强建设和增强国防力量的国家职责。", value := .term state }
    -- AI 层级原文：动词短语｜加强武装力量的革命化、现代化、正规化的建设，增强国防力量
    | VERB
      -- AI 层级原文：动词短语｜加强武装力量的革命化、现代化、正规化的建设
      | VERB
        | VERB "加强"
        -- AI 层级原文：名词短语｜武装力量的革命化、现代化、正规化的建设
        | NOUN
          -- AI 层级原文：名词短语·修饰｜武装力量的革命化、现代化、正规化的
          | NOUN .adjunction
            -- AI 层级原文：名词短语·修饰｜武装力量的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜武装力量
              | NOUN
                | ADJ "武装"
                | NOUN "力量" =>
                    model_word root_field forces : ObjectId := armedForcesBelong.forces =>
                      { explanation := "复用第一款的对象；此处职责主体仍是国家。",
                        value := .term forces }
                , { formalization := fun node => use_term complianceDuty.armedForcesTerm => node }
              | PART "的"
            -- AI 层级原文：名词短语｜革命化、现代化、正规化
            | NOUN
              | NOUN "革命化" =>
                  model_word revolutionary : ObjectId := ⟨"cn.constitution.art29.revolutionary"⟩ =>
                    { explanation := "建设方向之一。", value := .term revolutionary }
              | PUNCT "、"
              | NOUN "现代化" .conj =>
                  model_word modernized : ObjectId := ⟨"cn.constitution.art29.modernized"⟩ =>
                    { explanation := "独立列举的现代化方向。", value := .term modernized }
              | PUNCT "、"
              | NOUN "正规化" .conj =>
                  model_word regularized : ObjectId := ⟨"cn.constitution.art29.regularized"⟩ =>
                    { explanation := "独立列举的正规化方向。", value := .term regularized }
            | PART "的"
          | NOUN "建设"
        , { description := "三个方向共同限定建设，不能由方向名称推出具体措施。" }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜增强国防力量
      | VERB .conj
        | VERB "增强"
        -- AI 层级原文：名词短语｜国防力量
        | NOUN export_term defenseCapacityTerm
          | NOUN "国防"
          | NOUN "力量" =>
              model_word defenseCapacity : ObjectId := ⟨"cn.constitution.art29.defenseCapacity"⟩ =>
                { explanation := "第二项职责的国防力量，不和武装力量概念混同。", value := .term defenseCapacity }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field buildFor : (OrgId → List (ObjectId × ObjectId) × Option ObjectId) :=
              (fun actor => if actor == buildDefenseInstitutions.state then
                ([(armedForcesBelong.forces, buildDefenseInstitutions.revolutionary),
                  (armedForcesBelong.forces, buildDefenseInstitutions.modernized),
                  (armedForcesBelong.forces, buildDefenseInstitutions.regularized)],
                  some buildDefenseInstitutions.defenseCapacity) else ([], none)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NationalDefense
