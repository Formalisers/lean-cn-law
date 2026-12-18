import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：精神文明建设与公德教育

区分建设的两组途径与第二款倡导、教育、反对思想的国家职责。
2018 年只在第二款句内增加核心价值观的倡导；不把政策表述转成对个人的禁令或处罚。
-/
namespace CnLaw.Semantics.Constitution.CivicEducation

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Generated.Constitution.RetainedParagraphs

formalized_article article24
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家通过普及理想教育、道德教育、文化教育、纪律和法制教育，通过在城乡不同范围的群众中制定和执行各种守则、公约，加强社会主义精神文明的建设。
  | S buildCivicCulture source 24 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "两组建设途径共用主体，不由本款给某团体设立制定罚则的权限。",
            value := .term state }
    -- AI 层级原文：介词短语·修饰｜通过普及理想教育、道德教育、文化教育、纪律和法制教育
    | ADP .adjunction
      | ADP "通过"
      -- AI 层级原文：动词短语｜普及理想教育、道德教育、文化教育、纪律和法制教育
      | VERB
        | VERB "普及"
        -- AI 层级原文：名词短语｜理想教育、道德教育、文化教育、纪律和法制教育
        | NOUN
          -- AI 层级原文：名词短语｜理想教育
          | NOUN
            | NOUN "理想"
            | NOUN "教育"
          | PUNCT "、"
          -- AI 层级原文：名词短语｜道德教育
          | NOUN .conj
            | NOUN "道德"
            | NOUN "教育"
          | PUNCT "、"
          -- AI 层级原文：名词短语｜文化教育
          | NOUN .conj
            | NOUN "文化"
            | NOUN "教育"
          | PUNCT "、"
          -- AI 层级原文：名词短语｜纪律和法制教育
          | NOUN .conj
            -- AI 层级原文：名词短语·修饰｜纪律和法制
            | NOUN .adjunction
              | NOUN "纪律"
              | CCONJ "和"
              | NOUN "法制" .conj
            | NOUN "教育"
    | PUNCT "，"
    -- AI 层级原文：介词短语·修饰｜通过在城乡不同范围的群众中制定和执行各种守则、公约
    | ADP .adjunction
      | ADP "通过"
      -- AI 层级原文：动词短语｜在城乡不同范围的群众中制定和执行各种守则、公约
      | VERB
        -- AI 层级原文：介词短语·修饰｜在城乡不同范围的群众中
        | ADP .adjunction
          | ADP "在"
          -- AI 层级原文：名词短语｜城乡不同范围的群众
          | NOUN
            -- AI 层级原文：名词短语·修饰｜城乡不同范围的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜城乡不同范围
              | NOUN
                | NOUN "城乡"
                | ADJ "不同"
                | NOUN "范围"
              | PART "的"
            | NOUN "群众"
          | ADP "中"
        -- AI 层级原文：动词短语｜制定和执行
        | VERB
          | VERB "制定"
          | CCONJ "和"
          | VERB "执行" .conj
        -- AI 层级原文：名词短语｜各种守则、公约
        | NOUN
          | DET "各种"
          | NOUN "守则"
          | PUNCT "、"
          | NOUN "公约" .conj
      , { description := "城乡群众只限定本组途径。此处查询制定、执行中任一项是否命中，不证明两项均已完成。",
          formalization := fun node =>
            model_phrase root_field communityMeasures :
              (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (communityContext, enact, implement, codeOrConvention) =>
                communityContext.and ((enact.or implement).and codeOrConvention)) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜加强社会主义精神文明的建设
    | VERB
      | VERB "加强"
      -- AI 层级原文：名词短语｜社会主义精神文明的建设
      | NOUN
        -- AI 层级原文：名词短语·修饰｜社会主义精神文明的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜社会主义精神文明
          | NOUN
            | NOUN "社会主义"
            | NOUN "精神"
            | NOUN "文明"
          | PART "的"
        | NOUN "建设"
      , { formalization := fun node => model_phrase root_field modality : NKind := .duty => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德，在人民中进行爱国主义、集体主义和国际主义、共产主义的教育，进行辩证唯物主义和历史唯物主义的教育，反对资本主义的、封建主义的和其他的腐朽思想。
  | S civicAdvocacy source
      (open civicAdvocacy in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 24 2 0
            return {
              source := source
              methods := [.literal]
              conclusion := "国家提倡公德、开展教育并反对腐朽思想；2018 年在同一句增列核心价值观的倡导。"
              scopeNote := "各项均是国家政策职责，反对某种思想的表述不直接设定个人禁令或制裁。"
            },
         fun _ tree => do
            let state ← (stateAtNode tree).join
            let values ← coreValuesAtNode tree
            let opposition ← (oppositionAtNode tree).join
            return (state, values, opposition)⟩)
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "本句中的倡导、教育与反对等均为国家政策层面的事项。",
            value := .term state }
    -- AI 层级原文：动词短语｜提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德，在人民中进行爱国主义、集体主义和国际主义、共产主义的教育，进行辩证唯物主义和历史唯物主义的教育，反对资本主义的、封建主义的和其他的腐朽思想
    | VERB
      | ([node_version retained_from .enacted1982 through .amended2004 absent,
          node_version retained_from .amended2018 =>
            -- AI 层级原文：动词短语｜倡导社会主义核心价值观，
            (| VERB
              | VERB "倡导"
              -- AI 层级原文：名词短语｜社会主义核心价值观
              | NOUN
                | NOUN "社会主义"
                | ADJ "核心"
                | NOUN "价值观" =>
                    model_word coreValues : ObjectId := ⟨"cn.constitution.art24.coreValues"⟩
                      at_slot ⟨`coreValues, .nominal⟩ =>
                        { explanation := "2018 年增加的倡导对象，不是对之前各版的回填。",
                          value := .term coreValues }
              | PUNCT "，")])
      -- AI 层级原文：动词短语｜提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德
      | VERB
        | VERB "提倡"
        -- AI 层级原文：名词短语｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德
        | NOUN
          -- AI 层级原文：动词短语·修饰｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜爱祖国
            | VERB
              | VERB "爱"
              | NOUN "祖国"
            | PUNCT "、"
            -- AI 层级原文：动词短语｜爱人民
            | VERB .conj
              | VERB "爱"
              | NOUN "人民"
            | PUNCT "、"
            -- AI 层级原文：动词短语｜爱劳动
            | VERB .conj
              | VERB "爱"
              | NOUN "劳动"
            | PUNCT "、"
            -- AI 层级原文：动词短语｜爱科学
            | VERB .conj
              | VERB "爱"
              | NOUN "科学"
            | PUNCT "、"
            -- AI 层级原文：动词短语｜爱社会主义
            | VERB .conj
              | VERB "爱"
              | NOUN "社会主义"
            | PART "的"
          | NOUN "公德"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜在人民中进行爱国主义、集体主义和国际主义、共产主义的教育
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜在人民中
        | ADP .adjunction
          | ADP "在"
          | NOUN "人民"
          | ADP "中"
        | VERB "进行"
        -- AI 层级原文：名词短语｜爱国主义、集体主义和国际主义、共产主义的教育
        | NOUN
          -- AI 层级原文：名词短语·修饰｜爱国主义、集体主义和国际主义、共产主义的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜爱国主义、集体主义和国际主义、共产主义
            | NOUN
              | NOUN "爱国主义"
              | PUNCT "、"
              -- AI 层级原文：名词短语｜集体主义和国际主义
              | NOUN .conj
                | NOUN "集体主义"
                | CCONJ "和"
                | NOUN "国际主义" .conj
              | PUNCT "、"
              | NOUN "共产主义" .conj
            | PART "的"
          | NOUN "教育"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜进行辩证唯物主义和历史唯物主义的教育
      | VERB .conj
        | VERB "进行"
        -- AI 层级原文：名词短语｜辩证唯物主义和历史唯物主义的教育
        | NOUN
          -- AI 层级原文：名词短语·修饰｜辩证唯物主义和历史唯物主义的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜辩证唯物主义和历史唯物主义
            | NOUN
              -- AI 层级原文：名词短语｜辩证唯物主义
              | NOUN
                | ADJ "辩证"
                | NOUN "唯物主义"
              | CCONJ "和"
              -- AI 层级原文：名词短语｜历史唯物主义
              | NOUN .conj
                | NOUN "历史"
                | NOUN "唯物主义"
            | PART "的"
          | NOUN "教育"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜反对资本主义的、封建主义的和其他的腐朽思想
      | VERB .conj
        | VERB "反对" =>
            model_word opposition : NKind := .purpose at_slot ⟨`opposition, .predicate⟩ =>
              { explanation := "政策性反对不等于具体禁止某个人做某事，也不产生处罚依据。",
                value := .term opposition }
        -- AI 层级原文：名词短语｜资本主义的、封建主义的和其他的腐朽思想
        | NOUN
          -- AI 层级原文：名词短语·修饰｜资本主义的、封建主义的和其他的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜资本主义的
            | NOUN
              | NOUN "资本主义"
              | PART "的"
            | PUNCT "、"
            -- AI 层级原文：名词短语｜封建主义的
            | NOUN .conj
              | NOUN "封建主义"
              | PART "的"
            | CCONJ "和"
            -- AI 层级原文：名词短语｜其他的
            | NOUN .conj
              | ADJ "其他"
              | PART "的"
          | ADJ "腐朽"
          | NOUN "思想"
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CivicEducation
