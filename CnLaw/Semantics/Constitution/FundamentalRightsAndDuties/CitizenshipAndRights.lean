import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法第二章：公民身份、平等和人权

国籍证据、公民身份的适用、公民平等和国家人权职责分别记录。
2004 年新增第三款，原权利义务句顺移而未改，不把人权职责限制为公民专属。
-/
namespace CnLaw.Semantics.Constitution.CitizenshipAndRights

open CnLaw CnLaw.Syntax CnLaw.Organization
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article33
  retained_from .enacted1982
  locate_sources CnLaw.Generated.Constitution.RetainedParagraphs.uniqueSentenceSource?
  where
  -- AI 层级原文：句子｜凡具有中华人民共和国国籍的人都是中华人民共和国公民。
  | S defineCitizenship source 33 "1"
    -- AI 层级原文：名词短语｜凡具有中华人民共和国国籍的人
    | NOUN
      | ADV "凡"
      -- AI 层级原文：动词短语·修饰｜具有中华人民共和国国籍的
      | VERB .adjunction
        | VERB "具有"
        -- AI 层级原文：名词短语｜中华人民共和国国籍
        | NOUN
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
          | NOUN "国籍"
        | PART "的"
      | NOUN "人"
    -- AI 层级原文：动词短语｜都是中华人民共和国公民
    | VERB
      | ADV "都"
      | AUX "是"
      -- AI 层级原文：名词短语｜中华人民共和国公民
      | NOUN
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
        | NOUN "公民"
      , { description := "国籍已证成即可依本定义确认公民身份；缺乏国籍资料不证明没有国籍，也不由本句确定取得或丧失程序。",
          formalization := fun node =>
            model_phrase root_field recognition :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, isPerson, hasNationality) => inScope.and (isPerson.and hasNationality)
                blocked := fun _ => .negated
                effect := .definition } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜中华人民共和国公民在法律面前一律平等。
  | S equalBeforeLaw source 33 "2"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
      | NOUN "公民"
    -- AI 层级原文：形容词短语｜在法律面前一律平等
    | ADJ
      -- AI 层级原文：介词短语·修饰｜在法律面前
      | ADP .adjunction
        | ADP "在"
        -- AI 层级原文：名词短语｜法律面前
        | NOUN
          | NOUN "法律"
          | NOUN "面前"
      | ADV "一律"
      | ADJ "平等"
      , { description := "确认公民在法律面前的平等保障，不从形式分类反推具体待遇已经相同。",
          formalization := fun node =>
            model_phrase root_field equality :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, citizen) => inScope.and citizen
                blocked := fun _ => .negated
                effect := .right } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家尊重和保障人权。
  | S respectHumanRights source 33 "3" retained_from .amended2004
    | NOUN "国家"
    -- AI 层级原文：动词短语｜尊重和保障人权
    | VERB
      -- AI 层级原文：动词短语｜尊重和保障
      | VERB
        | VERB "尊重"
        | CCONJ "和"
        | VERB "保障" .conj
      | NOUN "人权"
      , { description := "国家同时负有尊重、保障职责；本款主语与对象不含国籍条件，也不直接列举个案救济。",
          formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, humanRight, respect, protect) =>
                  inScope.and (humanRight.and (respect.or protect))
                blocked := fun _ => .negated
                effect := .duty } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜任何公民享有宪法和法律规定的权利，同时必须履行宪法和法律规定的义务。
  | S rightsAndDuties source 33 "3"
    -- AI 层级原文：名词短语｜任何公民
    | NOUN
      | DET "任何"
      | NOUN "公民"
    -- AI 层级原文：动词短语｜享有宪法和法律规定的权利，同时必须履行宪法和法律规定的义务
    | VERB
      -- AI 层级原文：动词短语｜享有宪法和法律规定的权利
      | VERB
        | VERB "享有"
        -- AI 层级原文：名词短语｜宪法和法律规定的权利
        | NOUN
          -- AI 层级原文：动词短语·修饰｜宪法和法律规定的
          | VERB .adjunction
            -- AI 层级原文：名词短语｜宪法和法律
            | NOUN
              | NOUN "宪法"
              | CCONJ "和"
              | NOUN "法律" .conj
            | VERB "规定"
            | PART "的"
          | NOUN "权利"
        , { formalization := fun node =>
              model_phrase root_field right :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, citizen, sourcedRight) => inScope.and (citizen.and sourcedRight)
                  blocked := fun _ => .negated
                  effect := .right } => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜同时必须履行宪法和法律规定的义务
      | VERB .conj
        | ADV "同时"
        | AUX "必须"
        | VERB "履行"
        -- AI 层级原文：名词短语｜宪法和法律规定的义务
        | NOUN
          -- AI 层级原文：动词短语·修饰｜宪法和法律规定的
          | VERB .adjunction
            -- AI 层级原文：名词短语｜宪法和法律
            | NOUN
              | NOUN "宪法"
              | CCONJ "和"
              | NOUN "法律" .conj
            | VERB "规定"
            | PART "的"
          | NOUN "义务"
        , { description := "「同时」连接同一主体的两类规范，不把先履行义务设为享有权利的条件。",
            formalization := fun node =>
              model_phrase root_field duty :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, citizen, sourcedDuty) => inScope.and (citizen.and sourcedDuty)
                  blocked := fun _ => .negated
                  effect := .duty } => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CitizenshipAndRights
