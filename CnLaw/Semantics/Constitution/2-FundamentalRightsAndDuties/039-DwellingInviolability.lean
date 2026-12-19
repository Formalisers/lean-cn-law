import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

/-!
# 宪法第二章：住宅不受侵犯

两句均属于第三十九条第一款。住宅与公民的联系不以已证所有权为前提。
第二句共用住宅对象，但两处「非法」分别限定搜查和侵入；一项的行为或
违法证据不替代另一项，也不能移用于另一住宅或事件。
-/
namespace CnLaw.Semantics.Constitution.DwellingInviolability

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.CitizenshipAndRights

formalized_article article39
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民的住宅不受侵犯。
  | S dwellingInviolable source 39 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民的住宅
    | NOUN
      -- AI 层级原文：名词短语·修饰｜中华人民共和国公民的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜中华人民共和国公民
        | NOUN
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word citizenship :
                  (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                  defineCitizenship.model.expected.recognition =>
                  { explanation := "公民身份沿用第三十三条，不等同于房屋所有权。",
                    value := .term citizenship }
        | PART "的" []
      | NOUN "住宅" export_term dwellingTerm =>
          model_word dwelling : ObjectId := ⟨"cn.constitution.art39.dwelling"⟩ =>
            { explanation := "公民生活居住的住宅；是否属于同一公民的住宅须另以事实核实。",
              value := .term dwelling }
    -- AI 层级原文：动词短语｜不受侵犯
    | VERB
      | ADV "不" =>
          model_word negation : (FactStatus → FactStatus) := FactStatus.not =>
            { explanation := "否定住宅遭受侵犯；缺少侵犯证据不等于已证明未受侵犯。", value := .term negation }
      | AUX "受" =>
          model_word affects : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
            PropertyAttribution.mk =>
            { explanation := "住宅是受到侵犯的对象，不是施加侵犯的主体。", value := .term affects }
      | VERB "侵犯" =>
          model_word infringement : ObjectId := ⟨"cn.constitution.art39.infringement"⟩ =>
            { explanation := "指对住宅的侵犯行为，不是整句所确认的权利。", value := .term infringement }
      , { formalization := fun node =>
            model_phrase root_field rightModality : NKind := .right =>
            model_phrase root_field protectedAgainst : (PropertyAttribution ObjectId ObjectId) :=
              (dwellingInviolable.affects dwellingInviolable.dwelling dwellingInviolable.infringement) =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × (FactStatus × FactStatus × FactStatus) × FactStatus)
                (NKind × ObjectId) FactStatus) :=
              { applies := fun (scope, identity, residence) =>
                  let citizenship := dwellingInviolable.citizenship
                  scope.and ((citizenship.activeStatus identity).and residence)
                blocked := fun _ => .negated
                effect := (rightModality, protectedAgainst.subject) } =>
            model_phrase infringementAbsentOn :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun residence evidence => dwellingInviolable.negation
                (evidence residence protectedAgainst.subject protectedAgainst.property)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜禁止非法搜查或者非法侵入公民的住宅。
  | S prohibitDwellingIntrusions source 39 "1"
    | VERB "禁止" =>
        model_word banModality : NKind := .prohibition =>
          { explanation := "禁止两项非法行为，不据此认定刑事处分或授予搜查权。",
            value := .term banModality }
    -- AI 层级原文：动词短语｜非法搜查或者非法侵入公民的住宅
    | VERB
      -- AI 层级原文：动词短语｜非法搜查或者非法侵入
      | VERB
        -- AI 层级原文：动词短语｜非法搜查
        | VERB
          | ADV "非法" .advmod =>
              model_word unlawfulSearch : ObjectId := ⟨"cn.constitution.art39.unlawfulDwellingSearch"⟩ =>
                { explanation := "只核本次住宅搜查是否合法。", value := .term unlawfulSearch }
          | VERB "搜查" =>
              model_word search : ObjectId := ⟨"cn.constitution.art39.searchDwelling"⟩ =>
                { explanation := "对象为住宅；不能拿第三十七条的身体搜查事实替代。",
                  value := .term search }
        | CCONJ "或者" =>
            model_word either : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
              { explanation := "任一分支达到自己的前提即适用，两项可同时发生。",
                value := .term either }
        -- AI 层级原文：动词短语｜非法侵入
        | VERB .conj
          | ADV "非法" .advmod =>
              model_word unlawfulEntry : ObjectId := ⟨"cn.constitution.art39.unlawfulDwellingEntry"⟩ =>
                { explanation := "只核本次住宅侵入是否合法。", value := .term unlawfulEntry }
          | VERB "侵入" =>
              model_word entry : ObjectId := ⟨"cn.constitution.art39.enterDwelling"⟩ =>
                { explanation := "侵入单独判断，不以同时发生搜查为条件。", value := .term entry }
      -- AI 层级原文：名词短语｜公民的住宅
      | NOUN
        -- AI 层级原文：名词短语·修饰｜公民的
        | NOUN .adjunction
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word root_field targetCitizen :
                  (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                  defineCitizenship.model.expected.recognition =>
                  { explanation := "所核身份是住宅关联的公民，不是实施搜查或侵入的人。",
                    value := .term targetCitizen }
          | PART "的" []
        | NOUN "住宅" =>
            use_term dwellingInviolable.dwellingTerm =>
              model_word targetDwelling : ObjectId := dwellingInviolable.dwelling =>
                { explanation := "复用第一句受保护的住宅，为两项行为的共同对象。",
                  value := .term targetDwelling }
      , { description := "每次搜查或侵入须核同一住宅及该动作各自的非法证据。",
          formalization := fun node =>
            model_phrase root_field prohibition :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × (ObjectId → FactStatus) × (ObjectId → FactStatus))
                (NKind × ObjectId) FactStatus) :=
              { applies := fun (scope, citizen, residence, acts, unlawful) =>
                  let search := (acts prohibitDwellingIntrusions.search).and
                    (unlawful prohibitDwellingIntrusions.unlawfulSearch)
                  let entry := (acts prohibitDwellingIntrusions.entry).and
                    (unlawful prohibitDwellingIntrusions.unlawfulEntry)
                  scope.and (citizen.and (residence.and (prohibitDwellingIntrusions.either search entry)))
                blocked := fun _ => .negated
                effect := (prohibitDwellingIntrusions.banModality, prohibitDwellingIntrusions.targetDwelling) } =>
            model_phrase prohibitAt :
              ((Time : Type) → Time → ObjectId → ObjectId → ObjectId → FactStatus →
                (ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → OrgId → ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun _ instant event resident dwelling scope classify nationality isDwellingOf acted unlawful =>
                let citizenship := prohibitDwellingIntrusions.targetCitizen
                let citizen := citizenship.activeStatus (scope, classify resident defineCitizenship.person,
                  nationality instant resident defineCitizenship.nationalityState
                    defineCitizenship.hasNationality defineCitizenship.nationality)
                prohibition.activeStatus (scope, citizen,
                  isDwellingOf instant resident dwelling prohibitDwellingIntrusions.targetDwelling,
                  acted instant event dwelling, unlawful instant event dwelling)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.DwellingInviolability
