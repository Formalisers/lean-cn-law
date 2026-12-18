import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»

/-!
# 宪法第二章：言论、出版、集会、结社、游行、示威的自由

第三十五条自 1982 年宪法以来正文未改。本句以中华人民共和国公民为主语，
以「有」引出六项并列自由；六项分别进入同一项权利规则，互不替代，
也不以行使其中一项为另一项条件。条文未在本句设置许可或例外条件；
具体行使仍须核对其他法律的适用范围。

-/
namespace CnLaw.Semantics.Constitution.PoliticalFreedoms

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)

formalized_article article35
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民有言论、出版、集会、结社、游行、示威的自由。
  | S politicalFreedoms source 35 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "六项自由的共同适用主体；不把特定活动的参加者当作公民的定义。",
                value := .term citizen }
    -- AI 层级原文：动词短语｜有言论、出版、集会、结社、游行、示威的自由
    | VERB
      | VERB "有" =>
          model_word entitlementRelation : (FactStatus → FactStatus → FactStatus) :=
            (fun inScope citizen => inScope.and citizen) =>
            { explanation := "连接公民主体与六项自由，不等于已实际行使某项自由。",
              value := .term entitlementRelation }
      -- AI 层级原文：名词短语｜言论、出版、集会、结社、游行、示威的自由
      | NOUN
        -- AI 层级原文：动词短语·修饰｜言论、出版、集会、结社、游行、示威的
        | VERB .adjunction
          | NOUN "言论" =>
              model_word speech : ObjectId := ⟨"cn.constitution.art35.freedomOfSpeech"⟩ =>
                { explanation := "言论自由是六项并列自由之一；不由此判定具体表达是否受保护。"
                  value := .term speech }
          | PUNCT "、" []
          | VERB "出版" .conj =>
              model_word publication : ObjectId := ⟨"cn.constitution.art35.freedomOfPublication"⟩ =>
                { explanation := "出版自由单列，不与新闻出版管理职权的条文混同。"
                  value := .term publication }
          | PUNCT "、" []
          | VERB "集会" .conj =>
              model_word assembly : ObjectId := ⟨"cn.constitution.art35.freedomOfAssembly"⟩ =>
                { explanation := "集会自由单列；其他法律对集会游行示威的许可、时间地点限制不在本句内。"
                  value := .term assembly }
          | PUNCT "、" []
          | VERB "结社" .conj =>
              model_word association : ObjectId := ⟨"cn.constitution.art35.freedomOfAssociation"⟩ =>
                { explanation := "结社自由单列，不由此直接认定任何组织已经登记或成立。"
                  value := .term association }
          | PUNCT "、" []
          | VERB "游行" .conj =>
              model_word procession : ObjectId := ⟨"cn.constitution.art35.freedomOfProcession"⟩ =>
                { explanation := "游行自由单列，与集会、示威分别进入效果，不互相替代。"
                  value := .term procession }
          | PUNCT "、" []
          | VERB "示威" .conj =>
              model_word demonstration : ObjectId := ⟨"cn.constitution.art35.freedomOfDemonstration"⟩ =>
                { explanation := "示威自由单列，与游行、集会分别进入效果，不互相替代。"
                  value := .term demonstration }
          | PART "的" []
        | NOUN "自由" =>
            model_word freedomHead : ObjectId := ⟨"cn.constitution.art35.politicalFreedoms"⟩ =>
              { explanation := "六项并列动作共同修饰「自由」。", value := .term freedomHead }
      , { description :=
            "六项以顿号并列，共用「的」修饰中心语「自由」；六项分别写入同一权利效果，互不设定前提。",
          formalization := fun node =>
            model_phrase root_field entitlement :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) (List ObjectId) FactStatus) :=
              { applies := fun (inScope, citizen) => politicalFreedoms.entitlementRelation inScope citizen
                blocked := fun _ => .negated
                effect := [politicalFreedoms.speech, politicalFreedoms.publication,
                  politicalFreedoms.assembly, politicalFreedoms.association,
                  politicalFreedoms.procession, politicalFreedoms.demonstration] } =>
            model_phrase root_field freedomCategory : ObjectId := politicalFreedoms.freedomHead =>
            model_phrase root_field freedomFor :
              (ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun freedom inScope evidence =>
                let rule := politicalFreedoms.entitlement
                if rule.effect.contains freedom then
                  rule.activeStatus (inScope, evidence politicalFreedoms.citizen)
                else .negated) => node }
    | PUNCT "。"
