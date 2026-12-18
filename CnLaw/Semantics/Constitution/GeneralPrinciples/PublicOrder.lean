import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：维护社会秩序

1999 年修改句中第一组行为类别，不把旧版类别当成新版犯罪的别名。
本条表达国家职责和规范分工，不认定具体违法犯罪、处罚种类或执行权限。
-/
namespace CnLaw.Semantics.Constitution.PublicOrder

open CnLaw CnLaw.Syntax CnLaw.Organization
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Generated.Constitution.RetainedParagraphs

formalized_article article28
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家维护社会秩序，镇压叛国和其他反革命的活动，制裁危害社会治安、破坏社会主义经济和其他犯罪的活动，惩办和改造犯罪分子。
  | S maintainPublicOrder source
      (open maintainPublicOrder in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 28 1 0
            return {
              source := source
              methods := [.literal]
              conclusion := "国家维护社会秩序，区分当版列明的行为类别和已认定犯罪主体的处理。"
              scopeNote := "1999 年改变第一项分类，本条不能据名称直接确定个案罪责或执法权限。"
            },
         fun _ tree => do
            let state ← (stateAtNode tree).join
            let security ← (securityAtNode tree).join
            let modern ← modernClassAtNode tree
            let sanctions ← (sanctionsAtNode tree).join
            let subjects ← (subjectsAtNode tree).join
            return (state, security modern.isSome, sanctions, subjects)⟩)
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "本条职责的国家主体，不推出某个机构拥有具体执法措施。",
            value := .term state }
    -- AI 层级原文：动词短语｜维护社会秩序，镇压叛国和其他反革命的活动，制裁危害社会治安、破坏社会主义经济和其他犯罪的活动，惩办和改造犯罪分子
    | VERB
      -- AI 层级原文：动词短语｜维护社会秩序
      | VERB
        | VERB "维护"
        -- AI 层级原文：名词短语｜社会秩序
        | NOUN
          | NOUN "社会"
          | NOUN "秩序"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜镇压叛国和其他反革命的活动
      | VERB .conj
        | VERB "镇压" =>
            model_word security :
              (Bool → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun usesModern (inScope, treason, oldClass, harmsSecurity, crime) =>
                let alternative := if usesModern then harmsSecurity.and crime else oldClass
                inScope.and (treason.or alternative))
              at_slot ⟨`security, .predicate⟩ =>
                { explanation := "查询本组的法定分类范围，不由此推断任何具体处置权或处置手段。",
                  value := .term security }
        -- AI 层级原文：名词短语｜叛国和其他反革命的活动
        | NOUN
          | VERB "叛国"
          | CCONJ "和"
          -- AI 层级原文：名词短语｜其他反革命的活动
          | NOUN .conj
            | ADJ "其他"
            | ([node_version retained_from .enacted1982 through .amended1993 =>
                  -- AI 层级原文：名词短语｜反革命的
                  (| NOUN
                    | NOUN "反革命"
                    | PART "的"),
                node_version retained_from .amended1999 =>
                  -- AI 层级原文：名词短语｜危害国家安全的犯罪
                  (| NOUN
                    -- AI 层级原文：动词短语·修饰｜危害国家安全的
                    | VERB .adjunction
                      | VERB "危害"
                      -- AI 层级原文：名词短语｜国家安全
                      | NOUN
                        | NOUN "国家"
                        | NOUN "安全"
                      | PART "的"
                    | NOUN "犯罪" =>
                        model_word modernClass : Bool := true at_slot ⟨`modernClass, .nominal⟩ =>
                          { explanation := "新版明确为危害国家安全的犯罪，不能仅凭活动描述确认犯罪。",
                            value := .term modernClass })])
            | NOUN "活动"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜制裁危害社会治安、破坏社会主义经济和其他犯罪的活动
      | VERB .conj
        | VERB "制裁" =>
            model_word sanctions :
              (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inScope, harmsOrder, harmsEconomy, otherCrime, crime) =>
                inScope.and ((harmsOrder.or (harmsEconomy.or otherCrime)).and crime))
              at_slot ⟨`sanctions, .predicate⟩ =>
                { explanation := "按「其他犯罪」作同组犯罪限定来核对；危害描述不直接证明罪责，具体制裁依法另查。",
                  value := .term sanctions }
        -- AI 层级原文：名词短语｜危害社会治安、破坏社会主义经济和其他犯罪的活动
        | NOUN
          -- AI 层级原文：动词短语·修饰｜危害社会治安、破坏社会主义经济和其他犯罪的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜危害社会治安
            | VERB
              | VERB "危害"
              -- AI 层级原文：名词短语｜社会治安
              | NOUN
                | NOUN "社会"
                | NOUN "治安"
            | PUNCT "、"
            -- AI 层级原文：动词短语｜破坏社会主义经济
            | VERB .conj
              | VERB "破坏"
              -- AI 层级原文：名词短语｜社会主义经济
              | NOUN
                | NOUN "社会主义"
                | NOUN "经济"
            | CCONJ "和"
            -- AI 层级原文：名词短语｜其他犯罪
            | NOUN .conj
              | ADJ "其他"
              | NOUN "犯罪"
            | PART "的"
          | NOUN "活动"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜惩办和改造犯罪分子
      | VERB .conj
        -- AI 层级原文：动词短语｜惩办和改造
        | VERB
          | VERB "惩办"
          | CCONJ "和"
          | VERB "改造" .conj
        -- AI 层级原文：名词短语｜犯罪分子
        | NOUN
          | NOUN "犯罪"
          | NOUN "分子" =>
              model_word subjects :
                (FactStatus × FactStatus → FactStatus) :=
                (fun (inScope, establishedOffenderStatus) => inScope.and establishedOffenderStatus)
                at_slot ⟨`subjects, .nominal⟩ =>
                  { explanation := "这两项的共同对象是依法认定的犯罪主体，不把被指控者当作罪犯。",
                    value := .term subjects }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PublicOrder
