import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：外国投资、经济合作与权益保护

首款规定依法投资和经济合作的许可；次款列明境内组织的守法义务，末句用「它们」回指该组。
不把投资许可当作准入批准，也不把首款的外国个人自动带入第二款的组织范围。
-/
namespace CnLaw.Semantics.Constitution.ForeignInvestment

open CnLaw CnLaw.Syntax CnLaw.Organization
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article18
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国允许外国的企业和其他经济组织或者个人依照中华人民共和国法律的规定在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作。
  | S permitInvestment source 18 "1"
    | PROPN "中华人民共和国" =>
        use_term stateNature.prcTerm =>
          model_word root_field state : OrgId := stateNature.subject.id =>
            { explanation := "许可的规范主体，不直接指定准入审批机关。", value := .term state }
    -- AI 层级原文：动词短语｜允许外国的企业和其他经济组织或者个人依照中华人民共和国法律的规定在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作
    | VERB
      | VERB "允许"
      -- AI 层级原文：从句｜外国的企业和其他经济组织或者个人依照中华人民共和国法律的规定在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作
      | S
        -- AI 层级原文：名词短语｜外国的企业和其他经济组织或者个人
        | NOUN
          -- AI 层级原文：名词短语·修饰｜外国的
          | NOUN .adjunction
            | NOUN "外国"
            | PART "的"
          -- AI 层级原文：名词短语｜企业和其他经济组织或者个人
          | NOUN
            -- AI 层级原文：名词短语｜企业和其他经济组织
            | NOUN
              | NOUN "企业"
              | CCONJ "和"
              -- AI 层级原文：名词短语｜其他经济组织
              | NOUN .conj
                | ADJ "其他"
                | NOUN "经济"
                | NOUN "组织"
            | CCONJ "或者"
            | NOUN "个人" .conj
          , { description := "本款把外国限定共同用于企业、其他经济组织和个人；分类及其涉外联系须有证据。" }
        -- AI 层级原文：动词短语｜依照中华人民共和国法律的规定在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作
        | VERB
          -- AI 层级原文：介词短语·修饰｜依照中华人民共和国法律的规定
          | ADP .adjunction
            | ADP "依照"
            -- AI 层级原文：名词短语｜中华人民共和国法律的规定
            | NOUN
              -- AI 层级原文：名词短语·修饰｜中华人民共和国法律的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜中华人民共和国法律
                | NOUN
                  | PROPN "中华人民共和国" =>
                      use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
                  | NOUN "法律"
                | PART "的"
              | NOUN "规定"
          -- AI 层级原文：动词短语｜在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作
          | VERB
            -- AI 层级原文：动词短语｜在中国投资
            | VERB
              -- AI 层级原文：介词短语·修饰｜在中国
              | ADP .adjunction
                | ADP "在"
                | PROPN "中国"
              | VERB "投资"
            | PUNCT "，"
            -- AI 层级原文：动词短语｜同中国的企业或者其他经济组织进行各种形式的经济合作
            | VERB .conj
              -- AI 层级原文：介词短语·修饰｜同中国的企业或者其他经济组织
              | ADP .adjunction
                | ADP "同"
                -- AI 层级原文：名词短语｜中国的企业或者其他经济组织
                | NOUN
                  -- AI 层级原文：名词短语·修饰｜中国的
                  | NOUN .adjunction
                    | PROPN "中国"
                    | PART "的"
                  -- AI 层级原文：名词短语｜企业或者其他经济组织
                  | NOUN
                    | NOUN "企业"
                    | CCONJ "或者"
                    -- AI 层级原文：名词短语｜其他经济组织
                    | NOUN .conj
                      | ADJ "其他"
                      | NOUN "经济"
                      | NOUN "组织"
              | VERB "进行"
              -- AI 层级原文：名词短语｜各种形式的经济合作
              | NOUN
                -- AI 层级原文：名词短语·修饰｜各种形式的
                | NOUN .adjunction
                  | DET "各种"
                  | NOUN "形式"
                  | PART "的"
                -- AI 层级原文：名词短语｜经济合作
                | NOUN
                  | NOUN "经济"
                  | NOUN "合作"
          , { description := "依法的限定覆盖两个谓语；投资须核对在中国，合作须核对中国方面的企业或其他经济组织。",
              formalization := fun node =>
                model_phrase root_field permit :
                  (CnLaw.RulePair.Rule
                    (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus ×
                      FactStatus × FactStatus × FactStatus × FactStatus × FactStatus)
                    NKind FactStatus) :=
                  { applies := fun (inScope, foreignLink, enterprise, economicOrg, person, legalBasis,
                      invests, inChina, cooperates, chineseEnterprise, chineseEconomicOrg) =>
                      let investor := foreignLink.and (enterprise.or (economicOrg.or person))
                      let activity := (invests.and inChina).or
                        (cooperates.and (chineseEnterprise.or chineseEconomicOrg))
                      inScope.and ((investor.and legalBasis).and activity)
                    blocked := fun _ => .negated
                    effect := .permission } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜在中国境内的外国企业和其他外国经济组织以及中外合资经营的企业，都必须遵守中华人民共和国的法律。
  | S entitiesComply source 18 "2"
    -- AI 层级原文：名词短语｜在中国境内的外国企业和其他外国经济组织以及中外合资经营的企业
    | NOUN
      -- AI 层级原文：介词短语·修饰｜在中国境内的
      | ADP .adjunction
        | ADP "在"
        -- AI 层级原文：名词短语｜中国境内
        | NOUN
          | PROPN "中国"
          | NOUN "境内"
        | PART "的"
      -- AI 层级原文：名词短语｜外国企业和其他外国经济组织以及中外合资经营的企业
      | NOUN
        -- AI 层级原文：名词短语｜外国企业
        | NOUN
          | ADJ "外国"
          | NOUN "企业"
        | CCONJ "和"
        -- AI 层级原文：名词短语｜其他外国经济组织
        | NOUN .conj
          | ADJ "其他"
          | ADJ "外国"
          | NOUN "经济"
          | NOUN "组织"
        | CCONJ "以及"
        -- AI 层级原文：名词短语｜中外合资经营的企业
        | NOUN .conj
          -- AI 层级原文：动词短语·修饰｜中外合资经营的
          | VERB .adjunction
            | ADJ "中外"
            | ADJ "合资"
            | VERB "经营"
            | PART "的"
          | NOUN "企业"
      , { description := "境内限定覆盖三类组织，并列不要求兼具三种身份；这里不列个人。",
          formalization := fun node =>
            model_phrase root_field scope :
              (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inChina, foreignEnterprise, otherForeignEconomicOrg, jointVenture) =>
                inChina.and (foreignEnterprise.or (otherForeignEconomicOrg.or jointVenture))) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜都必须遵守中华人民共和国的法律
    | VERB
      | ADV "都"
      | AUX "必须"
      | VERB "遵守"
      -- AI 层级原文：名词短语｜中华人民共和国的法律
      | NOUN
        -- AI 层级原文：名词短语·修饰｜中华人民共和国的
        | NOUN .adjunction
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
          | PART "的"
        | NOUN "法律"
      , { formalization := fun node =>
            model_phrase root_field rule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, listedEntity) => inScope.and listedEntity
                blocked := fun _ => .negated
                effect := .duty } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜它们的合法的权利和利益受中华人民共和国法律的保护。
  | S protectEntities source 18 "2"
    -- AI 层级原文：名词短语｜它们的合法的权利和利益
    | NOUN
      -- AI 层级原文：名词短语·修饰｜它们的
      | NOUN .adjunction
        | PRON "它们" =>
            model_word root_field entityScope :
              (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) := entitiesComply.scope =>
                { explanation := "回指本款上一句的三类境内组织，不回指首款的外国个人。",
                  value := .term entityScope }
        | PART "的"
      -- AI 层级原文：形容词短语·修饰｜合法的
      | ADJ .adjunction
        | ADJ "合法"
        | PART "的"
      -- AI 层级原文：名词短语｜权利和利益
      | NOUN
        | NOUN "权利"
        | CCONJ "和"
        | NOUN "利益" .conj
    -- AI 层级原文：动词短语｜受中华人民共和国法律的保护
    | VERB
      | AUX "受"
      -- AI 层级原文：名词短语｜中华人民共和国法律的保护
      | NOUN
        -- AI 层级原文：名词短语·修饰｜中华人民共和国法律的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜中华人民共和国法律
          | NOUN
            | PROPN "中华人民共和国" =>
                use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
            | NOUN "法律"
          | PART "的"
        | NOUN "保护"
      , { description := "保护的是回指对象的合法权益，不以本句顶替个案的资格和权利证据。",
          formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule
                (FactStatus × (FactStatus × FactStatus × FactStatus × FactStatus) × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, target, lawfulInterest) =>
                  inScope.and ((entityScope target).and lawfulInterest)
                blocked := fun _ => .negated
                effect := .right } => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ForeignInvestment
