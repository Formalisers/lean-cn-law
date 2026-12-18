import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：外国人的合法权益和庇护

第一款分别规定境内外国人受保护和遵守法律；第二款另设国家可以授予庇护的情形。
提出请求、存在政治原因和已经获得庇护是不同的事实，不能互相替代。
-/
namespace CnLaw.Semantics.Constitution.ForeignPersons

open CnLaw CnLaw.Syntax CnLaw.Organization
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article32
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国保护在中国境内的外国人的合法权利和利益，在中国境内的外国人必须遵守中华人民共和国的法律。
  | S protectAndComply source 32 "1"
    -- AI 层级原文：从句｜中华人民共和国保护在中国境内的外国人的合法权利和利益
    | S
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word root_field state : OrgId := stateNature.subject.id =>
              { explanation := "第一分句的保护主体；不是确定的案件办理机构。", value := .term state }
      -- AI 层级原文：动词短语｜保护在中国境内的外国人的合法权利和利益
      | VERB
        | VERB "保护"
        -- AI 层级原文：名词短语｜在中国境内的外国人的合法权利和利益
        | NOUN
          -- AI 层级原文：名词短语·修饰｜在中国境内的外国人的
          | NOUN .adjunction
            -- AI 层级原文：介词短语·修饰｜在中国境内的
            | ADP .adjunction
              | ADP "在"
              -- AI 层级原文：名词短语｜中国境内
              | NOUN
                | PROPN "中国"
                | NOUN "境内"
              | PART "的"
            -- AI 层级原文：名词短语｜外国人
            | NOUN
              | ADJ "外国"
              | NOUN "人"
              , { description := "境内与外国人身份是两个证据项；无证据不能预设国籍、身份或在境内。" }
            | PART "的"
          -- AI 层级原文：名词短语｜合法权利和利益
          | NOUN
            | ADJ "合法"
            -- AI 层级原文：名词短语｜权利和利益
            | NOUN
              | NOUN "权利"
              | CCONJ "和"
              | NOUN "利益" .conj
        , { description := "合法同时限定权利和利益；查清一项权利是否合法，不等于核实所有其他权益。",
            formalization := fun node =>
              model_phrase root_field protection :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, foreignPerson, insideChina, lawfulInterest) =>
                    inScope.and ((foreignPerson.and insideChina).and lawfulInterest)
                  blocked := fun _ => .negated
                  effect := .right } => node }
    | PUNCT "，"
    -- AI 层级原文：从句｜在中国境内的外国人必须遵守中华人民共和国的法律
    | S
      -- AI 层级原文：名词短语｜在中国境内的外国人
      | NOUN
        -- AI 层级原文：介词短语·修饰｜在中国境内的
        | ADP .adjunction
          | ADP "在"
          -- AI 层级原文：名词短语｜中国境内
          | NOUN
            | PROPN "中国"
            | NOUN "境内"
          | PART "的"
        -- AI 层级原文：名词短语｜外国人
        | NOUN
          | ADJ "外国"
          | NOUN "人"
      -- AI 层级原文：动词短语｜必须遵守中华人民共和国的法律
      | VERB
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
        , { description := "第二分句主体是相同范围的境内外国人；守法义务不以另行主张合法权益为前提。",
            formalization := fun node =>
              model_phrase root_field compliance :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, foreignPerson, insideChina) =>
                    inScope.and (foreignPerson.and insideChina)
                  blocked := fun _ => .negated
                  effect := .duty } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜中华人民共和国对于因为政治原因要求避难的外国人，可以给予受庇护的权利。
  | S asylum source 32 "2"
    | PROPN "中华人民共和国" =>
        use_term stateNature.prcTerm =>
          model_word root_field state : OrgId := stateNature.subject.id =>
            { explanation := "可以给予庇护的国家主体，本句没有指定审理程序或机关。",
              value := .term state }
    -- AI 层级原文：动词短语｜对于因为政治原因要求避难的外国人，可以给予受庇护的权利
    | VERB
      -- AI 层级原文：介词短语·修饰｜对于因为政治原因要求避难的外国人
      | ADP .adjunction
        | ADP "对于"
        -- AI 层级原文：名词短语｜因为政治原因要求避难的外国人
        | NOUN
          -- AI 层级原文：动词短语·修饰｜因为政治原因要求避难的
          | VERB .adjunction
            -- AI 层级原文：介词短语·修饰｜因为政治原因
            | ADP .adjunction
              | ADP "因为"
              -- AI 层级原文：名词短语｜政治原因
              | NOUN
                | ADJ "政治"
                | NOUN "原因"
            | VERB "要求"
            | VERB "避难"
            | PART "的"
          -- AI 层级原文：名词短语｜外国人
          | NOUN
            | ADJ "外国"
            | NOUN "人"
      | PUNCT "，"
      | AUX "可以"
      | VERB "给予"
      -- AI 层级原文：名词短语｜受庇护的权利
      | NOUN
        -- AI 层级原文：动词短语·修饰｜受庇护的
        | VERB .adjunction
          | AUX "受"
          | VERB "庇护"
          | PART "的"
        | NOUN "权利"
      , { description := "国家可以授予；提出符合本条描述的请求并不自动取得权利，也不从第一款抄入未重述的属地条件。",
          formalization := fun node =>
            model_phrase root_field grant :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, foreignPerson, requested, politicalGround) =>
                  inScope.and ((foreignPerson.and requested).and politicalGround)
                blocked := fun _ => .negated
                effect := .permission } =>
            model_phrase root_field conferred :
              (FactStatus × FactStatus → FactStatus) :=
              (fun (applicableScope, effectiveGrant) => applicableScope.and effectiveGrant) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ForeignPersons
