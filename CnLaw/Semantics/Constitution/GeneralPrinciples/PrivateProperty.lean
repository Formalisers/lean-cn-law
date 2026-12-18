import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：私有财产与继承

2004 年分别规定私有财产不可侵犯、依法保护财产权与继承权，以及依法征收征用并给予补偿。
旧版所有权保护和继承权的范围由各自原文确定；本条不代替具体权属、继承资格或征收程序的判断。
-/
namespace CnLaw.Semantics.Constitution.PrivateProperty

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Generated.Constitution.RetainedParagraphs

formalized_article article13
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家保护公民的合法的收入、储蓄、房屋和其他合法财产的所有权。
  | S protectListedOwnership source 13 "1" retained_from .enacted1982 through .amended1999
    | NOUN "国家"
    -- AI 层级原文：动词短语｜保护公民的合法的收入、储蓄、房屋和其他合法财产的所有权
    | VERB
      | VERB "保护"
      -- AI 层级原文：名词短语｜公民的合法的收入、储蓄、房屋和其他合法财产的所有权
      | NOUN
        -- AI 层级原文：名词短语·修饰｜公民的合法的收入、储蓄、房屋和其他合法财产的
        | NOUN .adjunction
          -- AI 层级原文：名词短语·修饰｜公民的
          | NOUN .adjunction
            | NOUN "公民"
            | PART "的"
          -- AI 层级原文：形容词短语·修饰｜合法的
          | ADJ .adjunction
            | ADJ "合法"
            | PART "的"
          -- AI 层级原文：名词短语｜收入、储蓄、房屋和其他合法财产
          | NOUN
            | NOUN "收入"
            | PUNCT "、"
            | NOUN "储蓄" .conj
            | PUNCT "、"
            | NOUN "房屋" .conj
            | CCONJ "和"
            -- AI 层级原文：名词短语｜其他合法财产
            | NOUN .conj
              | ADJ "其他"
              | ADJ "合法"
              | NOUN "财产"
          | PART "的"
        | NOUN "所有权"
      , { description := "旧版保护列举财产及其他合法财产的所有权；四类不必同时成立，归属与合法性仍须查明。",
          formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (inScope, citizenOwner, lawful, income, savings, house, otherAsset) =>
                  inScope.and ((citizenOwner.and lawful).and (income.or (savings.or (house.or otherAsset))))
                blocked := fun _ => .negated
                effect := .duty } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜公民的合法的私有财产不受侵犯。
  | S privatePropertyRight source 13 "1" retained_from .amended2004
    -- AI 层级原文：名词短语｜公民的合法的私有财产
    | NOUN
      -- AI 层级原文：名词短语·修饰｜公民的
      | NOUN .adjunction
        | NOUN "公民"
        | PART "的"
      -- AI 层级原文：形容词短语·修饰｜合法的
      | ADJ .adjunction
        | ADJ "合法"
        | PART "的"
      -- AI 层级原文：名词短语｜私有财产
      | NOUN
        | ADJ "私有"
        | NOUN "财产" =>
            model_word root_field property : ObjectId :=
              ⟨"cn.constitution.art13.privatePropertyOfCitizens"⟩ =>
                { explanation := "本款保障的是公民的合法私有财产；具体财产和权利人须查证。",
                  value := .term property }
    -- AI 层级原文：动词短语｜不受侵犯
    | VERB
      | ADV "不"
      | AUX "受"
      | VERB "侵犯"
      , { description := "确认保护范围，不先认定某次妨害已构成侵犯或可以处罚。",
          formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, citizen, privateAsset, lawful) =>
                  inScope.and ((citizen.and privateAsset).and lawful)
                blocked := fun _ => .negated
                effect := .right } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家依照法律规定保护公民的私有财产的继承权。
  | S protectInheritance source
      (open protectInheritance in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 13 2 0
            return {
              source := source
              methods := [.literal]
              conclusion := "国家依法保护公民财产相关的权利；旧版此句专指继承权，新版并列私有财产权与继承权。"
              scopeNote := "具体保护请求的法定基础和权利状态须另核；不以本款决定继承人或份额。"
            },
         fun _ tree => do
            let checkRights ← (protectionAtNode tree).join
            let modern ← propertyRightsAtNode tree
            return checkRights modern.isSome⟩)
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "保护义务的主体，不指定受理个案的机关。", value := .term state }
    -- AI 层级原文：动词短语｜依照法律规定保护公民的私有财产的继承权
    | VERB
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照"
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律"
          | NOUN "规定"
      | VERB "保护" =>
          model_word protection :
            (Bool → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus →
              FactStatus × FactStatus) :=
            (fun protectsProperty (inScope, citizen, privateAsset, legalBasis, propertyAtIssue, inheritanceAtIssue) =>
              let protection := inScope.and ((citizen.and privateAsset).and legalBasis)
              (if protectsProperty then protection.and propertyAtIssue else .negated,
                protection.and inheritanceAtIssue))
            at_slot ⟨`protection, .predicate⟩ =>
              { explanation := "财产权与继承权各自需要证据；列为并列保护对象不等于某人同时享有两项权利。",
                value := .term protection }
      -- AI 层级原文：名词短语｜公民的私有财产的继承权
      | NOUN
        -- AI 层级原文：名词短语·修饰｜公民的
        | NOUN .adjunction
          | NOUN "公民"
          | PART "的"
        | ([node_version retained_from .enacted1982 through .amended1999 =>
              -- AI 层级原文：名词短语｜私有财产的继承权
              (| NOUN
                -- AI 层级原文：名词短语·修饰｜私有财产的
                | NOUN .adjunction
                  -- AI 层级原文：名词短语｜私有财产
                  | NOUN
                    | ADJ "私有"
                    | NOUN "财产"
                  | PART "的"
                -- AI 层级原文：名词短语｜继承权
                | NOUN
                  | VERB "继承"
                  | NOUN "权"),
            node_version retained_from .amended2004 =>
              -- AI 层级原文：名词短语｜私有财产权和继承权
              (| NOUN
                -- AI 层级原文：名词短语｜私有财产权
                | NOUN
                  | ADJ "私有"
                  | NOUN "财产"
                  | NOUN "权" =>
                      model_word propertyRights : Bool := true
                        at_slot ⟨`propertyRights, .nominal⟩ =>
                          { explanation := "新版独立列为受保护的权利，不充当「继承权」的修饰语。",
                            value := .term propertyRights }
                | CCONJ "和"
                -- AI 层级原文：名词短语｜继承权
                | NOUN .conj
                  | VERB "继承"
                  | NOUN "权")])
    | PUNCT "。"

  -- AI 层级原文：句子｜国家为了公共利益的需要，可以依照法律规定对公民的私有财产实行征收或者征用并给予补偿。
  | S acquirePrivateProperty source 13 "3" retained_from .amended2004
    | NOUN "国家"
    -- AI 层级原文：动词短语｜为了公共利益的需要，可以依照法律规定对公民的私有财产实行征收或者征用并给予补偿
    | VERB
      -- AI 层级原文：介词短语·修饰｜为了公共利益的需要
      | ADP .adjunction
        | ADP "为了"
        -- AI 层级原文：名词短语｜公共利益的需要
        | NOUN
          -- AI 层级原文：名词短语·修饰｜公共利益的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜公共利益
            | NOUN
              | ADJ "公共"
              | NOUN "利益"
            | PART "的"
          | NOUN "需要"
      | PUNCT "，"
      | AUX "可以"
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照"
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律"
          | NOUN "规定"
      -- AI 层级原文：介词短语·修饰｜对公民的私有财产
      | ADP .adjunction
        | ADP "对"
        -- AI 层级原文：名词短语｜公民的私有财产
        | NOUN
          -- AI 层级原文：名词短语·修饰｜公民的
          | NOUN .adjunction
            | NOUN "公民"
            | PART "的"
          -- AI 层级原文：名词短语｜私有财产
          | NOUN
            | ADJ "私有"
            | NOUN "财产" =>
                model_word root_field property : ObjectId := privatePropertyRight.property =>
                  { explanation := "复用所指财产概念；本款的适用条件以本款法源证据为准。",
                    value := .term property }
      -- AI 层级原文：动词短语｜实行征收或者征用并给予补偿
      | VERB
        | VERB "实行"
        -- AI 层级原文：动词短语｜征收或者征用
        | VERB
          | VERB "征收"
          | CCONJ "或者"
          | VERB "征用" .conj
        | ADV "并"
        -- AI 层级原文：动词短语｜给予补偿
        | VERB
          | VERB "给予"
          | NOUN "补偿"
      , { description := "补偿附随于依法实行征收或征用，不限于后者；权力成立不表示措施已经实施。",
          formalization := fun node =>
            model_phrase root_field acquisition :
              (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus ×
                FactStatus → FactStatus × FactStatus) :=
              (fun (inScope, citizen, privateAsset, publicNeed, legalBasis, takes, requisitions, occurred) =>
                let power := inScope.and ((citizen.and privateAsset).and
                  (publicNeed.and (legalBasis.and (takes.or requisitions))))
                (power, power.and occurred)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PrivateProperty
