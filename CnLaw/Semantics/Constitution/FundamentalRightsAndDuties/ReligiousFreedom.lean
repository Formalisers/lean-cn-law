import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法第二章：宗教信仰自由

第三十六条自 1982 年以来正文未改。四款规定公民的宗教信仰自由、
不受强制和歧视、正常宗教活动的保护及其界限，以及不受外国势力支配。
「正常」「利用宗教」「支配」等是待证条件；本条不据此认定具体行为或制裁。
-/
namespace CnLaw.Semantics.Constitution.ReligiousFreedom

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article36
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民有宗教信仰自由。
  | S religiousFreedom source 36 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
      | NOUN "公民"
    -- AI 层级原文：动词短语｜有宗教信仰自由
    | VERB
      | VERB "有"
      -- AI 层级原文：名词短语｜宗教信仰自由
      | NOUN
        -- AI 层级原文：名词短语·修饰｜宗教信仰
        | NOUN .adjunction
          | NOUN "宗教"
          | NOUN "信仰"
        | NOUN "自由" =>
            model_word root_field entitlement :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) (List ObjectId) FactStatus) :=
              { applies := fun (inScope, citizen) => inScope.and citizen
                blocked := fun _ => .negated
                effect := [⟨"cn.constitution.art36.freedomToBelieve"⟩,
                  ⟨"cn.constitution.art36.freedomNotToBelieve"⟩] } =>
              { explanation := "宗教信仰自由是公民权利；结合第二款，包含信仰宗教与不信仰宗教两向自由，具体活动仍受第三款等界限。",
                value := .term entitlement }
      , { description := "中心语「自由」由「宗教信仰」限定；不把宗教信仰拆成两个并列自由，也不从自由本身推出任何具体活动必然受保护。" }
    | PUNCT "。"

  -- AI 层级原文：句子｜任何国家机关、社会团体和个人不得强制公民信仰宗教或者不信仰宗教，不得歧视信仰宗教的公民和不信仰宗教的公民。
  | S coercionAndDiscrimination source 36 "2"
    -- AI 层级原文：名词短语｜任何国家机关、社会团体和个人
    | NOUN
      | DET "任何" =>
          model_word root_field quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖国家机关、社会团体和个人三类主体，不要求同一主体同时属于所有类别。",
              value := .term quantified }
      -- AI 层级原文：名词短语｜国家机关
      | NOUN
        | NOUN "国家"
        | NOUN "机关"
      | PUNCT "、" []
      -- AI 层级原文：名词短语｜社会团体
      | NOUN
        | NOUN "社会"
        | NOUN "团体" .conj
      | CCONJ "和"
      | NOUN "个人" .conj
    -- AI 层级原文：动词短语｜不得强制公民信仰宗教或者不信仰宗教，不得歧视信仰宗教的公民和不信仰宗教的公民
    | VERB
      -- AI 层级原文：动词短语｜不得强制公民信仰宗教或者不信仰宗教
      | VERB
        | AUX "不得"
        | VERB "强制"
        -- AI 层级原文：名词短语｜公民信仰宗教或者不信仰宗教
        | NOUN
          | NOUN "公民"
          -- AI 层级原文：动词短语｜信仰宗教或者不信仰宗教
          | VERB
            | VERB "信仰"
            | NOUN "宗教"
            | CCONJ "或者"
            -- AI 层级原文：动词短语｜不信仰宗教
            | VERB .conj
              | ADV "不"
              | VERB "信仰"
              | NOUN "宗教"
        , { description := "任何一类主体强制公民信仰宗教或不信仰宗教均落入禁止；两向择一，不要求同时发生。",
            formalization := fun node =>
              model_phrase root_field coercionRule :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus ×
                    FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, stateOrgan, socialGroup, individual, citizen,
                    coercesToBelieve, coercesNotToBelieve) =>
                    inScope.and ((stateOrgan.or (socialGroup.or individual)).and
                      (citizen.and (coercesToBelieve.or coercesNotToBelieve)))
                  blocked := fun _ => .negated
                  effect := .prohibition } => node }
      | PUNCT "，" []
      -- AI 层级原文：动词短语｜不得歧视信仰宗教的公民和不信仰宗教的公民
      | VERB .conj
        | AUX "不得"
        | VERB "歧视"
        -- AI 层级原文：名词短语｜信仰宗教的公民和不信仰宗教的公民
        | NOUN
          -- AI 层级原文：名词短语｜信仰宗教的公民
          | NOUN
            -- AI 层级原文：动词短语·修饰｜信仰宗教的
            | VERB .adjunction
              | VERB "信仰"
              | NOUN "宗教"
              | PART "的" []
            | NOUN "公民"
          | CCONJ "和"
          -- AI 层级原文：名词短语｜不信仰宗教的公民
          | NOUN .conj
            -- AI 层级原文：动词短语·修饰｜不信仰宗教的
            | VERB .adjunction
              | ADV "不"
              | VERB "信仰"
              | NOUN "宗教"
              | PART "的" []
            | NOUN "公民"
        , { description := "任何一类主体歧视信仰宗教或不信仰宗教的公民均落入禁止；两类对象择一，不要求同时发生。",
            formalization := fun node =>
              model_phrase root_field discriminationRule :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus ×
                    FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, stateOrgan, socialGroup, individual, citizen,
                    discriminatesAgainstBeliever, discriminatesAgainstNonBeliever) =>
                    inScope.and ((stateOrgan.or (socialGroup.or individual)).and
                      (citizen.and (discriminatesAgainstBeliever.or discriminatesAgainstNonBeliever)))
                  blocked := fun _ => .negated
                  effect := .prohibition } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护正常的宗教活动。
  | S protectNormalReligiousActivities source 36 "3"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "保护义务的主体；本句不指定主管机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜保护正常的宗教活动
    | VERB
      | VERB "保护"
      -- AI 层级原文：名词短语｜正常的宗教活动
      | NOUN
        -- AI 层级原文：形容词短语·修饰｜正常的
        | ADJ .adjunction
          | ADJ "正常"
          | PART "的" []
        -- AI 层级原文：名词短语｜宗教活动
        | NOUN
          | NOUN "宗教"
          | NOUN "活动"
      , { description := "「正常」是独立条件；缺证不等于不正常。",
          formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, religiousActivity, normal) =>
                  inScope.and (religiousActivity.and normal)
                blocked := fun _ => .negated
                effect := .duty } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜任何人不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动。
  | S prohibitReligiousAbuse source 36 "3"
    -- AI 层级原文：名词短语｜任何人
    | NOUN
      | DET "任何" =>
          model_word root_field quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖任何人；不要求同一主体同时实施三类危害。",
              value := .term quantified }
      | NOUN "人"
    -- AI 层级原文：动词短语｜不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
    | VERB
      | AUX "不得"
      -- AI 层级原文：动词短语｜利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
      | VERB
        -- AI 层级原文：动词短语·修饰｜利用宗教
        | VERB .adjunction
          | VERB "利用"
          | NOUN "宗教"
        | VERB "进行"
        -- AI 层级原文：名词短语｜破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
        | NOUN
          -- AI 层级原文：动词短语·修饰｜破坏社会秩序、损害公民身体健康、妨碍国家教育制度的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜破坏社会秩序
            | VERB
              | VERB "破坏"
              -- AI 层级原文：名词短语｜社会秩序
              | NOUN
                | NOUN "社会"
                | NOUN "秩序"
            | PUNCT "、" []
            -- AI 层级原文：动词短语｜损害公民身体健康
            | VERB .conj
              | VERB "损害"
              -- AI 层级原文：名词短语｜公民身体健康
              | NOUN
                | NOUN "公民"
                | NOUN "身体健康"
            | PUNCT "、" []
            -- AI 层级原文：动词短语｜妨碍国家教育制度
            | VERB .conj
              | VERB "妨碍"
              -- AI 层级原文：名词短语｜国家教育制度
              | NOUN
                | NOUN "国家"
                | NOUN "教育"
                | NOUN "制度"
            | PART "的" []
          | NOUN "活动"
      , { description := "同一次行为须以宗教为手段，并涉及三类危害之一；不据此认定制裁。",
          formalization := fun node =>
            model_phrase root_field abuseBan :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (inScope, person, usesReligion, disrupts, harms, impedes) =>
                  inScope.and (person.and (usesReligion.and (disrupts.or (harms.or impedes))))
                blocked := fun _ => .negated
                effect := .prohibition } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜宗教团体和宗教事务不受外国势力的支配。
  | S religiousIndependence source 36 "4"
    -- AI 层级原文：名词短语｜宗教团体和宗教事务
    | NOUN
      -- AI 层级原文：名词短语｜宗教团体
      | NOUN
        | NOUN "宗教"
        | NOUN "团体"
      | CCONJ "和"
      -- AI 层级原文：名词短语｜宗教事务
      | NOUN .conj
        | NOUN "宗教"
        | NOUN "事务"
    -- AI 层级原文：动词短语｜不受外国势力的支配
    | VERB
      | ADV "不"
      | AUX "受"
      -- AI 层级原文：名词短语｜外国势力的支配
      | NOUN
        -- AI 层级原文：名词短语·修饰｜外国势力的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜外国势力
          | NOUN
            | ADJ "外国"
            | NOUN "势力"
          | PART "的" []
        | NOUN "支配"
      , { description := "「支配」须有事实证明；仅有外国身份或正常对外交往，不足以认定。",
          formalization := fun node =>
            model_phrase root_field independence :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (inScope, religiousGroup, religiousAffair, foreignDomination) =>
                  inScope.and ((religiousGroup.or religiousAffair).and foreignDomination)
                blocked := fun _ => .negated
                effect := .prohibition } => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ReligiousFreedom
