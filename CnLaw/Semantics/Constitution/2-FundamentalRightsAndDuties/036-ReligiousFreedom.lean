import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»

/-!
# 宪法第二章：宗教信仰自由

第三十六条自 1982 年以来正文未改。四款规定公民的宗教信仰自由、
不受强制和歧视、正常宗教活动的保护及其界限，以及不受外国势力支配。
「正常」「利用宗教」「支配」等是待证条件；本条不据此认定具体行为或制裁。
-/
namespace CnLaw.Semantics.Constitution.ReligiousFreedom

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature prohibitUndermine)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.ElectoralRights

formalized_article article36
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民有宗教信仰自由。
  | S religiousFreedom source 36 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "自由适用于公民，不以有信仰作为前提。", value := .term citizen }
    -- AI 层级原文：动词短语｜有宗教信仰自由
    | VERB
      | VERB "有"
      -- AI 层级原文：名词短语｜宗教信仰自由
      | NOUN
        -- AI 层级原文：名词短语·修饰｜宗教信仰
        | NOUN .adjunction
          | NOUN "宗教"
          | NOUN "信仰" =>
              model_word belief : ObjectId := votingAndCandidacy.religiousBelief =>
                { explanation := "信仰是受保障的自由范围，不是公民资格。", value := .term belief }
          , { formalization := fun node => use_term votingAndCandidacy.religiousBeliefTerm => node }
        | NOUN "自由" =>
            model_word beliefRule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) (List ObjectId) FactStatus) :=
              { applies := fun (inScope, citizen) => inScope.and citizen
                blocked := fun _ => .negated
                effect := [⟨"cn.constitution.art36.freedomToBelieve"⟩,
                  ⟨"cn.constitution.art36.freedomNotToBelieve"⟩] } =>
              { explanation := "宗教信仰自由是公民权利；结合第二款，包含信仰宗教与不信仰宗教两向自由，具体活动仍受第三款等界限。",
                value := .term beliefRule }
      , { description := "中心语「自由」由「宗教信仰」限定；不把宗教信仰拆成两个并列自由，也不从自由本身推出任何具体活动必然受保护。",
          formalization := fun node =>
            model_phrase root_field entitlement :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) (List ObjectId) FactStatus) :=
              religiousFreedom.beliefRule =>
            model_phrase root_field freedomFor :
              (ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun subject inScope evidence =>
                let rule := religiousFreedom.beliefRule
                if subject == religiousFreedom.belief
                then rule.activeStatus (inScope, evidence religiousFreedom.citizen) else .negated) => node }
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
        | NOUN "机关" =>
            model_word stateOrgan : ObjectId := complianceDuty.stateOrgans =>
              { explanation := "名单中的国家机关类别，不是国家本身。", value := .term stateOrgan }
        , { formalization := fun node => use_term complianceDuty.stateAuthorityTerm => node }
      | PUNCT "、" []
      -- AI 层级原文：名词短语｜社会团体
      | NOUN
        | NOUN "社会"
        | NOUN "团体" .conj =>
            model_word socialGroup : ObjectId := complianceDuty.associations =>
              { explanation := "名单中的社会团体类别。", value := .term socialGroup }
        , { formalization := fun node => use_term complianceDuty.socialAssociationsTerm => node }
      | CCONJ "和"
      | NOUN "个人" .conj =>
          use_term prohibitUndermine.personTerm =>
            model_word individual : ObjectId := ⟨"cn.constitution.art36.individual"⟩ =>
              { explanation := "引用前文的个人类别，不移植第一条的备选管辖解释。", value := .term individual }
    -- AI 层级原文：动词短语｜不得强制公民信仰宗教或者不信仰宗教，不得歧视信仰宗教的公民和不信仰宗教的公民
    | VERB
      -- AI 层级原文：动词短语｜不得强制公民信仰宗教或者不信仰宗教
      | VERB
        | AUX "不得"
        | VERB "强制" =>
            model_word coercion : ObjectId := ⟨"cn.constitution.art36.coercion"⟩ =>
              { explanation := "强制与歧视是两项不同的行为。", value := .term coercion }
        -- AI 层级原文：从句｜公民信仰宗教或者不信仰宗教
        | S
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word coercionCitizen : ObjectId := protectListedOwnership.citizen =>
                  { explanation := "对象为公民；不得用行为证据代替公民身份。", value := .term coercionCitizen }
          -- AI 层级原文：动词短语｜信仰宗教或者不信仰宗教
          | VERB
            | VERB "信仰"
            | NOUN "宗教" =>
                model_word coercedBelief : ObjectId := ⟨"cn.constitution.art36.coercedBelief"⟩ =>
                  { explanation := "一项禁止分支：强制公民信仰宗教。", value := .term coercedBelief }
            | CCONJ "或者"
            -- AI 层级原文：动词短语｜不信仰宗教
            | VERB .conj
              | ADV "不"
              | VERB "信仰"
              | NOUN "宗教" =>
                  model_word coercedNonbelief : ObjectId := ⟨"cn.constitution.art36.coercedNonbelief"⟩ =>
                    { explanation := "一项禁止分支：强制公民不信仰宗教。", value := .term coercedNonbelief }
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
                  effect := .prohibition } =>
              model_phrase root_field coercionFor :
                (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
                (fun inScope e =>
                  coercionAndDiscrimination.coercionRule.activeStatus
                    (inScope, e coercionAndDiscrimination.stateOrgan, e coercionAndDiscrimination.socialGroup,
                      e coercionAndDiscrimination.individual, e coercionAndDiscrimination.coercionCitizen,
                      (e coercionAndDiscrimination.coercion).and (e coercionAndDiscrimination.coercedBelief),
                      (e coercionAndDiscrimination.coercion).and (e coercionAndDiscrimination.coercedNonbelief))) => node }
      | PUNCT "，" []
      -- AI 层级原文：动词短语｜不得歧视信仰宗教的公民和不信仰宗教的公民
      | VERB .conj
        | AUX "不得"
        | VERB "歧视" =>
            model_word discrimination : ObjectId := ⟨"cn.constitution.art36.discrimination"⟩ =>
              { explanation := "歧视与强制是两项不同的行为。", value := .term discrimination }
        -- AI 层级原文：名词短语｜信仰宗教的公民和不信仰宗教的公民
        | NOUN
          -- AI 层级原文：名词短语｜信仰宗教的公民
          | NOUN
            -- AI 层级原文：动词短语·修饰｜信仰宗教的
            | VERB .adjunction
              | VERB "信仰"
              | NOUN "宗教" =>
                  model_word discriminatedBelief : ObjectId := ⟨"cn.constitution.art36.discriminatedBelief"⟩ =>
                    { explanation := "一项禁止分支：歧视信仰宗教的公民。", value := .term discriminatedBelief }
              | PART "的" []
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model_word religiousCitizen : ObjectId := protectListedOwnership.citizen =>
                    { explanation := "对象为公民；不得用行为证据代替公民身份。", value := .term religiousCitizen }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜不信仰宗教的公民
          | NOUN .conj
            -- AI 层级原文：动词短语·修饰｜不信仰宗教的
            | VERB .adjunction
              | ADV "不"
              | VERB "信仰"
              | NOUN "宗教" =>
                  model_word discriminatedNonbelief : ObjectId := ⟨"cn.constitution.art36.discriminatedNonbelief"⟩ =>
                    { explanation := "一项禁止分支：歧视不信仰宗教的公民。", value := .term discriminatedNonbelief }
              | PART "的" []
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model_word nonreligiousCitizen : ObjectId := protectListedOwnership.citizen =>
                    { explanation := "对象为公民；不得用行为证据代替公民身份。", value := .term nonreligiousCitizen }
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
                  effect := .prohibition } =>
              model_phrase root_field discriminationFor :
                (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
                (fun inScope e =>
                  coercionAndDiscrimination.discriminationRule.activeStatus
                    (inScope, e coercionAndDiscrimination.stateOrgan, e coercionAndDiscrimination.socialGroup,
                      e coercionAndDiscrimination.individual, e coercionAndDiscrimination.religiousCitizen,
                      (e coercionAndDiscrimination.discrimination).and (e coercionAndDiscrimination.discriminatedBelief),
                      (e coercionAndDiscrimination.discrimination).and
                        ((e coercionAndDiscrimination.nonreligiousCitizen).and
                          (e coercionAndDiscrimination.discriminatedNonbelief)))) => node }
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
          | ADJ "正常" =>
              model_word normal : ObjectId := ⟨"cn.constitution.art36.normal"⟩ =>
                { explanation := "是否正常需独立核证。", value := .term normal }
          | PART "的" []
        -- AI 层级原文：名词短语｜宗教活动
        | NOUN export_term religiousActivityTerm
          | NOUN "宗教"
          | NOUN "活动" =>
              model_word activity : ObjectId := ⟨"cn.constitution.art36.activity"⟩ =>
                { explanation := "第三款保护的是正常宗教活动；不等于认定所有活动均正常。", value := .term activity }
      , { description := "「正常」是独立条件；缺证不等于不正常。",
          formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, religiousActivity, normal) =>
                  inScope.and (religiousActivity.and normal)
                blocked := fun _ => .negated
                effect := .duty } =>
            model_phrase root_field protectionFor :
              (OrgId → FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun actor inScope e =>
                if actor == protectNormalReligiousActivities.state then
                  protectNormalReligiousActivities.protection.activeStatus
                    (inScope, e protectNormalReligiousActivities.activity, e protectNormalReligiousActivities.normal)
                else .negated) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜任何人不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动。
  | S prohibitReligiousAbuse source 36 "3"
    -- AI 层级原文：名词短语｜任何人
    | NOUN
      | DET "任何" =>
          model_word root_field quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖任何人；不要求同一主体同时实施三类危害。",
              value := .term quantified }
      | NOUN "人" =>
          model_word person : ObjectId := ⟨"cn.constitution.art36.person"⟩ =>
            { explanation := "义务主体为任何人，不限公民。", value := .term person }
    -- AI 层级原文：动词短语｜不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
    | VERB
      | AUX "不得"
      -- AI 层级原文：动词短语｜利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
      | VERB
        -- AI 层级原文：动词短语·修饰｜利用宗教
        | VERB .adjunction
          | VERB "利用" =>
              model_word means : ObjectId := ⟨"cn.constitution.art36.means"⟩ =>
                { explanation := "同一活动须利用宗教；信仰事实本身不等于利用。", value := .term means }
          | NOUN "宗教"
        | VERB "进行"
        -- AI 层级原文：名词短语｜破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
        | NOUN
          -- AI 层级原文：动词短语·修饰｜破坏社会秩序、损害公民身体健康、妨碍国家教育制度的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜破坏社会秩序
            | VERB
              | VERB "破坏" =>
                  model_word disruption : ObjectId := ⟨"cn.constitution.art36.disruption"⟩ =>
                    { explanation := "以社会秩序为对象的危害。", value := .term disruption }
              -- AI 层级原文：名词短语｜社会秩序
              | NOUN
                | NOUN "社会"
                | NOUN "秩序"
            | PUNCT "、" []
            -- AI 层级原文：动词短语｜损害公民身体健康
            | VERB .conj
              | VERB "损害" =>
                  model_word harm : ObjectId := ⟨"cn.constitution.art36.harm"⟩ =>
                    { explanation := "以公民身体健康为对象的危害。", value := .term harm }
              -- AI 层级原文：名词短语｜公民身体健康
              | NOUN
                | NOUN "公民" =>
                    use_term protectListedOwnership.citizenTerm =>
                      model_word affectedCitizen : ObjectId := protectListedOwnership.citizen =>
                        { explanation := "公民是健康受损对象，不限制规范的行为主体类别。", value := .term affectedCitizen }
                | NOUN "身体健康"
            | PUNCT "、" []
            -- AI 层级原文：动词短语｜妨碍国家教育制度
            | VERB .conj
              | VERB "妨碍" =>
                  model_word impedance : ObjectId := ⟨"cn.constitution.art36.impedance"⟩ =>
                    { explanation := "以国家教育制度为对象的危害。", value := .term impedance }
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
                effect := .prohibition } =>
            model_phrase root_field abuseFor :
              (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun inScope e =>
                prohibitReligiousAbuse.abuseBan.activeStatus
                  (inScope, e prohibitReligiousAbuse.person, e prohibitReligiousAbuse.means,
                    e prohibitReligiousAbuse.disruption,
                    (e prohibitReligiousAbuse.harm).and (e prohibitReligiousAbuse.affectedCitizen),
                    e prohibitReligiousAbuse.impedance)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜宗教团体和宗教事务不受外国势力的支配。
  | S religiousIndependence source 36 "4"
    -- AI 层级原文：名词短语｜宗教团体和宗教事务
    | NOUN
      -- AI 层级原文：名词短语｜宗教团体
      | NOUN
        | NOUN "宗教"
        | NOUN "团体" =>
            model_word religiousGroup : ObjectId := ⟨"cn.constitution.art36.religiousGroup"⟩ =>
              { explanation := "受保护对象之一，不指具体团体。", value := .term religiousGroup }
      | CCONJ "和"
      -- AI 层级原文：名词短语｜宗教事务
      | NOUN .conj
        | NOUN "宗教"
        | NOUN "事务" =>
            model_word religiousAffair : ObjectId := ⟨"cn.constitution.art36.religiousAffair"⟩ =>
              { explanation := "受保护对象之一，与团体不要求同时出现。", value := .term religiousAffair }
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
            | NOUN "势力" =>
                model_word foreignForce : ObjectId := ⟨"cn.constitution.art36.foreignForce"⟩ =>
                  { explanation := "支配来自外国势力；不能以单纯外国人身份代替。", value := .term foreignForce }
          | PART "的" []
        | NOUN "支配" =>
            model_word domination : ObjectId := ⟨"cn.constitution.art36.domination"⟩ =>
              { explanation := "要求实质支配的证据，不把普通交往当成支配。", value := .term domination }
      , { description := "「支配」须有事实证明；仅有外国身份或正常对外交往，不足以认定。",
          formalization := fun node =>
            model_phrase root_field independence :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (inScope, religiousGroup, religiousAffair, foreignDomination) =>
                  inScope.and ((religiousGroup.or religiousAffair).and foreignDomination)
                blocked := fun _ => .negated
                effect := .prohibition } =>
            model_phrase root_field independenceFor :
              (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun inScope e =>
                religiousIndependence.independence.activeStatus
                  (inScope, e religiousIndependence.religiousGroup, e religiousIndependence.religiousAffair,
                    (e religiousIndependence.foreignForce).and (e religiousIndependence.domination))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ReligiousFreedom
