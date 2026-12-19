import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 宪法总纲：民族平等、自治与民族自由

按原句区分平等原则、国家保障和维护职责、禁止行为、区域自治与语言风俗自由。
不从本条补出民族身份认定、个案职权、处罚或执行程序。2018 年只有第一款
第二句的关系列举变化，其他词和作用范围沿用。
-/

namespace CnLaw.Semantics.Constitution.EthnicRelations

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article4
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国各民族一律平等。
  | S ethnicEquality source 4 "1"
    -- AI 层级原文：名词短语｜中华人民共和国各民族
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word root_field state : OrgId := stateNature.subject.id =>
              { explanation := "复用第一条同一国家的标识；此处限定平等原则涉及的各民族。", value := .term state }
      -- AI 层级原文：名词短语｜各民族
      | NOUN
        | DET "各" =>
            model_word root_field quantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "覆盖本句范围内的各民族，不按民族大小作例外。", value := .term quantifier }
        | NOUN "民族" export_term communityTerm =>
            model_word root_field community : ObjectId := ⟨"cn.constitution.art4.ethnicCommunities"⟩ =>
              { explanation := "以民族为平等关系的对象，不在本句定义民族身份、成员或识别规则。", value := .term community }
    -- AI 层级原文：形容词短语｜一律平等
    | ADJ
      | ADV "一律" =>
          model_word uniformScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "各民族适用同一平等判断，不因具体民族不同而变更。"
              value := .term uniformScope }
      | ADJ "平等" =>
          model_word root_field relation : ObjectId := ⟨"cn.constitution.art4.equalStanding"⟩ =>
            { explanation := "确立不区分民族的平等原则，不据此列举所有具体权利或认定某个人的民族归属。", value := .term relation }
      , { description := "只表达各民族普遍适用同一平等关系；不推断具体民族身份。"
          formalization := fun node =>
            model_phrase equalStandingFor :
              ((ObjectId → ObjectId → FactStatus) → ObjectId →
                Option (PropertyAttribution ObjectId ObjectId)) :=
              (fun membership group =>
                if ethnicEquality.quantifier == .universal &&
                   ethnicEquality.uniformScope == .universal &&
                   membership group ethnicEquality.community == .established then
                  some ⟨group, ethnicEquality.relation⟩
                else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等、团结、互助关系。
  | S protectionAndRelations source
      (open protectionAndRelations in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← CnLaw.Generated.Constitution.RetainedParagraphs.fullStopSentenceAt? ref 4 1 1
            return {
              source := source
              methods := [.literal]
              conclusion := "国家保障合法权利和利益；同一国家维护并发展逐版列明的民族关系。"
              scopeNote := "合法性同时限定权利和利益；关系性质只列入该版原文所列各项。" },
         fun _ tree => do
            let state ← (stateAtNode tree).join
            let [protect, minority, lawful, rights, interests] ←
              [protectAtNode, minorityAtNode, lawfulAtNode, rightsAtNode, interestsAtNode].mapM
                (fun read => (read tree).join) | none
            let [maintain, develop, community, relation] ←
              [maintainAtNode, developAtNode, communityAtNode, relationAtNode].mapM
                (fun read => (read tree).join) | none
            let qualities ← [equalAtNode, unityAtNode, aidAtNode].mapM (fun read => (read tree).join)
            let harmony ← harmonyAtNode tree
            return (state, (protect, minority, lawful, [rights, interests]),
              ([maintain, develop], community, relation, qualities ++ harmony.toList))⟩)
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "同一主体承担保障、维护与发展；本句不指派具体机关。", value := .term state }
    -- AI 层级原文：动词短语｜保障各少数民族的合法的权利和利益，维护和发展各民族的平等、团结、互助关系
    | VERB
      -- AI 层级原文：动词短语｜保障各少数民族的合法的权利和利益
      | VERB
        | VERB "保障" =>
            model_word protect : ObjectId := ⟨"cn.constitution.art4.protectRightsInterests"⟩
              at_slot ⟨`protect, .predicate⟩ =>
              { explanation := "保障的对象是后接的合法权利和合法利益。", value := .term protect }
        -- AI 层级原文：名词短语｜各少数民族的合法的权利和利益
        | NOUN
          -- AI 层级原文：名词短语·修饰｜各少数民族的
          | NOUN .adjunction
            | DET "各"
            | NOUN "少数民族" export_term minorityTerm =>
                model_word minority : ObjectId := ⟨"cn.constitution.art4.ethnicMinorities"⟩
                  at_slot ⟨`minority, .modifier⟩ =>
                  { explanation := "限定受保障权利及利益的归属，不列举或推定民族分类或人口比例。", value := .term minority }
            | PART "的" []
          -- AI 层级原文：形容词短语·修饰｜合法的
          | ADJ .adjunction
            | ADJ "合法" =>
                model_word lawful : ObjectId := ⟨"cn.constitution.art4.lawful"⟩
                  at_slot ⟨`lawful, .modifier⟩ =>
                  { explanation := "同时限定权利和利益，具体合法性须由相应法源和事实判断。", value := .term lawful }
            | PART "的" []
          -- AI 层级原文：名词短语｜权利和利益
          | NOUN
            | NOUN "权利" =>
                model_word rights : ObjectId := ⟨"cn.constitution.art4.protectedRights"⟩
                  at_slot ⟨`rights, .coordination⟩ =>
                  { explanation := "权利是受保障对象之一；本句不另列其具体内容。", value := .term rights }
            | CCONJ "和"
            | NOUN "利益" .conj =>
                model_word interests : ObjectId := ⟨"cn.constitution.art4.protectedInterests"⟩
                  at_slot ⟨`interests, .coordination⟩ =>
                  { explanation := "利益与权利并列，不把二者视为完全相同。", value := .term interests }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜维护和发展各民族的平等、团结、互助关系
      | VERB .conj
        -- AI 层级原文：动词短语｜维护和发展
        | VERB
          | VERB "维护" =>
              model_word maintain : ObjectId := ⟨"cn.constitution.art4.maintainRelations"⟩
                at_slot ⟨`maintain, .coordination⟩ =>
                { explanation := "与「发展」共享后接的各民族关系，而非前一分句的权利和利益。", value := .term maintain }
          | CCONJ "和"
          | VERB "发展" .conj =>
              model_word develop : ObjectId := ⟨"cn.constitution.art4.developRelations"⟩
                at_slot ⟨`develop, .coordination⟩ =>
                { explanation := "与「维护」并行；两项职责均取该版所列的民族关系。", value := .term develop }
        -- AI 层级原文：名词短语｜各民族的平等、团结、互助关系
        | NOUN
          -- AI 层级原文：名词短语·修饰｜各民族的
          | NOUN .adjunction
            | DET "各"
            | NOUN "民族" =>
                model_word community : ObjectId := ethnicEquality.community
                  at_slot ⟨`community, .modifier⟩ =>
                  { explanation := "复用本款首句民族对象；这里指各民族之间的关系，并不限于少数民族。", value := .term community }
            | PART "的" []
          -- AI 层级原文：名词短语·修饰｜平等、团结、互助
          | NOUN .adjunction
            | ADJ "平等" =>
                model_word equal : ObjectId := ethnicEquality.relation
                  at_slot ⟨`equal, .coordination⟩ =>
                  { explanation := "复用首句平等概念；在这里是国家维护和发展关系的性质之一。", value := .term equal }
            | ([node_version retained_from .enacted1982 through .amended2004 =>
                  -- AI 层级原文：名词短语｜、
                  (| NOUN
                    | PUNCT "、"),
                node_version retained_from .amended2018 absent])
            | NOUN "团结" .conj =>
                model_word unity : ObjectId := ⟨"cn.constitution.art4.ethnicUnity"⟩
                  at_slot ⟨`unity, .coordination⟩ =>
                  { explanation := "团结是各版均保留的关系性质。", value := .term unity }
            | ([node_version retained_from .enacted1982 through .amended2004 =>
                  -- AI 层级原文：名词短语｜、
                  (| NOUN
                    | PUNCT "、"),
                node_version retained_from .amended2018 absent])
            | NOUN "互助" .conj =>
                model_word aid : ObjectId := ⟨"cn.constitution.art4.mutualAssistance"⟩
                  at_slot ⟨`aid, .coordination⟩ =>
                  { explanation := "互助与平等、团结并列，不推定某项具体给付义务。", value := .term aid }
            | ([node_version retained_from .enacted1982 through .amended2004 absent,
                node_version retained_from .amended2018 =>
                  -- AI 层级原文：名词短语｜和谐
                  (| NOUN
                    | ADJ "和谐" .conj =>
                        model_word harmony : ObjectId := ⟨"cn.constitution.art4.harmony"⟩
                          at_slot ⟨`harmony, .coordination⟩ =>
                          { explanation := "自 2018 年改文起新增的关系性质，不回填早期版原文。", value := .term harmony })])
          | NOUN "关系" =>
              model_word relation : ObjectId := ⟨"cn.constitution.art4.interethnicRelations"⟩
                at_slot ⟨`relation, .nominal⟩ =>
                { explanation := "平等、团结、互助及当版所列和谐都限定这个中心词。", value := .term relation }
    | PUNCT "。"

  -- AI 层级原文：句子｜禁止对任何民族的歧视和压迫，禁止破坏民族团结和制造民族分裂的行为。
  | S ethnicConductBans source 4 "1"
    -- AI 层级原文：动词短语｜禁止对任何民族的歧视和压迫
    | VERB
      | VERB "禁止" =>
          model_word root_field targetedModality : NKind := .prohibition =>
            { explanation := "本分句禁止对任一民族的歧视或压迫，不要求两者同时发生。",
              value := .term targetedModality }
      -- AI 层级原文：名词短语｜对任何民族的歧视和压迫
      | NOUN
        -- AI 层级原文：介词短语·修饰｜对任何民族的
        | ADP .adjunction
          | ADP "对"
          -- AI 层级原文：名词短语｜任何民族
          | NOUN
            | DET "任何" =>
                model_word root_field targetScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "不预先排除任何民族；具体个案受对象仍须查证。"
                    value := .term targetScope }
            | NOUN "民族" condition_input protectedCommunity =>
                use_term ethnicEquality.communityTerm =>
                  model_word root_field protectedCommunity : ObjectId := ethnicEquality.community =>
                    { explanation := "适用对象不因少数民族身份而限缩；具体受对象是否落入范围仍须查证。"
                      value := .term protectedCommunity }
          | PART "的" []
        -- AI 层级原文：名词短语｜歧视和压迫
        | NOUN
          | NOUN "歧视" condition_input discrimination =>
              model_word root_field discrimination : ObjectId := ⟨"cn.constitution.art4.discrimination"⟩ =>
                { explanation := "歧视是本句单列的一种行为，不用另一个行为的发生补证。",
                  value := .term discrimination }
          | CCONJ "和" []
          | NOUN "压迫" .conj condition_input oppression =>
              model_word root_field oppression : ObjectId := ⟨"cn.constitution.art4.oppression"⟩ =>
                { explanation := "压迫与歧视并列；该词不自行认定具体事实构成压迫。",
                  value := .term oppression }
      , { description := "同一待核行为落入任一分支即可；对象和法源效力另核。不从禁止推出处罚。",
          formalization := fun node =>
            model_phrase root_field targetedRule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (force, target, discriminates, oppresses) =>
                  force.and (target.and (discriminates.or oppresses))
                blocked := fun _ => .negated
                effect := .prohibition } =>
            model_phrase targetedStatus :
              (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun force get =>
                if ethnicConductBans.targetScope == .universal &&
                   ethnicConductBans.targetedModality == .prohibition then
                  targetedRule.activeStatus
                    (force, get ethnicConductBans.protectedCommunity,
                      get ethnicConductBans.discrimination, get ethnicConductBans.oppression)
                else .undetermined) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜禁止破坏民族团结和制造民族分裂的行为
    | VERB .conj
      | VERB "禁止" =>
          model_word root_field divisionModality : NKind := .prohibition =>
            { explanation := "此处的禁止作用于后一组行为，不重复前一分句的行为和对象。",
              value := .term divisionModality }
      -- AI 层级原文：名词短语｜破坏民族团结和制造民族分裂的行为
      | NOUN
        -- AI 层级原文：动词短语·修饰｜破坏民族团结和制造民族分裂的
        | VERB .adjunction
          -- AI 层级原文：动词短语｜破坏民族团结和制造民族分裂
          | VERB
            -- AI 层级原文：动词短语｜破坏民族团结
            | VERB
              | VERB "破坏" condition_input undermining =>
                  model_word root_field undermining : ObjectId := ⟨"cn.constitution.art4.undermineEthnicUnity"⟩ =>
                    { explanation := "破坏的宾语在此是民族团结，不因同字复用第一条的行为解释。",
                      value := .term undermining }
              -- AI 层级原文：名词短语｜民族团结
              | NOUN export_term ethnicUnityTerm
                | NOUN "民族" =>
                    use_term ethnicEquality.communityTerm =>
                      model_word unityGroup : ObjectId := ethnicEquality.community =>
                        { explanation := "限定本短语所涉及的民族群体。", value := .term unityGroup }
                | NOUN "团结" =>
                    model_word unityHead : ObjectId := protectionAndRelations.unity =>
                      { explanation := "复用同条前句的团结关系。", value := .term unityHead }
                , { description := "把前句民族关系中的团结性质放在破坏的对象位置，不把任意团结都算进来。"
                    formalization := fun node =>
                      model_phrase root_field unityTarget : ObjectId := ethnicConductBans.unityHead => node }
            | CCONJ "和" []
            -- AI 层级原文：动词短语｜制造民族分裂
            | VERB .conj
              | VERB "制造" condition_input causing =>
                  model_word root_field causing : ObjectId := ⟨"cn.constitution.art4.causeEthnicDivision"⟩ =>
                    { explanation := "另一分支的动作，不要求先发生前一分支。",
                      value := .term causing }
              -- AI 层级原文：名词短语｜民族分裂
              | NOUN export_term ethnicDivisionTerm
                | NOUN "民族" =>
                    use_term ethnicEquality.communityTerm =>
                      model_word divisionGroup : ObjectId := ethnicEquality.community =>
                        { explanation := "限定本短语所涉及的民族群体。", value := .term divisionGroup }
                | NOUN "分裂" =>
                    model_word divisionHead : ObjectId := ⟨"cn.constitution.art4.ethnicDivision"⟩ =>
                      { explanation := "指民族之间的分裂，不能从团结证据不足反推。", value := .term divisionHead }
                , { description := "这里是制造的对象「民族分裂」，不是空间分割，也不能由团结缺证推出。"
                    formalization := fun node =>
                      model_phrase root_field divisionTarget : ObjectId := ethnicConductBans.divisionHead => node }
          | PART "的" []
        | NOUN "行为" =>
            model_word prohibitedConduct : (FactStatus → FactStatus → FactStatus) := FactStatus.or =>
              { explanation := "承接两个行为分支，任一分支有证据即纳入；不把词语本身判为违法。",
                value := .term prohibitedConduct }
      , { description := "同一待核行为构成破坏民族团结或制造民族分裂即落入此项；不认定制裁。",
          formalization := fun node =>
            model_phrase root_field divisionRule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (force, undermines, causes) =>
                    force.and (ethnicConductBans.prohibitedConduct undermines causes)
                blocked := fun _ => .negated
                effect := .prohibition } =>
            model_phrase divisionStatus :
              (FactStatus → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force get =>
                if ethnicConductBans.divisionModality == .prohibition then
                  divisionRule.activeStatus
                    (force,
                      (FactStatus.ofBool (ethnicConductBans.unityGroup == ethnicEquality.community)).and
                        (get ethnicConductBans.undermining ethnicConductBans.unityTarget),
                      (FactStatus.ofBool (ethnicConductBans.divisionGroup == ethnicEquality.community)).and
                        (get ethnicConductBans.causing ethnicConductBans.divisionTarget))
                else .undetermined) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家根据各少数民族的特点和需要，帮助各少数民族地区加速经济和文化的发展。
  | S minorityDevelopment source 4 "2"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "国家是提供帮助的主体；本款不指定某一机关或具体财政工具。",
            value := .term state }
    -- AI 层级原文：介词短语·修饰｜根据各少数民族的特点和需要
    | ADP .adjunction
      | ADP "根据"
      -- AI 层级原文：名词短语｜各少数民族的特点和需要
      | NOUN
        -- AI 层级原文：名词短语·修饰｜各少数民族的
        | NOUN .adjunction
          | DET "各"
          | NOUN "少数民族" =>
              model_word root_field groups : ObjectId := protectionAndRelations.minority =>
                { explanation := "复用第一款少数民族概念；特点和需要归属于这些群体。",
                  value := .term groups }
          | PART "的" []
        -- AI 层级原文：名词短语｜特点和需要
        | NOUN
          | NOUN "特点" =>
              model_word root_field features : ObjectId := ⟨"cn.constitution.art4.minorityFeatures"⟩ =>
                { explanation := "采取帮助措施时应当参照的群体特点，不作为民族身份标准。",
                  value := .term features }
          | CCONJ "和"
          | NOUN "需要" .conj =>
              model_word root_field needs : ObjectId := ⟨"cn.constitution.art4.minorityNeeds"⟩ =>
                { explanation := "与特点并列的另一类依据；缺实证不能代填具体需要。",
                  value := .term needs }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜帮助各少数民族地区加速经济和文化的发展
    | VERB
      | VERB "帮助" =>
          model_word root_field assist : ObjectId := ⟨"cn.constitution.art4.assistDevelopment"⟩ =>
            { explanation := "「根据……」修饰国家帮助如何进行，不是定义发展或自治地区。",
              value := .term assist }
      -- AI 层级原文：名词短语｜各少数民族地区
      | NOUN
        | DET "各"
        | NOUN "少数民族" =>
            use_term protectionAndRelations.minorityTerm =>
              model_word beneficiaryGroups : ObjectId := protectionAndRelations.minority =>
                { explanation := "少数民族限定受帮助地区；群体本身不等于地域。"
                  value := .term beneficiaryGroups }
        | NOUN "地区" =>
            model_word root_field beneficiaries : ObjectId := ⟨"cn.constitution.art4.ethnicMinorityAreas"⟩ =>
              { explanation := "帮助面向少数民族地区，不等同于第三款或第三十条列明的民族自治地方。",
                value := .term beneficiaries }
      -- AI 层级原文：动词短语｜加速经济和文化的发展
      | VERB
        | VERB "加速" =>
            model_word speedUp : ObjectId := ⟨"cn.constitution.art4.accelerateDevelopment"⟩ =>
              { explanation := "帮助促使两个领域的发展加速；本款未规定速度或硬性期限。"
                value := .term speedUp }
        -- AI 层级原文：名词短语｜经济和文化的发展
        | NOUN
          -- AI 层级原文：名词短语·修饰｜经济和文化的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜经济和文化
            | NOUN
              | NOUN "经济" =>
                  model_word root_field economic : ObjectId := ⟨"cn.constitution.art4.economicDevelopment"⟩ =>
                    { explanation := "发展的领域之一；不把「经济的发展」偷换成第二条的「经济事业」。",
                      value := .term economic }
              | CCONJ "和"
              | NOUN "文化" .conj =>
                  model_word root_field cultural : ObjectId := ⟨"cn.constitution.art4.culturalDevelopment"⟩ =>
                    { explanation := "与经济共享「发展」作为中心，不另指定具体文化活动。",
                      value := .term cultural }
            | PART "的" []
          | NOUN "发展" =>
              model_word root_field development : ObjectId := ⟨"cn.constitution.art4.minorityAreaDevelopment"⟩ =>
                { explanation := "共同中心语，同时受经济和文化限定。", value := .term development }
        , { description := "共同的加速发展目的覆盖经济与文化，但不把地区当成提供帮助的一方。"
            formalization := fun node =>
              model_phrase developmentPurpose :
                (List (ObjectRelation Bool (ObjectId ⊕ ObjectId) (ObjectId × ObjectId))) :=
                ([minorityDevelopment.economic, minorityDevelopment.cultural].map fun domain =>
                  ⟨fun isArea => if isArea then .inl minorityDevelopment.beneficiaries
                    else .inr domain, (minorityDevelopment.speedUp, minorityDevelopment.development)⟩) => node }
      , { description := "国家是帮助主体，地区是受帮助对象，特点与需要均属于作为参照的少数民族。"
          formalization := fun node =>
            model_phrase assistance :
              (ObjectRelation Bool (OrgId ⊕ ObjectId) (ObjectId × ObjectId × List ObjectId)) :=
              ⟨fun isState => if isState then .inl minorityDevelopment.state
                else .inr minorityDevelopment.beneficiaries,
                (minorityDevelopment.assist, minorityDevelopment.groups,
                  [minorityDevelopment.features, minorityDevelopment.needs])⟩ => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜各少数民族聚居的地方实行区域自治，设立自治机关，行使自治权。
  | S regionalAutonomy source 4 "3"
    -- AI 层级原文：名词短语｜各少数民族聚居的地方
    | NOUN
      -- AI 层级原文：动词短语·修饰｜各少数民族聚居的
      | VERB .adjunction
        -- AI 层级原文：名词短语｜各少数民族
        | NOUN
          | DET "各"
          | NOUN "少数民族" =>
              use_term protectionAndRelations.minorityTerm =>
                model_word root_field groups : ObjectId := protectionAndRelations.minority =>
                  { explanation := "复用第一款的少数民族；在这里是聚居关系的群体端。"
                    value := .term groups }
        | VERB "聚居" =>
            model_word root_field concentration : ObjectId := ⟨"cn.constitution.art4.livesInConcentration"⟩ =>
              { explanation := "把群体与地方连起来；本款未给出认定聚居的人口阈值。",
                value := .term concentration }
        | PART "的" []
      | NOUN "地方" =>
          model_word root_field place : ObjectId := ⟨"cn.constitution.art4.placeOfEthnicConcentration"⟩ =>
            { explanation := "原句的适用地域；不直接推定任何现实地方已依法成为民族自治地方。",
              value := .term place }
    -- AI 层级原文：动词短语｜实行区域自治，设立自治机关，行使自治权
    | VERB
      -- AI 层级原文：动词短语｜实行区域自治
      | VERB
        | VERB "实行" =>
            model_word root_field implement : ObjectId := ⟨"cn.constitution.art4.implementRegionalAutonomy"⟩ =>
              { explanation := "表示实行区域自治制度，不指认地区本身是某一行为主体。"
                value := .term implement }
        -- AI 层级原文：名词短语｜区域自治
        | NOUN export_term regionalAutonomyTerm
          | NOUN "区域" =>
              model_word autonomyTerritory : ObjectId := regionalAutonomy.place =>
                { explanation := "限定前文少数民族聚居的地域，而非自治行使主体。",
                  value := .term autonomyTerritory }
          | NOUN "自治" =>
              model_word autonomySystem : ObjectId := ⟨"cn.constitution.art4.regionalAutonomy"⟩ =>
                { explanation := "这里的自治是实行的制度，不等于设立的机关或行使的权力。",
                  value := .term autonomySystem }
          , { description := "在符合本款所述条件的地域实行的区域自治制度。"
              formalization := fun node =>
                model_phrase root_field autonomy : ObjectId := regionalAutonomy.autonomySystem => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜设立自治机关
      | VERB .conj
        | VERB "设立" =>
            model_word root_field establish : ObjectId := ⟨"cn.constitution.art4.establishAutonomousOrgans"⟩ =>
              { explanation := "表示组织设置，不由本款推定设立程序或任命权限。",
                value := .term establish }
        -- AI 层级原文：名词短语｜自治机关
        | NOUN export_term autonomousOrganTerm
          | NOUN "自治" =>
              model_word organPurpose : ObjectId := regionalAutonomy.autonomy =>
                { explanation := "限定该类机关在区域自治中的性质，不等于授予全部自治权。",
                  value := .term organPurpose }
          | NOUN "机关" =>
              model_word organClass : OrgType :=
                CnLaw.Semantics.Constitution.LocalOrgans.autonomousOrganRole.expected =>
                { explanation := "机关类别按第一百一十二条识别，不增设其他机关。", value := .term organClass }
          , { description := "复用第一百一十二条的组织角色，不假设另有第三个独立机关。"
              formalization := fun node =>
                model_phrase root_field organRole : OrgType := regionalAutonomy.organClass => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜行使自治权
      | VERB .conj
        | VERB "行使" =>
            model_word root_field exercise : ObjectId := ⟨"cn.constitution.art4.exercisePowerOfAutonomy"⟩ =>
              { explanation := "表示行使自治权；具体行使者及权限仍须核对有关规范。"
                value := .term exercise }
        -- AI 层级原文：名词短语｜自治权
        | NOUN export_term autonomyPowerTerm
          | NOUN "自治" =>
              model_word competenceScope : ObjectId := regionalAutonomy.autonomy =>
                { explanation := "将权限限定在自治制度语境，不把其他地方职权纳入。",
                  value := .term competenceScope }
          | NOUN "权" =>
              model_word competence : ObjectId := ⟨"cn.constitution.art4.autonomyPower"⟩ =>
                { explanation := "中心词指行使的权限，不从此款推定每项具体权限。", value := .term competence }
          , { description := "自治权是行使的对象；行使主体、方式和具体权限须分别依据有关条文。"
              formalization := fun node =>
                model_phrase root_field autonomyPower : ObjectId := regionalAutonomy.competence => node }
      , { description := "三个谓语共用聚居地域这个话题。地域是适用范围，不是行使职权的机关。"
          formalization := fun node =>
            model_phrase autonomyAtPlace :
              (List (ObjectRelation Bool (ObjectId ⊕ (ObjectId ⊕ OrgType)) ObjectId)) :=
              (([(regionalAutonomy.implement, .inl regionalAutonomy.autonomy,
                    regionalAutonomy.autonomyTerritory == regionalAutonomy.place),
                 (regionalAutonomy.establish, .inr regionalAutonomy.organRole,
                    regionalAutonomy.organPurpose == regionalAutonomy.autonomy),
                 (regionalAutonomy.exercise, .inl regionalAutonomy.autonomyPower,
                    regionalAutonomy.competenceScope == regionalAutonomy.autonomy)] :
                    List (ObjectId × (ObjectId ⊕ OrgType) × Bool)).filterMap
                fun (action, object, withinScope) =>
                  if withinScope then some
                    ⟨fun isPlace => if isPlace then .inl regionalAutonomy.place else .inr object, action⟩
                  else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜各民族自治地方都是中华人民共和国不可分离的部分。
  | S autonomousAreasInState source 4 "3"
    -- AI 层级原文：名词短语｜各民族自治地方
    | NOUN
      | DET "各"
      -- AI 层级原文：名词短语｜民族自治地方
      | NOUN export_term autonomousAreasTerm
        | NOUN "民族" =>
            use_term ethnicEquality.communityTerm =>
              model_word areaCommunity : ObjectId := ethnicEquality.community =>
                { explanation := "民族限定本短语的自治类别，不直接认定某群体或其成员。", value := .term areaCommunity }
        | NOUN "自治" =>
            use_term regionalAutonomy.regionalAutonomyTerm =>
              model_word areaSystem : ObjectId := regionalAutonomy.autonomy =>
                { explanation := "在地域上适用的自治制度，不以聚居事实代替法定设立。", value := .term areaSystem }
        | NOUN "地方" =>
            model_word lawfulAreas : (List CnLaw.Semantics.Constitution.LocalOrgans.Unit) :=
              CnLaw.Semantics.Constitution.LocalOrgans.ethnicAutonomousAreasBinding.expected =>
                { explanation := "中心词指法定民族自治地方类别，不指自治机关或任何聚居地。",
                  value := .term lawfulAreas }
        , { description := "复用第三十条第三款的法定类别；不以聚居事实代替设立认定。"
            formalization := fun node =>
              model_phrase root_field classifiedAreas :
                (List CnLaw.Semantics.Constitution.LocalOrgans.Unit) :=
                autonomousAreasInState.lawfulAreas => node }
    -- AI 层级原文：动词短语｜都是中华人民共和国不可分离的部分
    | VERB
      | ADV "都" =>
          model_word root_field quantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "对每一个法定民族自治地方，而不是只对三种类别各取一个地方。",
              value := .term quantifier }
      | AUX "是"
      -- AI 层级原文：名词短语｜中华人民共和国不可分离的部分
      | NOUN
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm =>
              model_word root_field state : OrgId := stateNature.subject.id =>
                { explanation := "整体是中华人民共和国，不是具体自治机关或上一级行政区。",
                  value := .term state }
        -- AI 层级原文：形容词短语·修饰｜不可分离的
        | ADJ .adjunction
          -- AI 层级原文：形容词短语｜不可分离
          | ADJ
            | ADV "不" =>
                model_word root_field negationOfSeparability : Bool := true =>
                  { explanation := "否定「可分离」整个性质，不是否定「部分」。"
                    value := .term negationOfSeparability }
            -- AI 层级原文：动词短语｜可分离
            | VERB
              | AUX "可"
                , { explanation := "限定分离的可能性；这里不是创设行为许可。"
                    value := .fromSyntax }
              | VERB "分离" =>
                  model_word root_field separation : ObjectId := ⟨"cn.constitution.art4.territorialSeparation"⟩ =>
                    { explanation := "涉及民族自治地方与国家整体分离，不涉及内部区划依法调整。"
                      value := .term separation }
          | PART "的" []
        | NOUN "部分" =>
            model_word root_field relation : ObjectId := ⟨"cn.constitution.art4.inseparablePartOfState"⟩ =>
              { explanation := "限定民族自治地方与国家的整体部分关系，不抵消前句的法定自治。",
                value := .term relation }
      , { description := "把法定民族自治地方与国家整体相连，保留「不可」的否定，不自动生成处罚规范。"
          formalization := fun node =>
            model_phrase partOfState :
              (Option (ObjectRelation Bool (List CnLaw.Semantics.Constitution.LocalOrgans.Unit ⊕ OrgId)
                (ObjectId × ObjectId × Bool))) :=
              (if autonomousAreasInState.quantifier == .universal &&
                   autonomousAreasInState.areaCommunity == ethnicEquality.community &&
                   autonomousAreasInState.areaSystem == regionalAutonomy.autonomy then
                some ⟨fun isPart => if isPart then .inl autonomousAreasInState.classifiedAreas
                  else .inr autonomousAreasInState.state,
                  (autonomousAreasInState.relation, autonomousAreasInState.separation,
                    !autonomousAreasInState.negationOfSeparability)⟩
               else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜各民族都有使用和发展自己的语言文字的自由，都有保持或者改革自己的风俗习惯的自由。
  | S culturalFreedoms source 4 "4"
    -- AI 层级原文：名词短语｜各民族
    | NOUN
      | DET "各"
      | NOUN "民族" =>
          use_term ethnicEquality.communityTerm =>
            model_word root_field holders : ObjectId := ethnicEquality.community =>
              { explanation := "两项自由共用各民族作为主体，不限于第一、二款所称少数民族。"
                value := .term holders }
    -- AI 层级原文：动词短语｜都有使用和发展自己的语言文字的自由，都有保持或者改革自己的风俗习惯的自由
    | VERB
      -- AI 层级原文：动词短语｜都有使用和发展自己的语言文字的自由
      | VERB
        | ADV "都" =>
            model_word languageEach : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "逐一覆盖本句的各民族；本标记限定使用和发展本民族语言文字的自由。"
                value := .term languageEach }
        | VERB "有" =>
            model_word languageModality : NKind := .right =>
              { explanation := "宣示使用和发展语言文字的自由，不是强制行使。"
                value := .term languageModality }
        -- AI 层级原文：名词短语｜使用和发展自己的语言文字的自由
        | NOUN
          -- AI 层级原文：动词短语·修饰｜使用和发展自己的语言文字的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜使用和发展
            | VERB
              | VERB "使用" =>
                  model_word root_field useLanguage : ObjectId := ⟨"cn.constitution.art4.useLanguageScript"⟩ =>
                    { explanation := "语言文字自由的行动之一；不把场景限缩为第一百三十九条的诉讼。",
                      value := .term useLanguage }
              | CCONJ "和"
              | VERB "发展" .conj =>
                  model_word root_field developLanguage : ObjectId := ⟨"cn.constitution.art4.developLanguageScript"⟩ =>
                    { explanation := "与使用共用本民族自己的语言文字作为对象；不要求两个行为同一时间发生。",
                      value := .term developLanguage }
            -- AI 层级原文：名词短语｜自己的语言文字
            | NOUN
              -- AI 层级原文：名词短语·修饰｜自己的
              | NOUN .adjunction
                | PRON "自己" =>
                    model_word root_field languageOwner : ObjectId := culturalFreedoms.holders =>
                      { explanation := "逐一回指本句的各民族，不指国家或任一外部群体。",
                        value := .term languageOwner }
                | PART "的" []
              -- AI 层级原文：名词短语｜语言文字
              | NOUN
                | NOUN "语言" =>
                    model_word languageFacet : ObjectId := ⟨"cn.constitution.art4.language"⟩ =>
                      { explanation := "语言是「语言文字」整体的一个对象，不由字形或方言名称判定归属。", value := .term languageFacet }
                | NOUN "文字" =>
                    model_word writingFacet : ObjectId := ⟨"cn.constitution.art4.writing"⟩ =>
                      { explanation := "文字是同一自由的另一对象，不以同时存在对应口语为行使条件。", value := .term writingFacet }
                , { description := "「语言文字」是使用和发展的共同对象；这里不判断属于哪一个群体。"
                    formalization := fun node =>
                      model_phrase root_field languageScript : ObjectId :=
                        ⟨"cn.constitution.art4.languageScript"⟩ => node }
            | PART "的" []
          | NOUN "自由" =>
              model_word root_field languageFreedom : ObjectId := ⟨"cn.constitution.art4.languageScriptFreedom"⟩ =>
                { explanation := "自由的内容是使用与发展自己的语言文字，不因此推出个案执行程序。",
                  value := .term languageFreedom }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜都有保持或者改革自己的风俗习惯的自由
      | VERB .conj
        | ADV "都" =>
            model_word customsEach : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "逐一覆盖本句的各民族；本标记限定保持或者改革本民族风俗习惯的自由。"
                value := .term customsEach }
        | VERB "有" =>
            model_word customsModality : NKind := .right =>
              { explanation := "宣示保持或者改革风俗习惯的自由，不是强制行使。"
                value := .term customsModality }
        -- AI 层级原文：名词短语｜保持或者改革自己的风俗习惯的自由
        | NOUN
          -- AI 层级原文：动词短语·修饰｜保持或者改革自己的风俗习惯的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜保持或者改革
            | VERB
              | VERB "保持" =>
                  model_word root_field retainCustoms : ObjectId := ⟨"cn.constitution.art4.retainCustoms"⟩ =>
                    { explanation := "保持风俗习惯是自由的一种行使方式，不是一项必须保持的义务。",
                      value := .term retainCustoms }
              | CCONJ "或者"
              | VERB "改革" .conj =>
                  model_word root_field reformCustoms : ObjectId := ⟨"cn.constitution.art4.reformCustoms"⟩ =>
                    { explanation := "改革同样受本款保障，不据「或者」推定互斥或须选定单一方式。",
                      value := .term reformCustoms }
            -- AI 层级原文：名词短语｜自己的风俗习惯
            | NOUN
              -- AI 层级原文：名词短语·修饰｜自己的
              | NOUN .adjunction
                | PRON "自己" =>
                    model_word root_field customsOwner : ObjectId := culturalFreedoms.holders =>
                      { explanation := "指逐一的本民族；与前一分句的回指一致。",
                        value := .term customsOwner }
                | PART "的" []
              -- AI 层级原文：名词短语｜风俗习惯
              | NOUN
                | NOUN "风俗" =>
                    model_word customFacet : ObjectId := ⟨"cn.constitution.art4.custom"⟩ =>
                      { explanation := "风俗是共同对象中的一类，保留或改革均不强制。", value := .term customFacet }
                | NOUN "习惯" =>
                    model_word practiceFacet : ObjectId := ⟨"cn.constitution.art4.practice"⟩ =>
                      { explanation := "习惯也是共同对象的一类，不从其存在推定法律效力。", value := .term practiceFacet }
                , { description := "「风俗习惯」是保持与改革的共同对象；这里不判定某一习惯的具体内容。"
                    formalization := fun node =>
                      model_phrase root_field customaryPractice : ObjectId :=
                        ⟨"cn.constitution.art4.customaryPractice"⟩ => node }
            | PART "的" []
          | NOUN "自由" =>
              model_word root_field customsFreedom : ObjectId := ⟨"cn.constitution.art4.customsFreedom"⟩ =>
                { explanation := "第二项自由以保持或改革风俗习惯为内容，与语言文字自由分别建模。",
                  value := .term customsFreedom }
      , { description := "两次「都」分别约束自己的自由；两个「自己」均回指当前核实的同一民族。"
          formalization := fun node =>
            model_phrase freedomsFor :
              ((ObjectId → ObjectId → FactStatus) → ObjectId →
                Option (List (ObjectRelation Bool (ObjectId ⊕ (ObjectId × ObjectId))
                  (ObjectId × List ObjectId)))) :=
              (fun membership holder =>
                match membership holder culturalFreedoms.holders with
                | .undetermined => none
                | .negated => some []
                | .established =>
                  let grant := fun target property actions =>
                    (⟨fun isHolder => if isHolder then .inl holder else .inr (holder, target),
                      (property, actions)⟩ :
                      ObjectRelation Bool (ObjectId ⊕ (ObjectId × ObjectId))
                        (ObjectId × List ObjectId))
                  some (
                    (if culturalFreedoms.languageEach == .universal &&
                         culturalFreedoms.languageModality == .right &&
                         culturalFreedoms.languageOwner == culturalFreedoms.holders then
                      [grant culturalFreedoms.languageScript culturalFreedoms.languageFreedom
                        [culturalFreedoms.useLanguage, culturalFreedoms.developLanguage]]
                     else []) ++
                    (if culturalFreedoms.customsEach == .universal &&
                         culturalFreedoms.customsModality == .right &&
                         culturalFreedoms.customsOwner == culturalFreedoms.holders then
                      [grant culturalFreedoms.customaryPractice culturalFreedoms.customsFreedom
                        [culturalFreedoms.retainCustoms, culturalFreedoms.reformCustoms]]
                     else []))) =>
            model_phrase freedomForConstituent :
              ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → Option (List ObjectId)) :=
              (fun membership holder constituent =>
                let language := constituent == culturalFreedoms.languageFacet ||
                  constituent == culturalFreedoms.writingFacet
                let custom := constituent == culturalFreedoms.customFacet ||
                  constituent == culturalFreedoms.practiceFacet
                if !language && !custom then none else
                  (culturalFreedoms.freedomsFor membership holder).map fun rights =>
                    (rights.filterMap fun right =>
                      let (property, actions) := right.property
                      if (language && property == culturalFreedoms.languageFreedom) ||
                          (custom && property == culturalFreedoms.customsFreedom)
                      then some actions else none).flatten) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EthnicRelations

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

open CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.EthnicRelations

/-! Edition, scope and semantic boundary regressions for Article 4. -/
namespace CnLaw.ConstitutionArticle4Checks

private def retained : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

private def sourceSentence (edition : Edition) (ordinal : Nat) :=
  (editionFamily.reference? edition).bind fun ref =>
    CnLaw.Generated.Constitution.RetainedParagraphs.fullStopSentenceAt? ref 4 1 ordinal

#guard retained.all fun edition =>
  let rows := article4.reviewProjection.sentences.filter fun row =>
    row.source.provision.paragraph == "1" &&
    (editionFamily.reference? edition).any fun e => e.key == row.source.provision.edition
  ([0, 1, 2].filterMap (sourceSentence edition ·)) == rows.map (·.source)

#guard (sourceSentence .amended2018 3).isNone
#guard (sourceSentence .amended1980 1).isNone

private def relationQualities (e : Edition) :=
  (protectionAndRelations.modelAt e).map fun model => model.expected.2.2.2.2.2

#guard retained.all fun era =>
  relationQualities era == some ([protectionAndRelations.equal, protectionAndRelations.unity,
    protectionAndRelations.aid] ++
    (if era == .amended2018 then [protectionAndRelations.harmony] else []))

#guard (protectionAndRelations.modelAt .amended2018).any fun model =>
  let (state, (act, groups, scope, goods), (actions, communities, relations, _)) := model.expected
  state == ethnicEquality.state && act == protectionAndRelations.protect &&
  groups == protectionAndRelations.minority && scope == protectionAndRelations.lawful &&
  goods == [protectionAndRelations.rights, protectionAndRelations.interests] &&
  actions == [protectionAndRelations.maintain, protectionAndRelations.develop] &&
  communities == ethnicEquality.community && relations == protectionAndRelations.relation

-- The corpus excerpt must be exactly the one selected by the retained tree.
#guard (ArticleSentence.atRetainedTreeWith? `wrong editionFamily
  protectionAndRelations.retainedSyntax
  (fun edition => (protectionAndRelations.readingAt edition).map fun r =>
    { r with source := (sourceSentence edition 0).getD r.source })
  protectionAndRelations.retainedSource.evaluate .amended2018).isNone

private def prohibitions := ethnicConductBans.model.expected

#guard prohibitions.targetedRule.activeStatus
  (.established, .established, .established, .negated) == .established
#guard prohibitions.targetedRule.activeStatus
  (.established, .established, .negated, .established) == .established
#guard prohibitions.targetedRule.activeStatus
  (.established, .undetermined, .established, .negated) == .undetermined
#guard prohibitions.targetedRule.activeStatus
  (.negated, .established, .established, .established) == .negated
#guard prohibitions.divisionRule.activeStatus
  (.established, .established, .negated) == .established
#guard prohibitions.divisionRule.activeStatus
  (.established, .negated, .established) == .established
#guard prohibitions.divisionRule.activeStatus
  (.established, .undetermined, .negated) == .undetermined
#guard prohibitions.divisionRule.activeStatus
  (.established, .negated, .negated) == .negated
#guard match prohibitions.divisionRule.conclusion (.established, .negated, .established) with
  | .ok .prohibition => true
  | _ => false

#guard minorityDevelopment.model.expected.state == ethnicEquality.state
#guard minorityDevelopment.model.expected.groups == protectionAndRelations.minority
#guard minorityDevelopment.model.expected.economic != minorityDevelopment.model.expected.cultural

private def rows := article4.reviewProjection.sentences
#guard rows.length == 42
#guard retained.all fun edition =>
  let actual := rows.filter fun row =>
    (editionFamily.reference? edition).any fun e => row.source.provision.edition == e.key
  actual.map (·.source.provision.paragraph) == ["1", "1", "1", "2", "3", "3", "4"] &&
  actual.all (fun row => String.join row.tree.tokens == row.source.quotation)

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  row.tree.subtrees.any fun node => String.join ((PhraseStructure.Tree.terminals node).map (·.2)) == whole &&
    parts.all (fun part => node.children.any fun child => String.join ((PhraseStructure.Tree.terminals child).map (·.2)) == part)

#guard (rows.filter (fun row => row.source.provision.paragraph == "2")).all fun row =>
  childrenHave row row.source.quotation ["根据各少数民族的特点和需要", "帮助各少数民族地区加速经济和文化的发展"] &&
  childrenHave row "加速经济和文化的发展" ["加速", "经济和文化的发展"] &&
  childrenHave row "经济和文化的发展" ["经济和文化的", "发展"]

#guard (rows.filter (fun row => row.source.provision.paragraph == "4")).all fun row =>
  childrenHave row "都有使用和发展自己的语言文字的自由" ["都", "有", "使用和发展自己的语言文字的自由"] &&
  childrenHave row "都有保持或者改革自己的风俗习惯的自由" ["都", "有", "保持或者改革自己的风俗习惯的自由"] &&
  childrenHave row "自己的语言文字" ["自己的", "语言文字"] &&
  childrenHave row "自己的风俗习惯" ["自己的", "风俗习惯"]

open CnLaw.Semantics.Constitution.LocalOrgans (Unit autonomousOrganRole)
private def autonomy := regionalAutonomy.model.expected
private def constituentState := autonomousAreasInState.model.expected
#guard (ethnicEquality.equalStandingFor
  (fun _ category => if category == ethnicEquality.community then .established else .undetermined)
  ⟨"test.groupA"⟩).any (fun relation =>
    relation.subject == ⟨"test.groupA"⟩ && relation.property == ethnicEquality.relation)
#guard (ethnicEquality.equalStandingFor (fun _ _ => .undetermined) ⟨"test.groupA"⟩).isNone
#guard (autonomousAreasInState.partOfState).any (fun relation =>
  relation.participants true == .inl constituentState.classifiedAreas &&
  relation.participants false == .inr constituentState.state &&
  relation.property == (constituentState.relation, autonomousAreasInState.separation, false))
#guard constituentState.state == ethnicEquality.state
#guard constituentState.classifiedAreas ==
  [Unit.autonomousRegion, Unit.autonomousPrefecture, Unit.autonomousCounty]
#guard !(constituentState.classifiedAreas.contains Unit.ethnicTownship)
#guard autonomy.organRole == autonomousOrganRole.expected
#guard autonomy.establish != autonomy.autonomyPower
-- The territorial argument is a locus, not the organizational authority.
#guard regionalAutonomy.autonomyAtPlace.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  [(.inl autonomy.place, .inr (.inl autonomy.autonomy), autonomy.implement),
   (.inl autonomy.place, .inr (.inr autonomy.organRole), autonomy.establish),
   (.inl autonomy.place, .inr (.inl autonomy.autonomyPower), autonomy.exercise)]

#guard minorityDevelopment.assistance.participants true == .inl minorityDevelopment.state
#guard minorityDevelopment.assistance.participants false == .inr minorityDevelopment.beneficiaries
#guard minorityDevelopment.assistance.property ==
  (minorityDevelopment.assist, protectionAndRelations.minority,
    [minorityDevelopment.features, minorityDevelopment.needs])
#guard minorityDevelopment.developmentPurpose.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  [(.inl minorityDevelopment.beneficiaries, .inr minorityDevelopment.economic,
    (minorityDevelopment.speedUp, minorityDevelopment.development)),
   (.inl minorityDevelopment.beneficiaries, .inr minorityDevelopment.cultural,
    (minorityDevelopment.speedUp, minorityDevelopment.development))]


#guard ethnicConductBans.targetedStatus .established (fun key =>
  if key == ethnicConductBans.protectedCommunity || key == ethnicConductBans.discrimination
  then .established else .negated) == .established
#guard ethnicConductBans.targetedStatus .established (fun key =>
  if key == ethnicConductBans.protectedCommunity then .established
  else if key == ethnicConductBans.discrimination then .undetermined else .negated) == .undetermined
#guard ethnicConductBans.targetedStatus .established (fun key =>
  if key == ethnicConductBans.protectedCommunity || key == ethnicConductBans.causing
  then .established else .negated) == .negated
#guard ethnicConductBans.divisionStatus .established (fun key object =>
  if key == ethnicConductBans.causing && object == ethnicConductBans.divisionTarget
  then .established else .negated) == .established
#guard ethnicConductBans.divisionStatus .established (fun key object =>
  if key == ethnicConductBans.causing && object == ethnicConductBans.unityTarget
  then .established else .negated) == .negated
#guard ethnicConductBans.divisionStatus .established (fun key _ =>
  if key == ethnicConductBans.discrimination then .established else .negated) == .negated

private def freedoms := culturalFreedoms.model.expected
#guard freedoms.languageOwner == freedoms.holders && freedoms.customsOwner == freedoms.holders
#guard freedoms.languageFreedom != freedoms.customsFreedom
#guard freedoms.useLanguage != freedoms.developLanguage
#guard freedoms.retainCustoms != freedoms.reformCustoms

private def terms (entries : List CnLaw.Syntax.Terminology.Entry) :=
  (entries.filter (·.declaresTerm)).map (·.spelling)

#guard (terms ethnicEquality.termEntries).contains "民族"
#guard (terms (protectionAndRelations.termOccurrencesAt .enacted1982)).contains "少数民族"
#guard (terms ethnicConductBans.termEntries).contains "民族团结"
#guard (terms ethnicConductBans.termEntries).contains "民族分裂"
#guard !(terms ethnicConductBans.termEntries).contains "分裂"
#guard ["区域自治", "自治机关", "自治权"].all (terms regionalAutonomy.termEntries).contains
#guard !(terms regionalAutonomy.termEntries).contains "自治"
#guard (terms autonomousAreasInState.termEntries).contains "民族自治地方"

-- Same subject category, but separate holders and their own objects.
private def freedomEndpoints (holder : CnLaw.Objects.ObjectId) :=
  (culturalFreedoms.freedomsFor
      (fun h category => if h == holder && category == freedoms.holders then .established else .undetermined) holder).map (·.map fun r =>
    (r.participants true, r.participants false, r.property))

#guard freedomEndpoints ⟨"test.groupA"⟩ == some [
  (.inl ⟨"test.groupA"⟩, .inr (⟨"test.groupA"⟩, culturalFreedoms.languageScript),
    (freedoms.languageFreedom, [freedoms.useLanguage, freedoms.developLanguage])),
  (.inl ⟨"test.groupA"⟩, .inr (⟨"test.groupA"⟩, culturalFreedoms.customaryPractice),
    (freedoms.customsFreedom, [freedoms.retainCustoms, freedoms.reformCustoms]))]
#guard (freedomEndpoints ⟨"test.groupB"⟩).any (·.all fun (_, target, _) =>
  target.getRight?.any (·.1 == ⟨"test.groupB"⟩))
#guard (culturalFreedoms.freedomsFor (fun _ _ => .undetermined) ⟨"test.groupA"⟩).isNone
#guard (culturalFreedoms.freedomsFor (fun _ _ => .negated) ⟨"test.groupA"⟩).any List.isEmpty

private def constituentQuery := culturalFreedoms.freedomForConstituent
private def knownGroup : CnLaw.Objects.ObjectId := ⟨"test.groupC"⟩
#guard [culturalFreedoms.languageFacet, culturalFreedoms.writingFacet].all (fun key =>
  constituentQuery (fun _ _ => .established) knownGroup key ==
    some [freedoms.useLanguage, freedoms.developLanguage])
#guard [culturalFreedoms.customFacet, culturalFreedoms.practiceFacet].all (fun key =>
  constituentQuery (fun _ _ => .established) knownGroup key ==
    some [freedoms.retainCustoms, freedoms.reformCustoms])
#guard constituentQuery (fun _ _ => .undetermined) knownGroup culturalFreedoms.writingFacet == none
#guard constituentQuery (fun _ _ => .established) knownGroup ⟨"foreign-facet"⟩ == none

end CnLaw.ConstitutionArticle4Checks
CNLAW-END-TESTS -/
