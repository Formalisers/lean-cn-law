import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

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
      | DET "各" =>
          model_word root_field quantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "覆盖本句范围内的各民族，不按民族大小作例外。", value := .term quantifier }
      | NOUN "民族" =>
          model_word root_field community : ObjectId := ⟨"cn.constitution.art4.ethnicCommunities"⟩ =>
            { explanation := "以民族为平等关系的对象，不在本句定义民族身份、成员或识别规则。", value := .term community }
    -- AI 层级原文：形容词短语｜一律平等
    | ADJ
      | ADV "一律"
      | ADJ "平等" =>
          model_word root_field relation : ObjectId := ⟨"cn.constitution.art4.equalStanding"⟩ =>
            { explanation := "确立不区分民族的平等原则，不据此列举所有具体权利或认定某个人的民族归属。", value := .term relation }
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
            | NOUN "少数民族" =>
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
            | DET "任何"
            | NOUN "民族" =>
                model_word root_field protectedCommunity : ObjectId := ethnicEquality.community =>
                  { explanation := "适用对象不因少数民族身份而限缩；具体受对象是否落入范围仍须查证。",
                    value := .term protectedCommunity }
          | PART "的" []
        -- AI 层级原文：名词短语｜歧视和压迫
        | NOUN
          | NOUN "歧视" =>
              model_word root_field discrimination : ObjectId := ⟨"cn.constitution.art4.discrimination"⟩ =>
                { explanation := "歧视是本句单列的一种行为，不用另一个行为的发生补证。",
                  value := .term discrimination }
          | CCONJ "和"
          | NOUN "压迫" .conj =>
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
                effect := .prohibition } => node }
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
              | VERB "破坏" =>
                  model_word root_field undermining : ObjectId := ⟨"cn.constitution.art4.undermineEthnicUnity"⟩ =>
                    { explanation := "破坏的宾语在此是民族团结，不因同字复用第一条的行为解释。",
                      value := .term undermining }
              -- AI 层级原文：名词短语｜民族团结
              | NOUN
                | NOUN "民族"
                | NOUN "团结" =>
                    model_word root_field unityTarget : ObjectId := protectionAndRelations.unity =>
                      { explanation := "复用前一句的团结概念并把它放在行为的对象位置。",
                        value := .term unityTarget }
            | CCONJ "和"
            -- AI 层级原文：动词短语｜制造民族分裂
            | VERB .conj
              | VERB "制造" =>
                  model_word root_field causing : ObjectId := ⟨"cn.constitution.art4.causeEthnicDivision"⟩ =>
                    { explanation := "另一分支的动作，不要求先发生前一分支。",
                      value := .term causing }
              -- AI 层级原文：名词短语｜民族分裂
              | NOUN
                | NOUN "民族"
                | NOUN "分裂" =>
                    model_word root_field divisionTarget : ObjectId := ⟨"cn.constitution.art4.ethnicDivision"⟩ =>
                      { explanation := "限定「制造」的对象；不从「团结未证实」推出分裂。",
                        value := .term divisionTarget }
          | PART "的" []
        | NOUN "行为"
      , { description := "同一待核行为构成破坏民族团结或制造民族分裂即落入此项；不认定制裁。",
          formalization := fun node =>
            model_phrase root_field divisionRule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (force, undermines, causes) => force.and (undermines.or causes)
                blocked := fun _ => .negated
                effect := .prohibition } => node }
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
        | NOUN "少数民族"
        | NOUN "地区" =>
            model_word root_field beneficiaries : ObjectId := ⟨"cn.constitution.art4.ethnicMinorityAreas"⟩ =>
              { explanation := "帮助面向少数民族地区，不等同于第三款或第三十条列明的民族自治地方。",
                value := .term beneficiaries }
      -- AI 层级原文：动词短语｜加速经济和文化的发展
      | VERB
        | VERB "加速"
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
          | NOUN "发展"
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
              model_word root_field groups : ObjectId := protectionAndRelations.minority =>
                { explanation := "聚居关系的群体端；单凭本款不定义其身份。",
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
        | VERB "实行"
        -- AI 层级原文：名词短语｜区域自治
        | NOUN
          | NOUN "区域"
          | NOUN "自治" =>
              model_word root_field autonomy : ObjectId := ⟨"cn.constitution.art4.regionalAutonomy"⟩ =>
                { explanation := "在符合本款所述条件的地方实行的制度；三个谓语并列而非三个定义。",
                  value := .term autonomy }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜设立自治机关
      | VERB .conj
        | VERB "设立" =>
            model_word root_field establish : ObjectId := ⟨"cn.constitution.art4.establishAutonomousOrgans"⟩ =>
              { explanation := "表示组织设置，不由本款推定设立程序或任命权限。",
                value := .term establish }
        -- AI 层级原文：名词短语｜自治机关
        | NOUN
          | NOUN "自治"
          | NOUN "机关" =>
              model_word root_field organRole : OrgType :=
                CnLaw.Semantics.Constitution.LocalOrgans.autonomousOrganRole.expected =>
                { explanation := "组成由第一百一十二条的模型给出；这是法定组织角色，不是第三个独立机关。",
                  value := .term organRole }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜行使自治权
      | VERB .conj
        | VERB "行使"
        -- AI 层级原文：名词短语｜自治权
        | NOUN
          | NOUN "自治"
          | NOUN "权" =>
              model_word root_field autonomyPower : ObjectId := ⟨"cn.constitution.art4.autonomyPower"⟩ =>
                { explanation := "自治权是行使的对象；具体权限、机关和方式仍须依据有关条文。",
                  value := .term autonomyPower }
    | PUNCT "。"

  -- AI 层级原文：句子｜各民族自治地方都是中华人民共和国不可分离的部分。
  | S autonomousAreasInState source 4 "3"
    -- AI 层级原文：名词短语｜各民族自治地方
    | NOUN
      | DET "各"
      -- AI 层级原文：名词短语｜民族自治地方
      | NOUN
        | NOUN "民族"
        | NOUN "自治"
        | NOUN "地方" =>
            model_word root_field classifiedAreas :
              (List CnLaw.Semantics.Constitution.LocalOrgans.Unit) :=
              CnLaw.Semantics.Constitution.LocalOrgans.ethnicAutonomousAreasBinding.expected =>
              { explanation := "第三十条第三款列出的民族自治地方类别；不以少数民族聚居事实直接代替法定分类。",
                value := .term classifiedAreas }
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
          | ADV "不"
          | AUX "可"
          | VERB "分离"
          | PART "的" []
        | NOUN "部分" =>
            model_word root_field relation : ObjectId := ⟨"cn.constitution.art4.inseparablePartOfState"⟩ =>
              { explanation := "限定民族自治地方与国家的整体部分关系，不抵消前句的法定自治。",
                value := .term relation }
    | PUNCT "。"

  -- AI 层级原文：句子｜各民族都有使用和发展自己的语言文字的自由，都有保持或者改革自己的风俗习惯的自由。
  | S culturalFreedoms source 4 "4"
    -- AI 层级原文：名词短语｜各民族
    | NOUN
      | DET "各"
      | NOUN "民族" =>
          model_word root_field holders : ObjectId := ethnicEquality.community =>
            { explanation := "两项自由共用各民族作为主体，不限于第一、二款所称少数民族。",
              value := .term holders }
    -- AI 层级原文：动词短语｜都有使用和发展自己的语言文字的自由，都有保持或者改革自己的风俗习惯的自由
    | VERB
      -- AI 层级原文：动词短语｜都有使用和发展自己的语言文字的自由
      | VERB
        | ADV "都"
        | VERB "有"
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
                | NOUN "语言"
                | NOUN "文字"
            | PART "的" []
          | NOUN "自由" =>
              model_word root_field languageFreedom : ObjectId := ⟨"cn.constitution.art4.languageScriptFreedom"⟩ =>
                { explanation := "自由的内容是使用与发展自己的语言文字，不因此推出个案执行程序。",
                  value := .term languageFreedom }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜都有保持或者改革自己的风俗习惯的自由
      | VERB .conj
        | ADV "都"
        | VERB "有"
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
                | NOUN "风俗"
                | NOUN "习惯"
            | PART "的" []
          | NOUN "自由" =>
              model_word root_field customsFreedom : ObjectId := ⟨"cn.constitution.art4.customsFreedom"⟩ =>
                { explanation := "第二项自由以保持或改革风俗习惯为内容，与语言文字自由分别建模。",
                  value := .term customsFreedom }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EthnicRelations
