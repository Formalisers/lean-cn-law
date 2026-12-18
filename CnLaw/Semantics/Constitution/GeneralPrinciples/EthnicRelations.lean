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
          -- AI 层级原文：定语｜各少数民族的
          | NOUN .adjunction
            | DET "各"
            | NOUN "少数民族" =>
                model_word minority : ObjectId := ⟨"cn.constitution.art4.ethnicMinorities"⟩
                  at_slot ⟨`minority, .modifier⟩ =>
                  { explanation := "限定受保障权利及利益的归属，不列举或推定民族分类或人口比例。", value := .term minority }
            | PART "的" []
          -- AI 层级原文：定语｜合法的
          | ADJ .adjunction
            | ADJ "合法" =>
                model_word lawful : ObjectId := ⟨"cn.constitution.art4.lawful"⟩
                  at_slot ⟨`lawful, .modifier⟩ =>
                  { explanation := "同时限定权利和利益，具体合法性须由相应法源和事实判断。", value := .term lawful }
            | PART "的" []
          -- AI 层级原文：并列名词短语｜权利和利益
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
        -- AI 层级原文：并列动词短语｜维护和发展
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
          -- AI 层级原文：定语｜各民族的
          | NOUN .adjunction
            | DET "各"
            | NOUN "民族" =>
                model_word community : ObjectId := ethnicEquality.community
                  at_slot ⟨`community, .modifier⟩ =>
                  { explanation := "复用本款首句民族对象；这里指各民族之间的关系，并不限于少数民族。", value := .term community }
            | PART "的" []
          -- AI 层级原文：定语｜平等、团结、互助
          | NOUN .adjunction
            | ADJ "平等" =>
                model_word equal : ObjectId := ethnicEquality.relation
                  at_slot ⟨`equal, .coordination⟩ =>
                  { explanation := "复用首句平等概念；在这里是国家维护和发展关系的性质之一。", value := .term equal }
            | ([node_version retained_from .enacted1982 through .amended2004 =>
                  (| NOUN
                    | PUNCT "、"),
                node_version retained_from .amended2018 absent])
            | NOUN "团结" .conj =>
                model_word unity : ObjectId := ⟨"cn.constitution.art4.ethnicUnity"⟩
                  at_slot ⟨`unity, .coordination⟩ =>
                  { explanation := "团结是各版均保留的关系性质。", value := .term unity }
            | ([node_version retained_from .enacted1982 through .amended2004 =>
                  (| NOUN
                    | PUNCT "、"),
                node_version retained_from .amended2018 absent])
            | NOUN "互助" .conj =>
                model_word aid : ObjectId := ⟨"cn.constitution.art4.mutualAssistance"⟩
                  at_slot ⟨`aid, .coordination⟩ =>
                  { explanation := "互助与平等、团结并列，不推定某项具体给付义务。", value := .term aid }
            | ([node_version retained_from .enacted1982 through .amended2004 absent,
                node_version retained_from .amended2018 =>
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

end CnLaw.Semantics.Constitution.EthnicRelations
