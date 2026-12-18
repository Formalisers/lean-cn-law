import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

/-!
# 宪法总纲：集体经济与农村劳动者的经营权

农村经济的分类及经营体制有沿革；有权经营和饲养的句子在 1999 年顺移，
正文不变。区分权利资格、依法限定的活动、具体权属、组织成员身份和国家
对集体经济的保障与促进；不由本条直接认定登记或个案审批。
-/

namespace CnLaw.Semantics.Constitution.CollectiveEconomy

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

formalized_article article8
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜农村集体经济组织实行家庭承包经营为基础、统分结合的双层经营体制。
  | S ruralOperatingSystem source 8 "1" retained_from .amended1999
    -- AI 层级原文：名词短语｜农村集体经济组织
    | NOUN
      | NOUN "农村"
      | NOUN "集体"
      | NOUN "经济"
      | NOUN "组织" =>
          model_word root_field actor : ObjectId := ⟨"cn.constitution.art8.ruralCollectiveEconomicOrganization"⟩ =>
            { explanation := "农村集体经济组织是本句主体；不以本句确认某个组织的成员或法人登记。",
              value := .term actor }
    -- AI 层级原文：动词短语｜实行家庭承包经营为基础、统分结合的双层经营体制
    | VERB
      | VERB "实行"
      -- AI 层级原文：名词短语｜家庭承包经营为基础、统分结合的双层经营体制
      | NOUN
        -- AI 层级原文：动词短语·修饰｜家庭承包经营为基础、统分结合的
        | VERB .adjunction
          -- AI 层级原文：从句｜家庭承包经营为基础
          | S
            -- AI 层级原文：名词短语｜家庭承包经营
            | NOUN
              | NOUN "家庭"
              | VERB "承包"
              | NOUN "经营" =>
                  model_word root_field householdOperation : ObjectId := ⟨"cn.constitution.art8.householdContractOperation"⟩ =>
                    { explanation := "家庭承包经营是双层体制的基础，不等于把集体所有变为家庭所有。",
                      value := .term householdOperation }
            | AUX "为"
            | NOUN "基础"
          | PUNCT "、" []
          -- AI 层级原文：动词短语｜统分结合
          | VERB .conj
            | VERB "统"
            | VERB "分"
            | VERB "结合" =>
                model_word root_field integration : ObjectId := ⟨"cn.constitution.art8.integratedCollectiveAndSeparateOperation"⟩ =>
                  { explanation := "统与分结合是同一双层体制的另一特征，不另建第三层。",
                    value := .term integration }
          | PART "的" []
        -- AI 层级原文：名词短语｜双层经营体制
        | NOUN
          | ADJ "双层"
          | NOUN "经营"
          | NOUN "体制" =>
              model_word root_field system : ObjectId := ⟨"cn.constitution.art8.twoTierOperation"⟩ =>
                { explanation := "中心词共同承接前面两项规定；本句不决定某项承包合同。",
                  value := .term system }
    | PUNCT "。"

  -- AI 层级原文：句子｜农村人民公社、农业生产合作社和其他生产、供销、信用、消费等各种形式的合作经济，是社会主义劳动群众集体所有制经济。
  | S ruralCooperatives source
      (open ruralCooperatives in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let newer := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1999).contains edition
            let source ← CnLaw.Generated.Constitution.RetainedParagraphs.fullStopSentenceAt? ref 8 1
              (if newer then 1 else 0)
            return {
              source := source
              methods := [.literal]
              conclusion := "按版列举的农村合作经济属于社会主义劳动群众集体所有制经济。"
              scopeNote := "1993 年改写前置对象，1999 年分设经营体制条句；「等」不封闭合作形式。"
            },
         fun _ tree => do
            let communes ← communesAtNode tree
            let cooperatives ← cooperativesAtNode tree
            let household ← responsibilityAtNode tree
            let [production, supply, credit, consumption, forms, category] ←
              [productionAtNode, supplyAtNode, creditAtNode, consumptionAtNode, formsAtNode, categoryAtNode].mapM
                (fun read => (read tree).join) | none
            return ([communes, cooperatives, household].filterMap id,
              [production, supply, credit, consumption], forms, category)⟩)
    -- AI 层级原文：名词短语｜农村人民公社、农业生产合作社和其他生产、供销、信用、消费等各种形式的合作经济
    | NOUN
      | ([node_version retained_from .enacted1982 through .amended1988 =>
            -- AI 层级原文：名词短语｜农村人民公社、农业生产合作社和其他
            (| NOUN
              | NOUN "农村"
              | NOUN "人民公社" =>
                  model_word communes : ObjectId := ⟨"cn.constitution.art8.ruralPeopleCommunes"⟩
                    at_slot ⟨`communes, .nominal⟩ =>
                    { explanation := "只在早期原文列入；不把它回填到改文后的经营体制。",
                      value := .term communes }
              | PUNCT "、"
              | NOUN "农业生产合作社" =>
                  model_word cooperatives : ObjectId := ⟨"cn.constitution.art8.agriculturalProductionCooperatives"⟩
                    at_slot ⟨`cooperatives, .nominal⟩ =>
                    { explanation := "早期原文明确列举的组织形态。", value := .term cooperatives }
              | CCONJ "和"
              | DET "其他"),
          node_version retained_from .amended1993 through .amended1993 =>
            -- AI 层级原文：名词短语｜农村中的家庭联产承包为主的责任制和
            (| NOUN
              | NOUN "农村"
              | ADP "中"
              | PART "的"
              | NOUN "家庭"
              | VERB "联产"
              | VERB "承包"
              | AUX "为"
              | NOUN "主"
              | PART "的"
              | NOUN "责任制" =>
                  model_word responsibility : ObjectId := ⟨"cn.constitution.art8.householdContractResponsibility"⟩
                    at_slot ⟨`responsibility, .nominal⟩ =>
                    { explanation := "1993 年原句并列提及的责任制，不替代 1999 年另成一句的双层经营体制。",
                      value := .term responsibility }
              | CCONJ "和"),
          node_version retained_from .amended1999 =>
            -- AI 层级原文：名词短语｜农村中的
            (| NOUN
              | NOUN "农村"
              | ADP "中"
              | PART "的")])
      -- AI 层级原文：名词短语｜生产、供销、信用、消费等各种形式的合作经济
      | NOUN
        -- AI 层级原文：名词短语·修饰｜生产、供销、信用、消费等各种形式的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜生产、供销、信用、消费等各种形式
          | NOUN
            | NOUN "生产" =>
                model_word production : ObjectId := ⟨"cn.constitution.art8.productionCooperation"⟩
                  at_slot ⟨`production, .coordination⟩ =>
                  { explanation := "列举的合作经济形式之一。", value := .term production }
            | PUNCT "、" []
            | NOUN "供销" .conj =>
                model_word supply : ObjectId := ⟨"cn.constitution.art8.supplyCooperation"⟩
                  at_slot ⟨`supply, .coordination⟩ =>
                  { explanation := "列举的合作经济形式之一。", value := .term supply }
            | PUNCT "、" []
            | NOUN "信用" .conj =>
                model_word credit : ObjectId := ⟨"cn.constitution.art8.creditCooperation"⟩
                  at_slot ⟨`credit, .coordination⟩ =>
                  { explanation := "列举的合作经济形式之一。", value := .term credit }
            | PUNCT "、" []
            | NOUN "消费" .conj =>
                model_word consumption : ObjectId := ⟨"cn.constitution.art8.consumerCooperation"⟩
                  at_slot ⟨`consumption, .coordination⟩ =>
                  { explanation := "列举的合作经济形式之一。", value := .term consumption }
            | PART "等" []
            | DET "各种"
            | NOUN "形式"
          | PART "的" []
        | NOUN "合作"
        | NOUN "经济" =>
            model_word forms : ObjectId := ⟨"cn.constitution.art8.ruralCooperativeEconomy"⟩
              at_slot ⟨`forms, .nominal⟩ =>
              { explanation := "「等」表明形式列举开放，未列明不等于不属于合作经济。",
                value := .term forms }
    | PUNCT "，"
    | AUX "是"
    -- AI 层级原文：名词短语｜社会主义劳动群众集体所有制经济
    | NOUN
      | NOUN "社会主义"
      -- AI 层级原文：名词短语·修饰｜劳动群众集体所有制
      | NOUN .adjunction
        | NOUN "劳动群众"
        | NOUN "集体"
        | NOUN "所有制" =>
            model_word category : ObjectId := publicOwnershipFoundation.collectiveOwnership
              at_slot ⟨`category, .modifier⟩ =>
              { explanation := "引用第六条的劳动群众集体所有制；在本句作为被分类经济的所有制性质。",
                value := .term category }
      | NOUN "经济"
    | PUNCT "。"

  -- AI 层级原文：句子｜参加农村集体经济组织的劳动者，有权在法律规定的范围内经营自留地、自留山、家庭副业和饲养自留畜。
  | S boundedRuralRights source 8 "1"
    -- AI 层级原文：名词短语｜参加农村集体经济组织的劳动者
    | NOUN
      -- AI 层级原文：动词短语·修饰｜参加农村集体经济组织的
      | VERB .adjunction
        | VERB "参加" =>
            model_word root_field participates : ObjectId := ⟨"cn.constitution.art8.participatesInRuralCollective"⟩ =>
              { explanation := "与农村集体经济组织的参加关系，不当然等同现行法上的登记成员身份。",
                value := .term participates }
        -- AI 层级原文：名词短语｜农村集体经济组织
        | NOUN
          | NOUN "农村"
          | NOUN "集体"
          | NOUN "经济"
          | NOUN "组织"
        | PART "的" []
      | NOUN "劳动者" =>
          model_word root_field holder : ObjectId := ⟨"cn.constitution.art8.participatingRuralWorker"⟩ =>
            { explanation := "权利主体是满足修饰条件的劳动者，不是任意农村居住人。",
              value := .term holder }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜有权在法律规定的范围内经营自留地、自留山、家庭副业和饲养自留畜
    | VERB
      | VERB "有权" =>
          model_word root_field modality : NKind := .right =>
            { explanation := "权利覆盖列举的经营和饲养活动，且受共同范围限制。",
              value := .term modality }
      -- AI 层级原文：动词短语｜在法律规定的范围内经营自留地、自留山、家庭副业和饲养自留畜
      | VERB
        -- AI 层级原文：介词短语·修饰｜在法律规定的范围内
        | ADP .adjunction
          | ADP "在"
          -- AI 层级原文：名词短语｜法律规定的范围
          | NOUN
            -- AI 层级原文：动词短语·修饰｜法律规定的
            | VERB .adjunction
              | NOUN "法律"
              | VERB "规定"
              | PART "的" []
            | NOUN "范围"
          | ADP "内"
          , { description := "同一法定范围限定经营与饲养；不另猜许可或禁止。",
              adjunctDistribution := .distributive }
        -- AI 层级原文：动词短语｜经营自留地、自留山、家庭副业和饲养自留畜
        | VERB
          -- AI 层级原文：动词短语｜经营自留地、自留山、家庭副业
          | VERB
            | VERB "经营" =>
                model_word root_field operate : ObjectId := ⟨"cn.constitution.art8.householdOperation"⟩ =>
                  { explanation := "本谓语管辖前三个对象，不把饲养归作家庭副业。",
                    value := .term operate }
            -- AI 层级原文：名词短语｜自留地、自留山、家庭副业
            | NOUN
              | NOUN "自留地" =>
                  model_word root_field land : ObjectId := ⟨"cn.constitution.art8.retainedPlot"⟩ =>
                    { explanation := "经营的对象之一；不从经营权推出土地所有权。",
                      value := .term land }
              | PUNCT "、" []
              | NOUN "自留山" .conj =>
                  model_word root_field hill : ObjectId := ⟨"cn.constitution.art8.retainedHill"⟩ =>
                    { explanation := "与自留地分别列入经营范围。", value := .term hill }
              | PUNCT "、" []
              -- AI 层级原文：名词短语｜家庭副业
              | NOUN .conj
                | NOUN "家庭"
                | NOUN "副业" =>
                    model_word root_field sideline : ObjectId := ⟨"cn.constitution.art8.householdSideline"⟩ =>
                      { explanation := "经营的第三个对象，不把它解释为无限范围的营业权。",
                        value := .term sideline }
          | CCONJ "和"
          -- AI 层级原文：动词短语｜饲养自留畜
          | VERB .conj
            | VERB "饲养" =>
                model_word root_field raise : ObjectId := ⟨"cn.constitution.art8.raiseRetainedLivestock"⟩ =>
                  { explanation := "另一谓语；专门作用于后接自留畜。", value := .term raise }
            | NOUN "自留畜" =>
                model_word root_field livestock : ObjectId := ⟨"cn.constitution.art8.retainedLivestock"⟩ =>
                  { explanation := "饲养的对象；该权利也受法律规定范围限制。",
                    value := .term livestock }
      , { description := "适用法源、主体条件、经核的法定范围和所列活动都须明确。",
          formalization := fun node =>
            model_phrase root_field rule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus)
                NKind FactStatus) :=
              { applies := fun (inForce, eligible, withinLaw, coveredActivity) =>
                  FactStatus.all [inForce, eligible, withinLaw, coveredActivity]
                blocked := fun _ => .negated
                effect := .right } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜城镇中的手工业、工业、建筑业、运输业、商业、服务业等行业的各种形式的合作经济，都是社会主义劳动群众集体所有制经济。
  | S urbanCooperatives source 8 "2"
    -- AI 层级原文：名词短语｜城镇中的手工业、工业、建筑业、运输业、商业、服务业等行业的各种形式的合作经济
    | NOUN
      -- AI 层级原文：名词短语·修饰｜城镇中的
      | NOUN .adjunction
        | NOUN "城镇" =>
            model_word root_field urban : ObjectId := ⟨"cn.constitution.art8.urbanArea"⟩ =>
              { explanation := "限定本款分类的城镇语境；不把乡村的旧称或单位类型套入。",
                value := .term urban }
        | ADP "中"
        | PART "的" []
      -- AI 层级原文：名词短语·修饰｜手工业、工业、建筑业、运输业、商业、服务业等行业的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜手工业、工业、建筑业、运输业、商业、服务业等行业
        | NOUN
          | NOUN "手工业" =>
              model_word root_field handicrafts : ObjectId := ⟨"cn.constitution.art8.handicrafts"⟩ =>
                { explanation := "城镇合作经济例示涉及的行业之一。", value := .term handicrafts }
          | PUNCT "、" []
          | NOUN "工业" .conj =>
              model_word root_field industry : ObjectId := ⟨"cn.constitution.art8.industry"⟩ =>
                { explanation := "与手工业等分别列举。", value := .term industry }
          | PUNCT "、" []
          | NOUN "建筑业" .conj =>
              model_word root_field construction : ObjectId := ⟨"cn.constitution.art8.construction"⟩ =>
                { explanation := "建筑行业中的合作经济是该分类的例子。", value := .term construction }
          | PUNCT "、" []
          | NOUN "运输业" .conj =>
              model_word root_field transport : ObjectId := ⟨"cn.constitution.art8.transport"⟩ =>
                { explanation := "运输行业中的合作经济是该分类的例子。", value := .term transport }
          | PUNCT "、" []
          | NOUN "商业" .conj =>
              model_word root_field commerce : ObjectId := ⟨"cn.constitution.art8.commerce"⟩ =>
                { explanation := "商业行业中的合作经济是该分类的例子。", value := .term commerce }
          | PUNCT "、" []
          | NOUN "服务业" .conj =>
              model_word root_field services : ObjectId := ⟨"cn.constitution.art8.services"⟩ =>
                { explanation := "服务行业中的合作经济是该分类的例子。", value := .term services }
          | PART "等" []
          | NOUN "行业"
        | PART "的" []
      -- AI 层级原文：名词短语｜各种形式的合作经济
      | NOUN
        -- AI 层级原文：名词短语·修饰｜各种形式的
        | NOUN .adjunction
          | DET "各种"
          | NOUN "形式"
          | PART "的" []
        | NOUN "合作"
        | NOUN "经济" =>
            model_word root_field form : ObjectId := ⟨"cn.constitution.art8.urbanCooperativeEconomy"⟩ =>
              { explanation := "分类的是这些行业中的合作经济形式，不是相关行业的全部经营体。",
                value := .term form }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜都是社会主义劳动群众集体所有制经济
    | VERB
      | ADV "都" =>
          model_word root_field quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "在本款条件范围内对各种合作形式逐一分类；「等」并不封闭行业。",
              value := .term quantified }
      | AUX "是"
      -- AI 层级原文：名词短语｜社会主义劳动群众集体所有制经济
      | NOUN
        | NOUN "社会主义"
        -- AI 层级原文：名词短语·修饰｜劳动群众集体所有制
        | NOUN .adjunction
          | NOUN "劳动群众"
          | NOUN "集体"
          | NOUN "所有制" =>
              model_word root_field category : ObjectId := publicOwnershipFoundation.collectiveOwnership =>
                { explanation := "复用第六条的同一所有制性质，不据此认定单个企业的法律登记。",
                  value := .term category }
        | NOUN "经济"
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护城乡集体经济组织的合法的权利和利益，鼓励、指导和帮助集体经济的发展。
  | S protectAndSupport source 8 "3"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "保护以及促进集体经济发展的共同主体，未指定个案机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜保护城乡集体经济组织的合法的权利和利益，鼓励、指导和帮助集体经济的发展
    | VERB
      -- AI 层级原文：动词短语｜保护城乡集体经济组织的合法的权利和利益
      | VERB
        | VERB "保护" =>
            model_word root_field protect : ObjectId := ⟨"cn.constitution.art8.protectCollectiveOrganizations"⟩ =>
              { explanation := "保护对象是这些组织的合法权利和合法利益。",
                value := .term protect }
        -- AI 层级原文：名词短语｜城乡集体经济组织的合法的权利和利益
        | NOUN
          -- AI 层级原文：名词短语·修饰｜城乡集体经济组织的
          | NOUN .adjunction
            | NOUN "城乡"
            | NOUN "集体"
            | NOUN "经济"
            | NOUN "组织" =>
                model_word root_field organizations : ObjectId := ⟨"cn.constitution.art8.urbanAndRuralCollectiveOrganizations"⟩ =>
                  { explanation := "城乡均在保护范围；不等同为某个具名集体组织。",
                    value := .term organizations }
            | PART "的" []
          -- AI 层级原文：形容词短语·修饰｜合法的
          | ADJ .adjunction
            | ADJ "合法"
            | PART "的" []
          -- AI 层级原文：名词短语｜权利和利益
          | NOUN
            | NOUN "权利"
            | CCONJ "和" []
            | NOUN "利益" .conj
      | PUNCT "，"
      -- AI 层级原文：动词短语｜鼓励、指导和帮助集体经济的发展
      | VERB .conj
        -- AI 层级原文：动词短语｜鼓励、指导和帮助
        | VERB
          | VERB "鼓励" =>
              model_word root_field encourage : ObjectId := ⟨"cn.constitution.art8.encourageDevelopment"⟩ =>
                { explanation := "促进发展的方式之一，不等于个案给付或奖励权。", value := .term encourage }
          | PUNCT "、" []
          | VERB "指导" .conj =>
              model_word root_field guide : ObjectId := ⟨"cn.constitution.art8.guideDevelopment"⟩ =>
                { explanation := "促进发展的方式之一，不直接创设指令权限。", value := .term guide }
          | CCONJ "和" []
          | VERB "帮助" .conj =>
              model_word root_field assist : ObjectId := ⟨"cn.constitution.art8.assistDevelopment"⟩ =>
                { explanation := "促进发展的方式之一，本句没有设定具体给付数额。", value := .term assist }
        -- AI 层级原文：名词短语｜集体经济的发展
        | NOUN
          -- AI 层级原文：名词短语·修饰｜集体经济的
          | NOUN .adjunction
            | NOUN "集体"
            | NOUN "经济"
            | PART "的" []
          | NOUN "发展" =>
              model_word root_field development : ObjectId := ⟨"cn.constitution.art8.collectiveEconomicDevelopment"⟩ =>
                { explanation := "后三项谓语共享此对象；不同于前一分句的组织权利与利益。",
                  value := .term development }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CollectiveEconomy
