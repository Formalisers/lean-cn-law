import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder»

/-!
# 宪法总纲：个体、私营和其他非公有制经济

1988 年增加私营经济条款，1999 年改写经济地位，2004 年扩展保障并明示依法监管。
经济地位、允许存在发展、保护合法权益、促进发展和监督管理分别建模。
-/
namespace CnLaw.Semantics.Constitution.NonPublicEconomy

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.LegalModel CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)
open CnLaw.Semantics.Constitution.EconomicOrder
open CnLaw.Generated.Constitution.RetainedParagraphs

formalized_article article11
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜在法律规定范围内的城乡劳动者个体经济，是社会主义公有制经济的补充。
  | S individualSupplement source 11 "1" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：名词短语｜在法律规定范围内的城乡劳动者个体经济
    | NOUN
      -- AI 层级原文：介词短语·修饰｜在法律规定范围内的
      | ADP .adjunction
        | ADP "在"
        -- AI 层级原文：名词短语｜法律规定范围
        | NOUN
          | NOUN "法律" =>
              model_word root_field individualScopeLaw : ObjectId := ⟨"cn.constitution.art11.individualScopeLaw"⟩ =>
                { explanation := "只有适用于该经济活动的法律可以供核对范围。", value := .term individualScopeLaw }
          | NOUN "规定" =>
              model_word root_field individualScopePrescription : ObjectId := ⟨"cn.constitution.art11.individualScopePrescription"⟩ =>
                { explanation := "要求该法律确有相关规定。", value := .term individualScopePrescription }
          | NOUN "范围" =>
              model_word root_field individualScope : ObjectId := ⟨"cn.constitution.art11.individualPermittedScope"⟩ =>
                { explanation := "原文范围限定同一经济活动，不能凭经济类型判断其已在范围内。", value := .term individualScope }
        | ADP "内"
        | PART "的"
      -- AI 层级原文：名词短语｜城乡劳动者个体经济
      | NOUN
        -- AI 层级原文：名词短语·修饰｜城乡劳动者
        | NOUN .adjunction
          | NOUN "城乡" =>
              model_word workerAreas : ObjectId := ⟨"cn.constitution.art11.urbanAndRuralWorkers"⟩ =>
                { explanation := "不只限定城镇或乡村其中之一。", value := .term workerAreas }
          | NOUN "劳动者" =>
              model_word individualWorkers : ObjectId := ⟨"cn.constitution.art11.individualEconomyWorkers"⟩ =>
                { explanation := "限定为劳动者的经济活动，不由其身份自动建立许可。", value := .term individualWorkers }
        -- AI 层级原文：名词短语｜个体经济
        | NOUN export_term individualEconomyTerm
          | ADJ "个体" =>
              model_word root_field individualCharacter : ObjectId := ⟨"cn.constitution.art11.individualCharacter"⟩ =>
                { explanation := "个体性质不同于后来条文中的私营。", value := .term individualCharacter }
          | NOUN "经济" =>
              model_word individualHead : ObjectId := ⟨"cn.constitution.art11.individualEconomy"⟩ =>
                { explanation := "旧版有条件分类的个体经济，不等同于全部非公有制经济。",
                  value := .term individualHead }
          , { formalization := fun node =>
                model_phrase root_field individualEconomy : ObjectId := individualSupplement.individualHead =>
                model_phrase individualCharacterization :
                  (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
                  ⟨individualEconomy, (individualSupplement.individualCharacter,
                    individualSupplement.individualWorkers, individualSupplement.workerAreas)⟩ => node }
      , { description := "在法律规定范围内的限制作用于所说的城乡劳动者个体经济。",
          formalization := fun node =>
            model_phrase root_field supplement :
              (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inScope, individualWorkersEconomy, withinLaw) =>
                inScope.and (individualWorkersEconomy.and withinLaw)) => node }
    | PUNCT "，"
    | AUX "是"
    -- AI 层级原文：名词短语｜社会主义公有制经济的补充
    | NOUN
      -- AI 层级原文：名词短语·修饰｜社会主义公有制经济的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜社会主义公有制经济
        | NOUN
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm =>
                model_word publicIdeology : ObjectId := stateNature.ideology =>
                  { explanation := "这里修饰被补充的公有制经济。", value := .term publicIdeology }
          | NOUN "公有制" =>
              model_word complementedPublic : ObjectId := publicOwnershipFoundation.publicOwnership =>
                { explanation := "复用第六条的所有制概念，不把经济制度本身当作个体经济。", value := .term complementedPublic }
          | NOUN "经济" =>
              model_word publicEconomyHead : ObjectId := publicOwnershipFoundation.economicDomain =>
                { explanation := "中心词指公有制经济领域，不是该所有制的具体资产。", value := .term publicEconomyHead }
        | PART "的"
      | NOUN "补充" =>
          model_word supplementRelation : ObjectId := ⟨"cn.constitution.art11.supplementRelation"⟩ =>
            { explanation := "这是旧版规定的制度地位，不表示1999年后的组成部分。", value := .term supplementRelation }
      , { formalization := fun node =>
            model_phrase supplementTarget :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId × ObjectId)) :=
              ⟨individualSupplement.individualEconomy, (individualSupplement.supplementRelation,
                individualSupplement.complementedPublic, individualSupplement.publicEconomyHead,
                individualSupplement.publicIdeology)⟩ =>
            model_phrase supplementWithSource :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force isIndividual covered =>
                individualSupplement.supplement (force, isIndividual individualSupplement.individualEconomy,
                  covered individualSupplement.individualScopeLaw individualSupplement.individualScopePrescription
                    individualSupplement.individualScope)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家允许私营经济在法律规定的范围内存在和发展。
  | S permitPrivateEconomy source 11 "3" retained_from .amended1988 through .amended1993
    | NOUN "国家" =>
        model_word permittingState : OrgId := stateNature.subject.id =>
          { explanation := "国家为许可规范的主体；本句不指定审批人员。", value := .term permittingState }
    -- AI 层级原文：动词短语｜允许私营经济在法律规定的范围内存在和发展
    | VERB
      | VERB "允许" =>
          model_word permissionModality : NKind := .permission =>
            { explanation := "旧版是有条件允许，不推定个案已经获批。", value := .term permissionModality }
      -- AI 层级原文：从句｜私营经济在法律规定的范围内存在和发展
      | S
        -- AI 层级原文：名词短语｜私营经济
        | NOUN export_term privateEconomyTerm
          | ADJ "私营" =>
              model_word root_field privateCharacter : ObjectId := ⟨"cn.constitution.art11.privateCharacter"⟩ =>
                { explanation := "限定经营形态，不与个体经济同义。", value := .term privateCharacter }
          | NOUN "经济" =>
              model_word privateHead : ObjectId := ⟨"cn.constitution.art11.privateEconomy"⟩ =>
                { explanation := "句中主体的经济类别，与其存在和发展分别核证。", value := .term privateHead }
          , { formalization := fun node =>
                model_phrase root_field privateEconomy : ObjectId := permitPrivateEconomy.privateHead =>
                model_phrase privateCharacterization : (PropertyAttribution ObjectId ObjectId) :=
                  ⟨privateEconomy, permitPrivateEconomy.privateCharacter⟩ => node }
        -- AI 层级原文：动词短语｜在法律规定的范围内存在和发展
        | VERB
          -- AI 层级原文：介词短语·修饰｜在法律规定的范围内
          | ADP .adjunction
            | ADP "在"
            -- AI 层级原文：名词短语｜法律规定的范围
            | NOUN
              -- AI 层级原文：名词短语·修饰｜法律规定的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜法律规定
                | NOUN
                  | NOUN "法律" =>
                      model_word privateScopeLaw : ObjectId := ⟨"cn.constitution.art11.privateScopeLaw"⟩ =>
                        { explanation := "须为适用于私营经济活动的法源。", value := .term privateScopeLaw }
                  | NOUN "规定" =>
                      model_word privateScopePrescription : ObjectId := ⟨"cn.constitution.art11.privateScopePrescription"⟩ =>
                        { explanation := "须核对具体规定，不以笼统合法推定范围。", value := .term privateScopePrescription }
                | PART "的"
              | NOUN "范围" =>
                  model_word privateScope : ObjectId := ⟨"cn.constitution.art11.privatePermittedScope"⟩ =>
                    { explanation := "法律规定范围共同限定存在和发展。", value := .term privateScope }
            | ADP "内"
          -- AI 层级原文：动词短语｜存在和发展
          | VERB
            | VERB "存在" =>
                model_word existence : ObjectId := ⟨"cn.constitution.art11.privateExistence"⟩ =>
                  { explanation := "存在是受条件允许的分支之一。", value := .term existence }
            | CCONJ "和"
            | VERB "发展" .conj =>
                model_word development : ObjectId := ⟨"cn.constitution.art11.privateDevelopment"⟩ =>
                  { explanation := "发展也在允许的范围内，不增加获得资助的权利。", value := .term development }
      , { description := "存在、发展共受法律范围限制，不替代经营许可或个案审批。",
          formalization := fun node =>
            model_phrase root_field permission :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, privateEconomy, withinLaw, exist, develop) =>
                  inScope.and ((privateEconomy.and withinLaw).and (exist.or develop))
                blocked := fun _ => .negated
                effect := permitPrivateEconomy.permissionModality } =>
            model_phrase permissionFromSource :
              (OrgId → FactStatus → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus) :=
              (fun authority force belongs covers act =>
                if authority != permitPrivateEconomy.permittingState then .negated else
                permission.activeStatus (force, belongs permitPrivateEconomy.privateEconomy,
                  covers permitPrivateEconomy.privateScopeLaw permitPrivateEconomy.privateScopePrescription
                    permitPrivateEconomy.privateScope,
                  act permitPrivateEconomy.existence, act permitPrivateEconomy.development)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜在法律规定范围内的个体经济、私营经济等非公有制经济，是社会主义市场经济的重要组成部分。
  | S marketComponent source 11 "1" retained_from .amended1999
    -- AI 层级原文：名词短语｜在法律规定范围内的个体经济、私营经济等非公有制经济
    | NOUN
      -- AI 层级原文：介词短语·修饰｜在法律规定范围内的
      | ADP .adjunction
        | ADP "在"
        -- AI 层级原文：名词短语｜法律规定范围
        | NOUN
          | NOUN "法律" =>
              model_word marketScopeLaw : ObjectId := ⟨"cn.constitution.art11.marketScopeLaw"⟩ =>
                { explanation := "指规范同一非公有制经济活动的法律。", value := .term marketScopeLaw }
          | NOUN "规定" =>
              model_word marketScopeProvision : ObjectId := ⟨"cn.constitution.art11.marketScopeProvision"⟩ =>
                { explanation := "须有该法律规定的具体范围依据。", value := .term marketScopeProvision }
          | NOUN "范围" =>
              model_word marketScope : ObjectId := ⟨"cn.constitution.art11.marketScope"⟩ =>
                { explanation := "同时限定个体、私营和列举之外的非公有制经济。", value := .term marketScope }
        | ADP "内"
        | PART "的"
      -- AI 层级原文：名词短语｜个体经济、私营经济等非公有制经济
      | NOUN
        -- AI 层级原文：名词短语·修饰｜个体经济、私营经济等
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜个体经济
          | NOUN
            | ADJ "个体" =>
                model_word listedIndividualCharacter : ObjectId := individualSupplement.individualCharacter =>
                  { explanation := "复用本条旧句的个体性质，不能据此推出劳动者身份。", value := .term listedIndividualCharacter }
            | NOUN "经济" =>
                model_word listedIndividualHead : ObjectId := individualSupplement.individualEconomy =>
                  { explanation := "是列举中的个体经济一支。", value := .term listedIndividualHead }
            , { formalization := fun node => use_term individualSupplement.individualEconomyTerm => node }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜私营经济
          | NOUN .conj
            | ADJ "私营" =>
                model_word listedPrivateCharacter : ObjectId := permitPrivateEconomy.privateCharacter =>
                  { explanation := "复用同条旧句的私营性质。", value := .term listedPrivateCharacter }
            | NOUN "经济" =>
                model_word listedPrivateHead : ObjectId := permitPrivateEconomy.privateEconomy =>
                  { explanation := "是列举中的私营经济一支。", value := .term listedPrivateHead }
            , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
          | PART "等"
        -- AI 层级原文：名词短语｜非公有制经济
        | NOUN export_term nonPublicEconomyTerm
          | ADJ "非公有制" =>
              model_word root_field nonPublicCharacter : ObjectId := ⟨"cn.constitution.art11.nonPublicOwnershipCharacter"⟩ =>
                { explanation := "是未封闭列举的上位所有制性质，不表示任何不属于公有的对象都是经济活动。", value := .term nonPublicCharacter }
          | NOUN "经济" =>
              model_word nonPublicHead : ObjectId := ⟨"cn.constitution.art11.nonPublicEconomy"⟩ =>
                { explanation := "整个主语归在非公有制经济下。", value := .term nonPublicHead }
          , { formalization := fun node =>
                model_phrase root_field nonPublicEconomy : ObjectId :=
                  marketComponent.nonPublicHead => node }
      , { description := "「等」不封闭非公有制经济的范围；其他类别仍须有证据，法律范围限定整个类目。",
          formalization := fun node =>
            model_phrase root_field component :
              (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inScope, individual, privateEconomy, otherNonPublic, withinLaw) =>
                inScope.and ((individual.or (privateEconomy.or otherNonPublic)).and withinLaw)) => node }
    | PUNCT "，"
    | AUX "是"
    -- AI 层级原文：名词短语｜社会主义市场经济的重要组成部分
    | NOUN
      -- AI 层级原文：名词短语·修饰｜社会主义市场经济的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜社会主义市场经济
        | NOUN
          | NOUN "社会主义" =>
              model_word marketSocialistQualifier : ObjectId := stateNature.ideology =>
                { explanation := "修饰市场经济，不能以此取代市场机制的含义。", value := .term marketSocialistQualifier }
          | NOUN "市场" =>
              model_word marketMechanism : ObjectId := ⟨"cn.constitution.art11.marketMechanism"⟩ =>
                { explanation := "标明体制中的市场机制，不表示个体或私营经济的个案许可。", value := .term marketMechanism }
          | NOUN "经济" =>
              model_word marketEconomyHead : ObjectId := establishSystem.market =>
                { explanation := "这是组成关系指向的经济体制，不是组成部分。", value := .term marketEconomyHead }
          , { formalization := fun node =>
                use_term marketComponent.marketEconomyTerm =>
                  model_phrase root_field marketEconomy : ObjectId :=
                    marketComponent.marketEconomyHead => node }
        | PART "的"
      | ADJ "重要" .amod =>
          model_word importance : ObjectId := ⟨"cn.constitution.art11.importantComponent"⟩ =>
            { explanation := "重要评价修饰组成部分；不据此决定具体政策或审批。", value := .term importance }
      | VERB "组成" =>
          model_word composition : ObjectId := ⟨"cn.constitution.art11.constitutesPart"⟩ =>
            { explanation := "以整体和组成部分为两端的关系，异于旧文的补充。", value := .term composition }
      | NOUN "部分" =>
          model_word componentRole : ObjectId := ⟨"cn.constitution.art11.componentRole"⟩ =>
            { explanation := "主语在总体经济体制中的部分地位，不是该体制的全部。", value := .term componentRole }
      , { formalization := fun node =>
            model_phrase componentTarget :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              ⟨marketComponent.marketEconomy, (marketComponent.importance,
                marketComponent.composition, marketComponent.componentRole)⟩ =>
            model_phrase componentFromSource :
              (FactStatus → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force qualifies covered =>
                (force.and ((qualifies marketComponent.listedIndividualHead marketComponent.listedIndividualCharacter).or
                  ((qualifies marketComponent.listedPrivateHead marketComponent.listedPrivateCharacter).or
                    (qualifies marketComponent.nonPublicEconomy marketComponent.nonPublicCharacter)))).and
                (covered marketComponent.marketScopeLaw marketComponent.marketScopeProvision
                  marketComponent.marketScope)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护个体经济的合法的权利和利益。
  | S protectRights source
      (open protectRights in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let newer := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1999).contains edition
            let source ← if newer then fullStopSentenceAt? ref 11 2 0
              else fullStopSentenceAt? ref 11 1 1
            return {
              source := source
              methods := [.literal]
              conclusion := "保护当版所列经济的合法权利和利益。"
              scopeNote := "旧版首款第二句仅列个体；1999 年移到第二款并列私营，2004 年扩至其他非公有制经济；权利和利益历版都分别核证。"
            },
         fun _ tree => do
            let protect ← (protectionAtNode tree).join
            let individual ← (individualScopeAtNode tree).join
            let privateEconomy ← privateScopeAtNode tree
            let other ← otherScopeAtNode tree
            let owner ← (tree.boundWordValueAt ⟨`state, .sentence⟩ "国家" state).join
            let right ← (tree.boundWordValueAt ⟨`right, .coordination⟩ "权利" right).join
            let interest ← (tree.boundWordValueAt ⟨`interest, .coordination⟩ "利益" interest).join
            let lawful ← (tree.boundWordValueAt ⟨`lawfulness, .modifier⟩ "合法" lawfulness).join
            let rule := protect privateEconomy.isSome other.isSome
            return (rule, fun (inScope : FactStatus) (actor : OrgId)
                (classify : ObjectId → FactStatus) (legal : ObjectId → ObjectId → FactStatus) =>
              [right, interest].map fun target =>
                (rule.effect, target,
                  rule.activeStatus
                    (if actor == owner then inScope else .negated,
                     classify individual,
                     privateEconomy.elim .negated classify,
                     other.elim .negated classify,
                     legal lawful target)))⟩)
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "国家负有保障职责，不直接指定负责处理个案的机关。", value := .term state }
    -- AI 层级原文：动词短语｜保护个体经济的合法的权利和利益
    | VERB
      | VERB "保护" =>
          model_word protection :
            (Bool → Bool → CnLaw.RulePair.Rule
              (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
            (fun hasPrivate hasOther =>
              { applies := fun (inScope, individual, privateEconomy, other, lawfulInterest) =>
                  let covered := individual.or
                    ((if hasPrivate then privateEconomy else .negated).or (if hasOther then other else .negated))
                  inScope.and (covered.and lawfulInterest)
                blocked := fun _ => .negated
                effect := .duty })
            at_slot ⟨`protection, .predicate⟩ =>
              { explanation := "主体类别之外，还须有权利或利益合法的证据。", value := .term protection }
      -- AI 层级原文：名词短语｜个体经济的合法的权利和利益
      | NOUN
        -- AI 层级原文：名词短语·修饰｜个体经济的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜个体经济
          | NOUN
            | ADJ "个体" =>
                model_word individualCharacter : ObjectId := individualSupplement.individualCharacter =>
                  { explanation := "此项是个体经济，不把它和后来增加的私营、其他经济混同。",
                    value := .term individualCharacter }
            | NOUN "经济" =>
                model_word individualScope : ObjectId := individualSupplement.individualEconomy
                  at_slot ⟨`individualScope, .nominal⟩ =>
                  { explanation := "保护对象所属的第一个经济类别，历版沿用。", value := .term individualScope }
            , { formalization := fun node => use_term individualSupplement.individualEconomyTerm => node }
          | ([node_version retained_from .enacted1982 through .amended1993 absent,
              node_version retained_from .amended1999 =>
                -- AI 层级原文：名词短语｜、私营经济
                (| NOUN
                  | PUNCT "、"
                  | ADJ "私营" =>
                      model_word privateCharacter : ObjectId := permitPrivateEconomy.privateCharacter =>
                        { explanation := "私营是本项经济的性质，不修饰相邻的个体经济。", value := .term privateCharacter }
                  | NOUN "经济" =>
                      model_word privateScope : ObjectId := permitPrivateEconomy.privateEconomy
                        at_slot ⟨`privateScope, .nominal⟩ =>
                        { explanation := "此句自 1999 年起另列私营经济。", value := .term privateScope })])
          | ([node_version retained_from .enacted1982 through .amended1999 absent,
              node_version retained_from .amended2004 =>
                -- AI 层级原文：名词短语｜等非公有制经济
                (| NOUN
                  | PART "等"
                  | ADJ "非公有制" =>
                      model_word otherCharacter : ObjectId := marketComponent.nonPublicCharacter =>
                        { explanation := "2004 年扩展时的上位所有制性质。", value := .term otherCharacter }
                  | NOUN "经济" =>
                      model_word otherScope : ObjectId := marketComponent.nonPublicEconomy
                        at_slot ⟨`otherScope, .nominal⟩ =>
                        { explanation := "2004 年本句扩到其他经查属非公有制的经济。", value := .term otherScope })])
          | PART "的"
        -- AI 层级原文：形容词短语·修饰｜合法的
        | ADJ .adjunction
          | ADJ "合法" =>
              model_word lawfulness : ObjectId := ⟨"cn.constitution.art11.lawfulProtectionObject"⟩
                at_slot ⟨`lawfulness, .modifier⟩ =>
                  { explanation := "权利与利益各自需要合法性证据。", value := .term lawfulness }
          | PART "的"
        -- AI 层级原文：名词短语｜权利和利益
        | NOUN
          | NOUN "权利" =>
              model_word right : ObjectId := ⟨"cn.constitution.art11.protectedRight"⟩
                at_slot ⟨`right, .coordination⟩ =>
                  { explanation := "保护客体之一，与利益分别取证。", value := .term right }
          | CCONJ "和"
          | NOUN "利益" .conj =>
              model_word interest : ObjectId := ⟨"cn.constitution.art11.protectedInterest"⟩
                at_slot ⟨`interest, .coordination⟩ =>
                  { explanation := "不从权利合法直接推出利益合法。", value := .term interest }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家通过行政管理，指导、帮助和监督个体经济。
  | S administerIndividual source 11 "2" retained_from .enacted1982 through .amended1993
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "国家是本句三项行为的主体。", value := .term state }
    -- AI 层级原文：动词短语｜通过行政管理，指导、帮助和监督个体经济
    | VERB
      -- AI 层级原文：介词短语·修饰｜通过行政管理
      | ADP .adjunction
        | ADP "通过"
        -- AI 层级原文：名词短语｜行政管理
        | NOUN export_term administrativeMeansTerm
          | NOUN "行政" =>
              model_word publicAdministration : ObjectId := ⟨"cn.constitution.art11.administrativeCapacity"⟩ =>
                { explanation := "把管理途径限定为行政管理，而不是泛称一切管理。", value := .term publicAdministration }
          | NOUN "管理" =>
              model_word administrativeMeans : ObjectId := ⟨"cn.constitution.art11.administrativeMeans"⟩ =>
                { explanation := "三项行为共用的途径是整个行政管理，不是任意管理。"
                  value := .term administrativeMeans }
          , { formalization := fun node =>
                model_phrase meansKind : (PropertyAttribution ObjectId ObjectId) :=
                  ⟨administerIndividual.administrativeMeans, administerIndividual.publicAdministration⟩ => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜指导、帮助和监督
      | VERB
        | VERB "指导" =>
            model_word guideIndividual : ObjectId := ⟨"cn.constitution.art11.guideIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。", value := .term guideIndividual }
        | PUNCT "、"
        | VERB "帮助" .conj =>
            model_word helpIndividual : ObjectId := ⟨"cn.constitution.art11.helpIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。", value := .term helpIndividual }
        | CCONJ "和"
        | VERB "监督" .conj =>
            model_word superviseIndividual : ObjectId := ⟨"cn.constitution.art11.superviseIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。", value := .term superviseIndividual }
      -- AI 层级原文：名词短语｜个体经济
      | NOUN
        | ADJ "个体" =>
            model_word objectCharacter : ObjectId := individualSupplement.individualCharacter =>
              { explanation := "旧款只列个体经济，不能扩大到全部非公有制经济。", value := .term objectCharacter }
        | NOUN "经济" =>
            model_word regulatedEconomy : ObjectId := individualSupplement.individualEconomy =>
              { explanation := "三项行为共享的是这一个经济类别。", value := .term regulatedEconomy }
        , { formalization := fun node => use_term individualSupplement.individualEconomyTerm => node }
      , { description := "指导、帮助和监督共享对象和途径；不据此赋予任意措施。"
          formalization := fun node =>
            model_phrase root_field actions :
              (FactStatus → OrgId → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
              (fun inScope actor classify means =>
                let covered := if actor == administerIndividual.state then
                  inScope.and (classify administerIndividual.regulatedEconomy) else .negated
                [administerIndividual.guideIndividual, administerIndividual.helpIndividual,
                 administerIndividual.superviseIndividual].map fun action =>
                  (action, covered.and (means action administerIndividual.administrativeMeans))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜私营经济是社会主义公有制经济的补充。
  | S privateSupplement source 11 "3" retained_from .amended1988 through .amended1993
    -- AI 层级原文：名词短语｜私营经济
    | NOUN
      | ADJ "私营" =>
          model_word subjectCharacter : ObjectId := permitPrivateEconomy.privateCharacter =>
            { explanation := "旧版以私营性质限定本句主语，不是个体经济。", value := .term subjectCharacter }
      | NOUN "经济" =>
          model_word subjectEconomy : ObjectId := permitPrivateEconomy.privateEconomy =>
            { explanation := "这是补充关系的主体，不是它补充的对象。", value := .term subjectEconomy }
      , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
    | AUX "是"
    -- AI 层级原文：名词短语｜社会主义公有制经济的补充
    | NOUN
      -- AI 层级原文：名词短语·修饰｜社会主义公有制经济的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜社会主义公有制经济
        | NOUN
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm =>
                model_word complementedIdeology : ObjectId := stateNature.ideology =>
                  { explanation := "修饰补充关系的客体。", value := .term complementedIdeology }
          | NOUN "公有制" =>
              model_word complementedOwnership : ObjectId := publicOwnershipFoundation.publicOwnership =>
                { explanation := "客体的所有制取自第六条，不改变私营经济本身的性质。", value := .term complementedOwnership }
          | NOUN "经济" =>
              model_word complementedDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                { explanation := "以公有制经济为被补充者，而非某一资产。", value := .term complementedDomain }
        | PART "的"
      | NOUN "补充" =>
          model_word root_field supplement :
            (FactStatus × FactStatus → FactStatus) :=
            (fun (inScope, privateEconomy) => inScope.and privateEconomy) =>
              { explanation := "旧第三款定性为补充，不与 1999 年的市场经济组成部分混同。", value := .term supplement }
      , { formalization := fun node =>
            model_phrase supplementRelation :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              ⟨privateSupplement.subjectEconomy, (privateSupplement.complementedDomain,
                privateSupplement.complementedOwnership, privateSupplement.complementedIdeology)⟩ =>
            model_phrase supplementFromSource :
              (FactStatus → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun withinEdition classifies => withinEdition.and
                (classifies privateSupplement.subjectEconomy privateSupplement.subjectCharacter)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护私营经济的合法的权利和利益，对私营经济实行引导、监督和管理。
  | S protectAndAdministerPrivate source 11 "3" retained_from .amended1988 through .amended1993
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "这是该版句中的义务主体，并未指出具体执法机关。", value := .term state }
    -- AI 层级原文：动词短语｜保护私营经济的合法的权利和利益，对私营经济实行引导、监督和管理
    | VERB
      -- AI 层级原文：动词短语｜保护私营经济的合法的权利和利益
      | VERB
        | VERB "保护" =>
            model_word protectionKind : NKind := .duty =>
              { explanation := "仅表达保护职责，不指明个案救济或管理措施。", value := .term protectionKind }
        -- AI 层级原文：名词短语｜私营经济的合法的权利和利益
        | NOUN
          -- AI 层级原文：名词短语·修饰｜私营经济的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜私营经济
            | NOUN
              | ADJ "私营" =>
                  model_word protectedCharacter : ObjectId := permitPrivateEconomy.privateCharacter =>
                    { explanation := "限定保护一支的经济性质。", value := .term protectedCharacter }
              | NOUN "经济" =>
                  model_word protectedPrivate : ObjectId := permitPrivateEconomy.privateEconomy =>
                    { explanation := "保护一支对应的私营经济类别。", value := .term protectedPrivate }
              , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
            | PART "的"
          -- AI 层级原文：形容词短语·修饰｜合法的
          | ADJ .adjunction
            | ADJ "合法" =>
                model_word lawfulness : ObjectId := ⟨"cn.constitution.art11.privateLawfulProtectionObject"⟩ =>
                  { explanation := "权利和利益分别核对合法性。", value := .term lawfulness }
            | PART "的"
          -- AI 层级原文：名词短语｜权利和利益
          | NOUN
            | NOUN "权利" =>
                model_word right : ObjectId := ⟨"cn.constitution.art11.privateProtectedRight"⟩ =>
                  { explanation := "保护客体之一。", value := .term right }
            | CCONJ "和"
            | NOUN "利益" .conj =>
                model_word interest : ObjectId := ⟨"cn.constitution.art11.privateProtectedInterest"⟩ =>
                  { explanation := "保护利益并不由权利的证据代替。", value := .term interest }
        , { formalization := fun node =>
              model_phrase root_field protection :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, privateEconomy, lawfulInterest) =>
                    inScope.and (privateEconomy.and lawfulInterest)
                  blocked := fun _ => .negated
                  effect := .duty } =>
              model_phrase protectedObjects :
                (FactStatus → OrgId → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → FactStatus) → List (NKind × ObjectId × FactStatus)) :=
                (fun inScope actor classify lawful =>
                  [protectAndAdministerPrivate.right, protectAndAdministerPrivate.interest].map fun key =>
                    (protectAndAdministerPrivate.protectionKind, key,
                      protection.activeStatus
                        (if actor == protectAndAdministerPrivate.state then inScope else .negated,
                          classify protectAndAdministerPrivate.protectedPrivate
                            protectAndAdministerPrivate.protectedCharacter,
                          lawful protectAndAdministerPrivate.lawfulness key))) => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜对私营经济实行引导、监督和管理
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜对私营经济
        | ADP .adjunction
          | ADP "对"
          -- AI 层级原文：名词短语｜私营经济
          | NOUN
            | ADJ "私营" =>
                model_word regulatedCharacter : ObjectId := permitPrivateEconomy.privateCharacter =>
                  { explanation := "限定监管一支的经济性质。", value := .term regulatedCharacter }
            | NOUN "经济" =>
                model_word regulatedPrivate : ObjectId := permitPrivateEconomy.privateEconomy =>
                  { explanation := "监管一支对应的私营经济类别。", value := .term regulatedPrivate }
            , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
        | VERB "实行" =>
            model_word implementation : ObjectId := ⟨"cn.constitution.art11.oldRegulatoryImplementation"⟩ =>
              { explanation := "支配后列三个行为，和其中的管理不是同一项。", value := .term implementation }
        -- AI 层级原文：动词短语｜引导、监督和管理
        | VERB
          | VERB "引导" =>
              model_word root_field guide : ObjectId := ⟨"cn.constitution.art11.guideRegulated"⟩ =>
                { explanation := "是本版监管并列中的独立行为。", value := .term guide }
          | PUNCT "、"
          | VERB "监督" .conj =>
              model_word root_field supervise : ObjectId := ⟨"cn.constitution.art11.superviseRegulated"⟩ =>
                { explanation := "是本版监管并列中的独立行为。", value := .term supervise }
          | CCONJ "和"
          | VERB "管理" .conj =>
              model_word root_field manage : ObjectId := ⟨"cn.constitution.art11.manageRegulated"⟩ =>
                { explanation := "是本版监管并列中的独立行为。", value := .term manage }
        , { description := "此分支共同适用于私营经济，不以前项个案权益的合法性作为监管条件。",
            formalization := fun node =>
              model_phrase root_field administration : (FactStatus → FactStatus → FactStatus) :=
                FactStatus.and =>
              model_phrase regulation :
                (FactStatus → OrgId → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
                (fun inScope actor classify applies =>
                  let scope := if actor == protectAndAdministerPrivate.state then inScope else .negated
                  let market := classify protectAndAdministerPrivate.regulatedPrivate
                    protectAndAdministerPrivate.regulatedCharacter
                  [protectAndAdministerPrivate.guide, protectAndAdministerPrivate.supervise,
                    protectAndAdministerPrivate.manage].map fun action =>
                    (action, (scope.and market).and (applies protectAndAdministerPrivate.implementation action))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家对个体经济、私营经济实行引导、监督和管理。
  | S administerIndividualAndPrivate source 11 "2" retained_from .amended1999 through .amended1999
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "这是该版句中的义务主体，并未指出具体执法机关。", value := .term state }
    -- AI 层级原文：动词短语｜对个体经济、私营经济实行引导、监督和管理
    | VERB
      -- AI 层级原文：介词短语·修饰｜对个体经济、私营经济
      | ADP .adjunction
        | ADP "对"
        -- AI 层级原文：名词短语｜个体经济、私营经济
        | NOUN
          -- AI 层级原文：名词短语｜个体经济
          | NOUN
            | ADJ "个体" =>
                model_word individualCharacter : ObjectId := individualSupplement.individualCharacter =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。", value := .term individualCharacter }
            | NOUN "经济" =>
                model_word individualObject : ObjectId := individualSupplement.individualEconomy =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。", value := .term individualObject }
            , { formalization := fun node => use_term individualSupplement.individualEconomyTerm => node }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜私营经济
          | NOUN .conj
            | ADJ "私营" =>
                model_word privateCharacter : ObjectId := permitPrivateEconomy.privateCharacter =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。", value := .term privateCharacter }
            | NOUN "经济" =>
                model_word privateObject : ObjectId := permitPrivateEconomy.privateEconomy =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。", value := .term privateObject }
            , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
      | VERB "实行" =>
          model_word implementation : ObjectId := ⟨"cn.constitution.art11.newRegulatoryImplementation"⟩ =>
            { explanation := "支配后列三个行为，和其中的管理不是同一项。", value := .term implementation }
      -- AI 层级原文：动词短语｜引导、监督和管理
      | VERB
        | VERB "引导" =>
            model_word guide : ObjectId := protectAndAdministerPrivate.guide =>
              { explanation := "是本版监管并列中的独立行为。", value := .term guide }
        | PUNCT "、"
        | VERB "监督" .conj =>
            model_word supervise : ObjectId := protectAndAdministerPrivate.supervise =>
              { explanation := "是本版监管并列中的独立行为。", value := .term supervise }
        | CCONJ "和"
        | VERB "管理" .conj =>
            model_word manage : ObjectId := protectAndAdministerPrivate.manage =>
              { explanation := "是本版监管并列中的独立行为。", value := .term manage }
      , { description := "三项行为共用两个所列对象；不把 2004 年才采用的对象表述带回这一版。",
          formalization := fun node =>
            model_phrase root_field administration :
              (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inScope, individual, privateEconomy) => inScope.and (individual.or privateEconomy)) =>
            model_phrase regulation :
              (FactStatus → OrgId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
              (fun inScope actor classify applies =>
                let scope := if actor == administerIndividualAndPrivate.state then inScope else .negated
                let market := (classify administerIndividualAndPrivate.individualObject
                  administerIndividualAndPrivate.individualCharacter).or
                  (classify administerIndividualAndPrivate.privateObject administerIndividualAndPrivate.privateCharacter)
                [administerIndividualAndPrivate.guide, administerIndividualAndPrivate.supervise,
                  administerIndividualAndPrivate.manage].map fun action =>
                  (action, (scope.and market).and (applies administerIndividualAndPrivate.implementation action))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家鼓励、支持和引导非公有制经济的发展，并对非公有制经济依法实行监督和管理。
  | S promoteAndSupervise source 11 "2" retained_from .amended2004
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "国家是两支的主体；本句不指定具体机关。", value := .term state }
    -- AI 层级原文：动词短语｜鼓励、支持和引导非公有制经济的发展，并对非公有制经济依法实行监督和管理
    | VERB
      -- AI 层级原文：动词短语｜鼓励、支持和引导非公有制经济的发展
      | VERB
        -- AI 层级原文：动词短语｜鼓励、支持和引导
        | VERB
          | VERB "鼓励" =>
              model_word encourage : ObjectId := ⟨"cn.constitution.art11.encourage"⟩
                at_slot ⟨`encourage, .coordination⟩ =>
                  { explanation := "促进发展，并不决定具体资助。", value := .term encourage }
          | PUNCT "、" []
          | VERB "支持" .conj =>
              model_word support : ObjectId := ⟨"cn.constitution.art11.support"⟩
                at_slot ⟨`support, .coordination⟩ =>
                  { explanation := "与鼓励、引导共用发展对象。", value := .term support }
          | CCONJ "和" []
          | VERB "引导" .conj =>
              model_word guide : ObjectId := ⟨"cn.constitution.art11.guide"⟩
                at_slot ⟨`guide, .coordination⟩ =>
                  { explanation := "此处是促进发展，不是依法监管。", value := .term guide }
        -- AI 层级原文：名词短语｜非公有制经济的发展
        | NOUN
          -- AI 层级原文：名词短语·修饰｜非公有制经济的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜非公有制经济
            | NOUN
              | ADJ "非公有制" =>
                  model_word promotionCharacter : ObjectId := marketComponent.nonPublicCharacter =>
                    { explanation := "限定经济类别，不由动作是否具有法律依据反推。", value := .term promotionCharacter }
              | NOUN "经济" =>
                  model_word promotionEconomy : ObjectId := marketComponent.nonPublicEconomy
                    at_slot ⟨`promotionEconomy, .nominal⟩ =>
                    { explanation := "本分支的经济对象，与另一分支分别由树定位。", value := .term promotionEconomy }
              , { formalization := fun node => use_term marketComponent.nonPublicEconomyTerm => node }
            | PART "的" []
          | NOUN "发展" =>
              model_word development : ObjectId := ⟨"cn.constitution.art11.nonPublicDevelopment"⟩
                at_slot ⟨`development, .nominal⟩ =>
                  { explanation := "三项促进动作共同指向发展，不要求发展结果已经发生。", value := .term development }
      | PUNCT "，" []
      -- AI 层级原文：动词短语｜并对非公有制经济依法实行监督和管理
      | VERB .conj
        | ADV "并"
        -- AI 层级原文：介词短语·修饰｜对非公有制经济
        | ADP .adjunction
          | ADP "对" =>
              model_word regulatorTarget : ((ObjectId → FactStatus) → ObjectId → FactStatus) :=
                (fun classification economy => classification economy)
                at_slot ⟨`regulatorTarget, .modifier⟩ =>
                  { explanation := "依法监管指向本分支的经济对象，不读取另一分支的发展结果。",
                    value := .term regulatorTarget }
          -- AI 层级原文：名词短语｜非公有制经济
          | NOUN
            | ADJ "非公有制" =>
                model_word supervisionCharacter : ObjectId := marketComponent.nonPublicCharacter =>
                  { explanation := "限定经济类别，不由动作是否具有法律依据反推。", value := .term supervisionCharacter }
            | NOUN "经济" =>
                model_word supervisionEconomy : ObjectId := marketComponent.nonPublicEconomy
                  at_slot ⟨`supervisionEconomy, .nominal⟩ =>
                  { explanation := "本分支的经济对象，与另一分支分别由树定位。", value := .term supervisionEconomy }
            , { formalization := fun node => use_term marketComponent.nonPublicEconomyTerm => node }
        -- AI 层级原文：介词短语·修饰｜依法
        | ADP .adjunction
          | ADP "依" =>
              model_word accordingTo :
                ((ObjectId → ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → ObjectId → FactStatus) :=
                (fun evidence implementation behavior basis => evidence implementation behavior basis)
                at_slot ⟨`accordingTo, .modifier⟩ =>
                  { explanation := "分别核对监督、管理的法律依据；两项不能互借，也不约束促进发展。",
                    value := .term accordingTo }
          | NOUN "法" =>
              model_word legalBasis : ObjectId := ⟨"cn.constitution.art11.legalBasis"⟩
                at_slot ⟨`legalBasis, .modifier⟩ =>
                  { explanation := "依法限定监督和管理；由实际法律依据取证。", value := .term legalBasis }
        | VERB "实行" =>
            model_word implementation : ObjectId := ⟨"cn.constitution.art11.lawfulImplementation"⟩
              at_slot ⟨`implementation, .predicate⟩ =>
                { explanation := "两项监管行为的实行须有适用的法律依据。", value := .term implementation }
        -- AI 层级原文：动词短语｜监督和管理
        | VERB
          | VERB "监督" =>
              model_word supervise : ObjectId := ⟨"cn.constitution.art11.supervise"⟩
                at_slot ⟨`supervise, .coordination⟩ =>
                  { explanation := "对非公有制经济依法实施监督。", value := .term supervise }
          | CCONJ "和" []
          | VERB "管理" .conj =>
              model_word manage : ObjectId := ⟨"cn.constitution.art11.manage"⟩
                at_slot ⟨`manage, .coordination⟩ =>
                  { explanation := "对非公有制经济依法实施管理。", value := .term manage }
      , { description := "五个动作按原文分成促进和监管；法定依据只进入监管判断，且两项分别取证。"
          formalization := fun node =>
            model_phrase root_field evaluate :
              (Tree → FactStatus → OrgId → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → (ObjectId → ObjectId → ObjectId → FactStatus) →
                Option (List (NKind × ObjectId × FactStatus) × List (NKind × ObjectId × FactStatus))) :=
              (fun tree inScope who nonPublic promotes byLaw => do
                let checked {V : Type} (scope : Tree) (anchor : Anchor) (spelling : String) (value : V) : Option V := do
                  guard (scope.anchors.filter (·.slot == anchor.slot) == [anchor])
                  let [(_, word)] := (PhraseStructure.Tree.terminals scope).filter
                    (fun (cat, _) => cat.slot == some anchor.slot) | none
                  guard (word == spelling)
                  return value
                let stateId ← (checked tree ⟨`state, .sentence⟩ "国家" promoteAndSupervise.state)
                let encourageId ← (checked tree ⟨`encourage, .coordination⟩ "鼓励" promoteAndSupervise.encourage)
                let supportId ← (checked tree ⟨`support, .coordination⟩ "支持" promoteAndSupervise.support)
                let guideId ← (checked tree ⟨`guide, .coordination⟩ "引导" promoteAndSupervise.guide)
                let promotesEconomy ← checked tree ⟨`promotionEconomy, .nominal⟩ "经济"
                  promoteAndSupervise.promotionEconomy
                let target ← checked tree ⟨`development, .nominal⟩ "发展" promoteAndSupervise.development
                let actions := tree.subtrees.filter (fun branch =>
                  String.join (Tree.tokens branch) == "并对非公有制经济依法实行监督和管理")
                let [branch] := actions | none
                let regulatesEconomy ← checked branch ⟨`supervisionEconomy, .nominal⟩ "经济"
                  promoteAndSupervise.supervisionEconomy
                let implementation ← checked branch ⟨`implementation, .predicate⟩ "实行"
                  promoteAndSupervise.implementation
                let regulated ← checked branch ⟨`regulatorTarget, .modifier⟩ "对" promoteAndSupervise.regulatorTarget
                let lawful ← checked branch ⟨`accordingTo, .modifier⟩ "依" promoteAndSupervise.accordingTo
                let basis ← (checked branch ⟨`legalBasis, .modifier⟩ "法" promoteAndSupervise.legalBasis)
                let superviseId ← (checked branch ⟨`supervise, .coordination⟩ "监督" promoteAndSupervise.supervise)
                let manageId ← (checked branch ⟨`manage, .coordination⟩ "管理" promoteAndSupervise.manage)
                let inForce := if who == stateId then inScope else .negated
                let promotion := (inForce.and (nonPublic promotesEconomy)).and (promotes promotesEconomy target)
                let supervision := inForce.and (regulated nonPublic regulatesEconomy)
                return ([(.duty, encourageId, promotion), (.duty, supportId, promotion), (.duty, guideId, promotion)],
                   [(.duty, superviseId, supervision.and (lawful byLaw implementation superviseId basis)),
                    (.duty, manageId, supervision.and (lawful byLaw implementation manageId basis))])
              ) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NonPublicEconomy

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«011-NonPublicEconomy»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.LegalModel CnLaw.Objects CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.NonPublicEconomy

private def sentences := article11.reviewProjection.sentences
#guard sentences.length == 24
private def rights := sentences.filter (·.legacyDeclarationKey == `protectRights)
#guard rights.length == 6
#guard rights.map (·.source.provision.paragraph) == ["1", "1", "1", "2", "2", "2"]

#guard individualSupplement.model.expected.supplement (.established, .established, .undetermined)
  == .undetermined
#guard marketComponent.model.expected.component (.established, .negated, .negated, .established, .established)
  == .established
#guard marketComponent.model.expected.component (.established, .established, .negated, .negated, .negated)
  == .negated
#guard marketComponent.model.expected.component (.established, .negated, .negated, .undetermined, .established)
  == .undetermined

#guard (protectRights.modelAt .enacted1982).any (fun m =>
  m.expected.1.activeStatus (.established, .negated, .established, .negated, .established) == .negated)
#guard (protectRights.modelAt .amended1999).any (fun m =>
  m.expected.1.activeStatus (.established, .negated, .established, .negated, .established) == .established)
#guard (protectRights.modelAt .amended1999).any (fun m =>
  m.expected.1.activeStatus (.established, .negated, .negated, .established, .established) == .negated)
#guard (protectRights.modelAt .amended2004).any (fun m =>
  m.expected.1.activeStatus (.established, .negated, .negated, .established, .established) == .established)
#guard (protectRights.modelAt .amended2018).any (fun m =>
  m.expected.1.activeStatus (.established, .established, .negated, .negated, .undetermined) == .undetermined)

-- The historical subject choice and each protected object's own evidence
-- are read from the selected tree, not from generic unlinked inputs.
#guard (protectRights.modelAt .amended1999).any (fun m =>
  m.expected.2 .established protectRights.state
    (fun id => if id == permitPrivateEconomy.privateEconomy then .established else .negated)
    (fun law target => if law == protectRights.lawfulness && target == protectRights.right
      then .established else .undetermined)
  == [(.duty, protectRights.right, .established), (.duty, protectRights.interest, .undetermined)])
#guard (protectRights.modelAt .enacted1982).any (fun m =>
  (m.expected.2 .established protectRights.state
    (fun id => if id == permitPrivateEconomy.privateEconomy then .established else .negated)
    (fun _ _ => .established)).all (·.2.2 == .negated))

#guard permitPrivateEconomy.model.expected.permission.effect == .permission
#guard permitPrivateEconomy.model.expected.permission.activeStatus
  (.established, .established, .established, .negated, .established) == .established
#guard permitPrivateEconomy.model.expected.permission.activeStatus
  (.established, .established, .undetermined, .established, .negated) == .undetermined
#guard protectAndAdministerPrivate.model.expected.protection.activeStatus
  (.established, .established, .negated) == .negated
#guard protectAndAdministerPrivate.model.expected.administration .established .established == .established

-- Check against the pinned edition source, not against the same tree twice.
#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2, 3].all fun p =>
      let rs := sentences.filter (fun row =>
        row.source.provision.edition == ref.key && row.source.provision.paragraph == toString p)
      match sourceAt? ref 11 p with
      | none => rs.isEmpty
      | some src => !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

private def competenceExamples (e : Edition) (supervise manage : FactStatus) (development : FactStatus := .established) :
    List (List (NKind × ObjectId × FactStatus) × List (NKind × ObjectId × FactStatus)) :=
  if !(editionFamily.reference? e).any (fun ref => sentences.any (fun row =>
    row.legacyDeclarationKey == `promoteAndSupervise && row.source.provision.edition == ref.key)) then [] else
    let authored := promoteAndSupervise.syntax
    let result := (authored.layout.tree? (authored.components.map (·.text))).bind fun tree =>
      promoteAndSupervise.model.expected.evaluate tree
      .established promoteAndSupervise.state
      (fun id => if id == marketComponent.nonPublicEconomy then .established else .negated)
      (fun id target => if id == marketComponent.nonPublicEconomy && target == promoteAndSupervise.development
        then development else .negated)
      (fun implementation act basis =>
        if implementation != promoteAndSupervise.implementation || basis != promoteAndSupervise.legalBasis then .negated
        else if act == promoteAndSupervise.supervise then supervise else manage)
    result.toList

#guard (competenceExamples .amended1999 .established .established).isEmpty
#guard (competenceExamples .amended2004 .negated .established).any (fun (promote, supervise) =>
  promote == [(.duty, promoteAndSupervise.encourage, .established),
              (.duty, promoteAndSupervise.support, .established),
              (.duty, promoteAndSupervise.guide, .established)] &&
  supervise == [(.duty, promoteAndSupervise.supervise, .negated), (.duty, promoteAndSupervise.manage, .established)])
#guard (competenceExamples .amended2018 .established .undetermined).any (fun (promote, supervise) =>
  promote.all (·.2.2 == .established) &&
  supervise == [(.duty, promoteAndSupervise.supervise, .established), (.duty, promoteAndSupervise.manage, .undetermined)])

private def withoutLegalMarker (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let label := match tag with
      | .terminal category token =>
        if token.text == "法" then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else tag
      | _ => tag
    RoseTree.node label children

#guard
  let tree := promoteAndSupervise.syntax
  let bad := withoutLegalMarker tree
  (bad.components.map (·.text)) == (tree.components.map (·.text)) &&
  (bad.layout.tree? (bad.components.map (·.text))).any (fun shifted =>
    (promoteAndSupervise.model.expected.evaluate shifted .established promoteAndSupervise.state
      (fun _ => .established) (fun _ _ => .established) (fun _ _ _ => .established)).isNone)

#guard individualSupplement.termEntries.any (fun e => e.declaresTerm && e.spelling == "个体经济" &&
  e.source.provision.edition == "1982-12-04")
#guard permitPrivateEconomy.termEntries.any (fun e => e.declaresTerm && e.spelling == "私营经济" &&
  e.source.provision.edition == "1988-04-12")
#guard marketComponent.termEntries.any (fun e => e.declaresTerm && e.spelling == "非公有制经济" &&
  e.source.provision.edition == "1999-03-15")
#guard marketComponent.termEntries.any (fun e => !e.declaresTerm && e.spelling == "社会主义市场经济" &&
  e.source.provision.edition == "1999-03-15")
#guard marketComponent.marketEconomy ==
  CnLaw.Semantics.Constitution.EconomicOrder.establishSystem.market


#guard administerIndividual.model.expected.actions .established administerIndividual.state
    (fun id => if id == individualSupplement.individualEconomy then .established else .negated)
    (fun action means => if means != administerIndividual.administrativeMeans then .negated
      else if action == administerIndividual.helpIndividual then .undetermined else .established)
  == [(administerIndividual.guideIndividual, .established),
      (administerIndividual.helpIndividual, .undetermined),
      (administerIndividual.superviseIndividual, .established)]
#guard administerIndividual.termEntries.any (fun e =>
  e.declaresTerm && e.spelling == "行政管理" && e.source.provision.edition == "1982-12-04")

#guard individualSupplement.supplementTarget.subject == individualSupplement.individualEconomy
#guard individualSupplement.supplementWithSource .established (fun _ => .established)
  (fun _ _ _ => .undetermined) == .undetermined
#guard individualSupplement.supplementWithSource .established (fun _ => .established)
  (fun statute rule scope =>
    if statute == individualSupplement.individualScopeLaw &&
      rule == individualSupplement.individualScopePrescription && scope == individualSupplement.individualScope
    then .established else .negated) == .established
#guard [permitPrivateEconomy.existence, permitPrivateEconomy.development].all (fun branch =>
  permitPrivateEconomy.permissionFromSource permitPrivateEconomy.permittingState .established
    (fun key => if key == permitPrivateEconomy.privateEconomy then .established else .negated)
    (fun _ _ _ => .established)
    (fun key => if key == branch then .established else .negated) == .established)
#guard permitPrivateEconomy.permissionFromSource permitPrivateEconomy.permittingState .established
  (fun _ => .established) (fun _ _ _ => .undetermined) (fun _ => .established) == .undetermined

#guard marketComponent.componentTarget.subject == marketComponent.marketEconomy
#guard marketComponent.componentTarget.property.2.1 != individualSupplement.supplementRelation
#guard marketComponent.componentFromSource .established
  (fun head character =>
    if head == marketComponent.nonPublicEconomy && character == marketComponent.nonPublicCharacter
      then .established else .negated)
  (fun statute provision scope =>
    if statute == marketComponent.marketScopeLaw && provision == marketComponent.marketScopeProvision &&
        scope == marketComponent.marketScope then .established else .negated) == .established
#guard marketComponent.componentFromSource .established
  (fun head character =>
    if head == marketComponent.listedPrivateHead && character == marketComponent.listedPrivateCharacter
      then .established else .negated)
  (fun _ _ _ => .undetermined) == .undetermined
#guard marketComponent.componentFromSource .established
  (fun head character =>
    if head == marketComponent.listedPrivateHead && character == marketComponent.listedIndividualCharacter
      then .established else .negated)
  (fun _ _ _ => .established) == .negated

-- Later inclusion of other non-public economies must not change rights in the earlier edition.
private def otherRightsAt (edition : Edition) (rightsStatus interestsStatus : FactStatus) :=
  (protectRights.modelAt edition).map fun m =>
    m.expected.2 .established protectRights.state
      (fun id => if id == marketComponent.nonPublicEconomy then .established else .negated)
      (fun law target => if law != protectRights.lawfulness then .negated
        else if target == protectRights.right then rightsStatus
        else if target == protectRights.interest then interestsStatus else .negated)

#guard otherRightsAt .amended1999 .established .established
  == some [(.duty, protectRights.right, .negated), (.duty, protectRights.interest, .negated)]
#guard otherRightsAt .amended2004 .negated .undetermined
  == some [(.duty, protectRights.right, .negated), (.duty, protectRights.interest, .undetermined)]
#guard otherRightsAt .amended2018 .undetermined .established
  == some [(.duty, protectRights.right, .undetermined), (.duty, protectRights.interest, .established)]

#guard administerIndividual.meansKind.subject == administerIndividual.administrativeMeans
#guard (administerIndividual.actions .established administerIndividual.state (fun _ => .established)
  (fun _ means => if means == administerIndividual.publicAdministration then .established else .undetermined)).all
  (fun (_, status) => status == .undetermined)
#guard privateSupplement.supplementRelation.subject == permitPrivateEconomy.privateEconomy
#guard privateSupplement.supplementRelation.property.1 != permitPrivateEconomy.privateEconomy
#guard privateSupplement.supplementFromSource .established
  (fun subject character =>
    if subject == permitPrivateEconomy.privateEconomy && character == permitPrivateEconomy.privateCharacter
      then .established else .negated) == .established
#guard privateSupplement.supplementFromSource .established
  (fun subject character =>
    if subject == individualSupplement.individualEconomy && character == individualSupplement.individualCharacter
      then .established else .negated) == .negated
#guard privateSupplement.supplementFromSource .undetermined (fun _ _ => .established) == .undetermined

#guard protectAndAdministerPrivate.protectedObjects .established protectAndAdministerPrivate.state
  (fun id nature => if id == permitPrivateEconomy.privateEconomy && nature == permitPrivateEconomy.privateCharacter
    then .established else .negated)
  (fun _ key => if key == protectAndAdministerPrivate.right then .negated else .undetermined)
  == [(.duty, protectAndAdministerPrivate.right, .negated), (.duty, protectAndAdministerPrivate.interest, .undetermined)]
#guard protectAndAdministerPrivate.regulation .established protectAndAdministerPrivate.state
  (fun id _ => if id == permitPrivateEconomy.privateEconomy then .established else .negated)
  (fun implementation key => if implementation != protectAndAdministerPrivate.implementation then .negated
    else if key == protectAndAdministerPrivate.supervise then .undetermined else .established)
  == [(protectAndAdministerPrivate.guide, .established), (protectAndAdministerPrivate.supervise, .undetermined),
      (protectAndAdministerPrivate.manage, .established)]
#guard (protectAndAdministerPrivate.regulation .established protectAndAdministerPrivate.state
  (fun id _ => if id == individualSupplement.individualEconomy then .established else .negated)
  (fun _ _ => .established)).all (·.2 == .negated)
#guard (administerIndividualAndPrivate.regulation .established administerIndividualAndPrivate.state
  (fun id nature => if id == individualSupplement.individualEconomy && nature == individualSupplement.individualCharacter
    then .established else .negated)
  (fun implementation key => if implementation == administerIndividualAndPrivate.implementation
    then if key == protectAndAdministerPrivate.manage then .undetermined else .established else .negated))
  == [(protectAndAdministerPrivate.guide, .established), (protectAndAdministerPrivate.supervise, .established),
      (protectAndAdministerPrivate.manage, .undetermined)]
#guard (administerIndividualAndPrivate.regulation .established administerIndividualAndPrivate.state
  (fun id _ => if id == marketComponent.nonPublicEconomy then .established else .negated)
  (fun _ _ => .established)).all (·.2 == .negated)


-- Unknown development scope affects every promotion duty, not either regulatory duty.
#guard (competenceExamples .amended2018 .established .established .undetermined).any (fun (promotion, regulation) =>
  promotion.all (·.2.2 == .undetermined) && regulation.all (·.2.2 == .established))

-- The two supervision actions must each read their own legal evidence.
#guard [CnLaw.Organization.FactStatus.established, .negated, .undetermined].all (fun a =>
  [CnLaw.Organization.FactStatus.established, .negated, .undetermined].all (fun b =>
    (competenceExamples .amended2018 a b .established).any (fun (promotion, regulation) =>
      promotion.all (·.2.2 == .established) && regulation.map (·.2.2) == [a, b])))
CNLAW-END-TESTS -/
