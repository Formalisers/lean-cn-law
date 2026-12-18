import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：社会主义经济制度、所有制与分配

把经济制度的基础、公有制列举、原则以及初级阶段的两项制度分开。
1999 年合并旧第二款、调整一处标点并新增第二款；法源版次、款号和
适用的社会主义初级阶段不是同一条件。本文不据所有制类型认定具体财产权。
-/

namespace CnLaw.Semantics.Constitution.EconomicSystem

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article6
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国的社会主义经济制度的基础是生产资料的社会主义公有制，即全民所有制和劳动群众集体所有制。
  | S publicOwnershipFoundation source 6 "1"
    -- AI 层级原文：名词短语｜中华人民共和国的社会主义经济制度的基础
    | NOUN
      -- AI 层级原文：名词短语·修饰｜中华人民共和国的社会主义经济制度的
      | NOUN .adjunction
        -- AI 层级原文：名词短语·修饰｜中华人民共和国的
        | NOUN .adjunction
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm =>
                model_word root_field state : OrgId := stateNature.subject.id =>
                  { explanation := "复用第一条国家主体；这里限定经济制度的归属。",
                    value := .term state }
          | PART "的" []
        -- AI 层级原文：名词短语｜社会主义经济制度
        | NOUN
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm =>
                model_word root_field systemDescription : ObjectId := stateNature.ideology =>
                  { explanation := "这里限定经济制度，不把它代替本句具体的经济制度概念。",
                    value := .term systemDescription }
          | NOUN "经济"
          | NOUN "制度" =>
              model_word root_field economicSystem : ObjectId := ⟨"cn.constitution.art6.socialistEconomicSystem"⟩ =>
                { explanation := "被说明其基础的经济制度，不与后文某一所有制形式等同。",
                  value := .term economicSystem }
        | PART "的" []
      | NOUN "基础" =>
          model_word root_field basisRelation : ObjectId := ⟨"cn.constitution.art6.economicBasis"⟩ =>
            { explanation := "说明何者构成该经济制度的基础，不把基础等同于制度的全部。",
              value := .term basisRelation }
    | AUX "是"
    -- AI 层级原文：名词短语｜生产资料的社会主义公有制
    | NOUN
      -- AI 层级原文：名词短语·修饰｜生产资料的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜生产资料
        | NOUN
          | NOUN "生产"
          | NOUN "资料" =>
              model_word root_field productionMeans : ObjectId := ⟨"cn.constitution.art6.meansOfProduction"⟩ =>
                { explanation := "限定本句公有制所指的财产对象范围，具体资产归属另核。",
                  value := .term productionMeans }
        | PART "的" []
      -- AI 层级原文：名词短语｜社会主义公有制
      | NOUN
        | NOUN "社会主义"
        | NOUN "公有制" =>
            model_word root_field publicOwnership : ObjectId := ⟨"cn.constitution.art6.socialistPublicOwnership"⟩ =>
              { explanation := "句中被认作经济制度基础的所有制；下文「即」列出两种形式。",
                value := .term publicOwnership }
    | PUNCT "，"
    | ADV "即"
    -- AI 层级原文：名词短语｜全民所有制和劳动群众集体所有制
    | NOUN
      -- AI 层级原文：名词短语｜全民所有制
      | NOUN
        | NOUN "全民"
        | NOUN "所有制" =>
            model_word root_field ownershipByAll : ObjectId := ⟨"cn.constitution.art6.ownershipByAllPeople"⟩ =>
              { explanation := "社会主义公有制的一种形式，不把它直接解释成每个人对具体资产享有同一份额。",
                value := .term ownershipByAll }
      | CCONJ "和" []
      -- AI 层级原文：名词短语｜劳动群众集体所有制
      | NOUN .conj
        -- AI 层级原文：名词短语·修饰｜劳动群众
        | NOUN .adjunction
          | NOUN "劳动"
          | NOUN "群众"
        | NOUN "集体"
        | NOUN "所有制" =>
            model_word root_field collectiveOwnership : ObjectId := ⟨"cn.constitution.art6.collectiveOwnershipByWorkers"⟩ =>
              { explanation := "劳动群众集体所有制是另一种形式；本句未确认具体集体或资产权利。",
                value := .term collectiveOwnership }
      , { description := "「即」说明社会主义公有制在本句中的两种构成形式。" }
    | PUNCT "。"

  -- AI 层级原文：句子｜社会主义公有制消灭人剥削人的制度，实行各尽所能，按劳分配的原则。
  | S publicOwnershipPrinciples source
      (open publicOwnershipPrinciples in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let newer := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1999).contains edition
            let source ← if newer then
              CnLaw.Generated.Constitution.RetainedParagraphs.fullStopSentenceAt? ref 6 1 1
            else CnLaw.Generated.Constitution.RetainedParagraphs.fullStopSentenceAt? ref 6 2 0
            return {
              source := source
              methods := [.literal]
              conclusion := "同一公有制说明消灭人剥削人的制度，并实行各尽所能、按劳分配的原则。"
              scopeNote := "不把制度层面的表述作为个案事实；本句没有具体分配率。"
            },
         fun _ tree => do
            let owner ← (ownerAtNode tree).join
            let [abolish, exploitation, implement, contribution, distribution] ←
              [abolishAtNode, exploitationAtNode, implementAtNode, contributionAtNode, distributionAtNode].mapM
                (fun read => (read tree).join) | none
            return (owner, (abolish, exploitation), (implement, [contribution, distribution]))⟩)
    -- AI 层级原文：名词短语｜社会主义公有制
    | NOUN
      | NOUN "社会主义"
      | NOUN "公有制" =>
          model_word owner : ObjectId := publicOwnershipFoundation.publicOwnership
            at_slot ⟨`owner, .nominal⟩ =>
            { explanation := "沿用首句所说的公有制，两项谓语均属于这个制度层次。",
              value := .term owner }
    -- AI 层级原文：动词短语｜消灭人剥削人的制度，实行各尽所能，按劳分配的原则
    | VERB
      -- AI 层级原文：动词短语｜消灭人剥削人的制度
      | VERB
        | VERB "消灭" =>
            model_word abolish : ObjectId := ⟨"cn.constitution.art6.eliminateExploitationSystem"⟩
              at_slot ⟨`abolish, .predicate⟩ =>
              { explanation := "本句以「人剥削人的制度」为对象，不由此推断个案没有剥削事实。",
                value := .term abolish }
        -- AI 层级原文：名词短语｜人剥削人的制度
        | NOUN
          -- AI 层级原文：动词短语·修饰｜人剥削人的
          | VERB .adjunction
            | NOUN "人"
            | VERB "剥削"
            | NOUN "人"
            | PART "的" []
          | NOUN "制度" =>
              model_word exploitation : ObjectId := ⟨"cn.constitution.art6.systemOfExploitation"⟩
                at_slot ⟨`exploitation, .nominal⟩ =>
                { explanation := "被说明的对象是制度，不把两个「人」当成已经指明的现实个人。",
                  value := .term exploitation }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜实行各尽所能，按劳分配的原则
      | VERB .conj
        | VERB "实行" =>
            model_word implement : ObjectId := ⟨"cn.constitution.art6.implementDistributionPrinciples"⟩
              at_slot ⟨`implement, .predicate⟩ =>
              { explanation := "作用于两个并列成分所限定的原则，不与消灭制度合成同一行为。",
                value := .term implement }
        -- AI 层级原文：名词短语｜各尽所能，按劳分配的原则
        | NOUN
          -- AI 层级原文：动词短语·修饰｜各尽所能，按劳分配的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜各尽所能
            | VERB
              | ADV "各"
              | VERB "尽" =>
                  model_word contribution : ObjectId := ⟨"cn.constitution.art6.contributeAccordingToAbility"⟩
                    at_slot ⟨`contribution, .predicate⟩ =>
                    { explanation := "贡献一侧的原则，不能从能力推定具体贡献数额。",
                      value := .term contribution }
              -- AI 层级原文：名词短语｜所能
              | NOUN
                | PART "所"
                | AUX "能"
            | ([node_version retained_from .enacted1982 through .amended1993 =>
                  ClauseTree.writtenToken .PUNCT "，",
                node_version retained_from .amended1999 =>
                  ClauseTree.writtenToken .PUNCT "、"])
            -- AI 层级原文：动词短语｜按劳分配
            | VERB .conj
              -- AI 层级原文：介词短语·修饰｜按劳
              | ADP .adjunction
                | ADP "按"
                | NOUN "劳"
              | VERB "分配" =>
                  model_word distribution : ObjectId := ⟨"cn.constitution.art6.distributeAccordingToWork"⟩
                    at_slot ⟨`distribution, .predicate⟩ =>
                    { explanation := "分配一侧的原则；1999 年的顿号使并列读法更明确，但不独自证明法律含义变更。",
                      value := .term distribution }
            | PART "的"
          | NOUN "原则"
    | PUNCT "。"

  -- AI 层级原文：句子｜国家在社会主义初级阶段，坚持公有制为主体、多种所有制经济共同发展的基本经济制度，坚持按劳分配为主体、多种分配方式并存的分配制度。
  | S primaryStageSystems source 6 "2" retained_from .amended1999
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "国家是两项制度的共同主体；本款不指定具体机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜在社会主义初级阶段，坚持公有制为主体、多种所有制经济共同发展的基本经济制度，坚持按劳分配为主体、多种分配方式并存的分配制度
    | VERB
      -- AI 层级原文：介词短语·修饰｜在社会主义初级阶段
      | ADP .adjunction
        | ADP "在"
        -- AI 层级原文：名词短语｜社会主义初级阶段
        | NOUN
          | NOUN "社会主义"
          | ADJ "初级"
          | NOUN "阶段" =>
              model_word root_field primaryStage : ObjectId := ⟨"cn.constitution.art6.primaryStageOfSocialism"⟩ =>
                { explanation := "限定两个「坚持」的适用语境；修正生效日不等同于初级阶段的起止日。",
                  value := .term primaryStage }
        , { description := "初级阶段共同限定两个坚持谓语。", adjunctDistribution := .distributive }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜坚持公有制为主体、多种所有制经济共同发展的基本经济制度，坚持按劳分配为主体、多种分配方式并存的分配制度
      | VERB
        -- AI 层级原文：动词短语｜坚持公有制为主体、多种所有制经济共同发展的基本经济制度
        | VERB
          | VERB "坚持"
          -- AI 层级原文：名词短语｜公有制为主体、多种所有制经济共同发展的基本经济制度
          | NOUN
            -- AI 层级原文：动词短语·修饰｜公有制为主体、多种所有制经济共同发展的
            | VERB .adjunction
              -- AI 层级原文：从句｜公有制为主体
              | S
                | NOUN "公有制" =>
                    model_word root_field publicComponent : ObjectId := publicOwnershipFoundation.publicOwnership =>
                      { explanation := "在基本经济制度中为主体，约束不同于首句「基础」。",
                        value := .term publicComponent }
                | AUX "为"
                | NOUN "主体"
              | PUNCT "、"
              -- AI 层级原文：从句｜多种所有制经济共同发展
              | S .conj
                -- AI 层级原文：名词短语｜多种所有制经济
                | NOUN
                  | DET "多种"
                  | NOUN "所有制"
                  | NOUN "经济" =>
                      model_word root_field multipleOwnership : ObjectId := ⟨"cn.constitution.art6.multipleOwnershipEconomies"⟩ =>
                        { explanation := "不同所有制经济共同发展；原文不列尽类别或固定市场份额。",
                          value := .term multipleOwnership }
                | ADV "共同"
                | VERB "发展"
              | PART "的" []
            -- AI 层级原文：名词短语｜基本经济制度
            | NOUN
              | ADJ "基本"
              | NOUN "经济"
              | NOUN "制度" =>
                  model_word root_field basicEconomicSystem : ObjectId := ⟨"cn.constitution.art6.basicEconomicSystem"⟩ =>
                    { explanation := "两个定语并列共同限定同一个经济制度。",
                      value := .term basicEconomicSystem }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜坚持按劳分配为主体、多种分配方式并存的分配制度
        | VERB .conj
          | VERB "坚持"
          -- AI 层级原文：名词短语｜按劳分配为主体、多种分配方式并存的分配制度
          | NOUN
            -- AI 层级原文：动词短语·修饰｜按劳分配为主体、多种分配方式并存的
            | VERB .adjunction
              -- AI 层级原文：从句｜按劳分配为主体
              | S
                -- AI 层级原文：动词短语｜按劳分配
                | VERB
                  -- AI 层级原文：介词短语·修饰｜按劳
                  | ADP .adjunction
                    | ADP "按"
                    | NOUN "劳"
                  | VERB "分配" =>
                      model_word root_field workBasedDistribution : ObjectId := publicOwnershipPrinciples.distribution =>
                        { explanation := "沿用首款按劳分配的概念；这里说明在分配制度中居主体地位。",
                          value := .term workBasedDistribution }
                | AUX "为"
                | NOUN "主体"
              | PUNCT "、"
              -- AI 层级原文：从句｜多种分配方式并存
              | S .conj
                -- AI 层级原文：名词短语｜多种分配方式
                | NOUN
                  | DET "多种"
                  | NOUN "分配"
                  | NOUN "方式" =>
                      model_word root_field multipleMethods : ObjectId := ⟨"cn.constitution.art6.multipleDistributionMethods"⟩ =>
                        { explanation := "原文允许多种分配方式并存，不据此直接认定某一特定方式的适用。",
                          value := .term multipleMethods }
                | VERB "并存"
              | PART "的" []
            -- AI 层级原文：名词短语｜分配制度
            | NOUN
              | NOUN "分配"
              | NOUN "制度" =>
                  model_word root_field distributionSystem : ObjectId := ⟨"cn.constitution.art6.distributionSystem"⟩ =>
                    { explanation := "与前一分句的基本经济制度并列，不共享其中心词。",
                      value := .term distributionSystem }
        , { description := "前置社会主义初级阶段同时限定两项制度；具体阶段为外部事实。",
            formalization := fun node =>
              model_phrase root_field inStage :
                (FactStatus → FactStatus → FactStatus) := FactStatus.and => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EconomicSystem
