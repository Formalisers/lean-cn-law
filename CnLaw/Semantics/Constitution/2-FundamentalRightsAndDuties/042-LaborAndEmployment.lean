import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»

/-!
# 宪法第二章：劳动、就业和劳动保障

劳动的权利与义务分别记载。「在发展生产的基础上」限定提高劳动报酬
和福利待遇，不限定前列就业条件、劳动保护和工作条件。第三款的企业
字样在 1993 年更新；提倡义务劳动不等于本句设处罚规则。第四款训练
针对就业前的公民，并受必要性限定。
-/
namespace CnLaw.Semantics.Constitution.LaborAndEmployment

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.StateEnterprise
open CnLaw.Generated.Constitution.RetainedParagraphs

formalized_article article42
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民有劳动的权利和义务。
  | S laborRights source 42 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word root_field workerCitizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "复用公民身份；不把劳动资格等同于国籍。", value := .term workerCitizen }
    -- AI 层级原文：动词短语｜有劳动的权利和义务
    | VERB
      | VERB "有" =>
          model_word links : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
            { explanation := "同一劳动概念分别承载权利和义务。", value := .term links }
      -- AI 层级原文：名词短语｜劳动的权利和义务
      | NOUN
        -- AI 层级原文：名词短语·修饰｜劳动的
        | NOUN .adjunction
          | NOUN "劳动" export_term laborTerm =>
              model_word labor : ObjectId := ⟨"cn.constitution.art42.labor"⟩ =>
                { explanation := "本条针对公民劳动，与劳动者身份、就业阶段分别核对。", value := .term labor }
          | PART "的" []
        | NOUN "权利" =>
            model_word laborRight : NKind := .right =>
              { explanation := "确认公民有劳动的权利。", value := .term laborRight }
        | CCONJ "和" []
        | NOUN "义务" .conj =>
            model_word laborDuty : NKind := .duty =>
              { explanation := "确认原则性义务，不得从本句推出强制方法或处罚。", value := .term laborDuty }
      , { formalization := fun node =>
          model_phrase root_field rightAndDuty : (CnLaw.RulePair.Rule (FactStatus × FactStatus) (List NKind × ObjectId) FactStatus) :=
            { applies := fun (scope, citizen) => laborRights.links scope citizen
              blocked := fun _ => .negated
              effect := ([laborRights.laborRight, laborRights.laborDuty], laborRights.labor) } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家通过各种途径，创造劳动就业条件，加强劳动保护，改善劳动条件，并在发展生产的基础上，提高劳动报酬和福利待遇。
  | S employmentMeasures source 42 "2"
    | NOUN "国家" =>
        model_word government : OrgId := stateNature.subject.id =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。", value := .term government }
    -- AI 层级原文：动词短语｜通过各种途径，创造劳动就业条件，加强劳动保护，改善劳动条件
    | VERB
      -- AI 层级原文：介词短语·修饰｜通过各种途径
      | ADP .adjunction
        | ADP "通过" []
        -- AI 层级原文：名词短语｜各种途径
        | NOUN
          | DET "各种" =>
              model_word openChannelScope : ObjectId := ⟨"cn.constitution.art42.openChannelScope"⟩ =>
                { explanation := "途径为开放范围，不列举或限定单一方式。", value := .term openChannelScope }
          | NOUN "途径" =>
              model_word channels : ObjectId := ⟨"cn.constitution.art42.channels"⟩ =>
                { explanation := "核对具体措施采用的途径，不能用来判定义务是否存在。", value := .term channels }
          , { formalization := fun node => model_phrase channelScope : (PropertyAttribution ObjectId ObjectId) :=
                ⟨employmentMeasures.channels, employmentMeasures.openChannelScope⟩ => node }
        , { description := "通过各种途径直接统领以下三项措施；不指定唯一途径，也不预断措施已实施。"
            adjunctDistribution := .distributive }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜创造劳动就业条件，加强劳动保护，改善劳动条件
      | VERB
        -- AI 层级原文：动词短语｜创造劳动就业条件
        | VERB
          | VERB "创造" =>
              model_word measureDuty : NKind := .duty =>
                { explanation := "国家创造就业条件，不预先判定某人已获工作。", value := .term measureDuty }
          -- AI 层级原文：名词短语｜劳动就业条件
          | NOUN
            | NOUN "劳动" =>
                use_term laborRights.laborTerm =>
                  model_word employmentLabor : ObjectId := laborRights.labor =>
                    { explanation := "复用本条劳动概念。", value := .term employmentLabor }
            | NOUN "就业" export_term employmentTerm =>
                model_word employment : ObjectId := ⟨"cn.constitution.art42.employment"⟩ =>
                  { explanation := "与就业相关的制度环境，不同于单笔雇佣。", value := .term employment }
            | NOUN "条件" =>
                model_word employmentConditions : ObjectId := ⟨"cn.constitution.art42.employmentConditions"⟩ =>
                  { explanation := "就业条件作为国家措施的对象。", value := .term employmentConditions }
        | PUNCT "，" []
        -- AI 层级原文：动词短语｜加强劳动保护
        | VERB .conj
          | VERB "加强" =>
              model_word strengthen : ObjectId := ⟨"cn.constitution.art42.strengthen"⟩ =>
                { explanation := "加强劳动保护是单独提出的措施。", value := .term strengthen }
          -- AI 层级原文：名词短语｜劳动保护
          | NOUN
            | NOUN "劳动" =>
                use_term laborRights.laborTerm =>
                  model_word protectedLabor : ObjectId := laborRights.labor =>
                    { explanation := "与本条第一款劳动相连。", value := .term protectedLabor }
            | NOUN "保护" =>
                model_word laborProtection : ObjectId := ⟨"cn.constitution.art42.laborProtection"⟩ =>
                  { explanation := "劳动保护，不等同于改善所有工作条件。", value := .term laborProtection }
        | PUNCT "，" []
        -- AI 层级原文：动词短语｜改善劳动条件
        | VERB .conj
          | VERB "改善" =>
              model_word improve : ObjectId := ⟨"cn.constitution.art42.improve"⟩ =>
                { explanation := "劳动条件改善独立于前两项。", value := .term improve }
          -- AI 层级原文：名词短语｜劳动条件
          | NOUN
            | NOUN "劳动" =>
                use_term laborRights.laborTerm =>
                  model_word conditionsLabor : ObjectId := laborRights.labor =>
                    { explanation := "与第一款劳动同义。", value := .term conditionsLabor }
            | NOUN "条件" =>
                model_word workingConditions : ObjectId := ⟨"cn.constitution.art42.workingConditions"⟩ =>
                  { explanation := "这里是从事劳动的工作条件。", value := .term workingConditions }
        , { formalization := fun node =>
            model_phrase root_field unconditionalMeasures : (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus)) (NKind × List ObjectId) FactStatus) :=
              { applies := fun (scope, actor) => scope.and (actor employmentMeasures.government)
                blocked := fun _ => .negated
                effect := (employmentMeasures.measureDuty, [employmentMeasures.employmentConditions, employmentMeasures.laborProtection, employmentMeasures.workingConditions]) } =>
            model_phrase root_field measureMethodStatus : (ObjectId → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun target evidence => if unconditionalMeasures.effect.2.contains target then
                  evidence target employmentMeasures.channels
                else .undetermined) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜并在发展生产的基础上，提高劳动报酬和福利待遇
    | VERB
      | ADV "并"
      -- AI 层级原文：名词短语｜在发展生产的基础上
      | NOUN .advmod
        | ADP "在"
        -- AI 层级原文：动词短语·修饰｜发展生产的
        | VERB .adjunction
          | VERB "发展" =>
              model_word developProduction : ObjectId := ⟨"cn.constitution.art42.developProduction"⟩ =>
                { explanation := "生产发展属于提高待遇的基础。", value := .term developProduction }
          | NOUN "生产" =>
              model_word production : ObjectId := ⟨"cn.constitution.art42.production"⟩ =>
                { explanation := "社会生产；不能把另一阶段或无关产业的记录直接作为本项证据。", value := .term production }
          | PART "的"
        | NOUN "基础" =>
            model_word productionBasis : ObjectId := ⟨"cn.constitution.art42.productionBasis"⟩ =>
              { explanation := "限定提高劳动报酬和福利待遇，不及前列三个动词。", value := .term productionBasis }
        | ADP "上"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜提高劳动报酬和福利待遇
      | VERB
        | VERB "提高" =>
            model_word raise : ObjectId := ⟨"cn.constitution.art42.raise"⟩ =>
              { explanation := "两个待遇对象共享提高这一措施。", value := .term raise }
        -- AI 层级原文：名词短语｜劳动报酬和福利待遇
        | NOUN
          -- AI 层级原文：名词短语｜劳动报酬
          | NOUN
            | NOUN "劳动" =>
                use_term laborRights.laborTerm =>
                  model_word rewardedLabor : ObjectId := laborRights.labor =>
                    { explanation := "复用第一款劳动。", value := .term rewardedLabor }
            | NOUN "报酬" =>
                model_word remuneration : ObjectId := ⟨"cn.constitution.art42.remuneration"⟩ =>
                  { explanation := "劳动报酬，独立于福利待遇。", value := .term remuneration }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜福利待遇
          | NOUN .conj
            | NOUN "福利" =>
                model_word welfare : ObjectId := ⟨"cn.constitution.art42.welfare"⟩ =>
                  { explanation := "福利是这里待遇的类别。", value := .term welfare }
            | NOUN "待遇" =>
                model_word benefits : ObjectId := ⟨"cn.constitution.art42.benefits"⟩ =>
                  { explanation := "福利待遇与劳动报酬并列。", value := .term benefits }
      , { formalization := fun node =>
          model_phrase root_field qualifiedImprovement : (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus) × (ObjectId → FactStatus)) (NKind × List ObjectId) FactStatus) :=
            { applies := fun (scope, actor, evidence) => scope.and ((actor employmentMeasures.government).and
                (evidence employmentMeasures.productionBasis))
              blocked := fun _ => .negated
              effect := (employmentMeasures.measureDuty, [employmentMeasures.remuneration, employmentMeasures.benefits]) } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜劳动是一切有劳动能力的公民的光荣职责。
  | S capableLabor source 42 "3"
    | NOUN "劳动" =>
        use_term laborRights.laborTerm =>
          model_word coveredLabor : ObjectId := laborRights.labor =>
            { explanation := "复用第一款的劳动。", value := .term coveredLabor }
    | VERB "是" =>
        model_word links : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
          { explanation := "把劳动归为适格公民的职责。", value := .term links }
    -- AI 层级原文：名词短语｜一切有劳动能力的公民的光荣职责
    | NOUN
      | DET "一切"
      -- AI 层级原文：动词短语·修饰｜有劳动能力的
      | VERB .adjunction
        | VERB "有" =>
            model_word capacityPossession : ObjectId := ⟨"cn.constitution.art42.capacityPossession"⟩ =>
              { explanation := "核实同一个公民的劳动能力。", value := .term capacityPossession }
        -- AI 层级原文：名词短语｜劳动能力
        | NOUN
          | NOUN "劳动" =>
              use_term laborRights.laborTerm =>
                model_word capacityLabor : ObjectId := laborRights.labor =>
                  { explanation := "劳动是能力的具体领域。", value := .term capacityLabor }
          | NOUN "能力" =>
              model_word capacity : ObjectId := ⟨"cn.constitution.art42.capacity"⟩ =>
                { explanation := "劳动能力须依证据判断，不因国籍或年龄自动推出。", value := .term capacity }
        | PART "的"
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word root_field citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "复用公民身份；不把劳动资格等同于国籍。", value := .term citizen }
      | PART "的"
      | ADJ "光荣" =>
          model_word honorable : ObjectId := ⟨"cn.constitution.art42.honorable"⟩ =>
            { explanation := "职责的价值表达，不推出处罚。", value := .term honorable }
      | NOUN "职责" =>
          model_word capacityModality : NKind := .duty =>
            { explanation := "有劳动能力的公民的职责。", value := .term capacityModality }
      , { formalization := fun node =>
          model_phrase root_field capacityDuty : (CnLaw.RulePair.Rule (FactStatus × FactStatus × (ObjectId → FactStatus)) (NKind × ObjectId) FactStatus) :=
            { applies := fun (scope, citizen, facts) => capableLabor.links scope (citizen.and (facts capableLabor.capacity))
              blocked := fun _ => .negated
              effect := (capableLabor.capacityModality, capableLabor.coveredLabor) } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国营企业和城乡集体经济组织的劳动者都应当以国家主人翁的态度对待自己的劳动。
  | S conductAtWork source
      (open conductAtWork in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 42 3 1
            return { source := source, methods := [.literal]
                     conclusion := "核当版所列两类组织的劳动者对待本人劳动的态度。"
                     scopeNote := "1993 年把国营企业改为国有企业，不自动认定任何具体企业。" },
          fun edition tree => do
            let old ← tree.boundWordValueAt ⟨`stateEnterpriseOld, .nominal⟩ "国营企业" stateEnterpriseOld
            let new ← tree.boundWordValueAt ⟨`stateEnterpriseNew, .nominal⟩ "国有企业" stateEnterpriseNew
            let [(enterprise, ownership)] := [old, new].filterMap id | none
            let modern := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1993).contains edition
            guard (new.isSome == modern && old.isSome != modern)
            let collective ← (tree.boundWordValueAt ⟨`collectiveOrganization, .nominal⟩ "集体经济组织" collectiveOrganization).join
            let modality ← (tree.boundWordValueAt ⟨`workDuty, .predicate⟩ "应当" workDuty).join
            let requiredAttitude ← (tree.boundWordValueAt ⟨`attitude, .nominal⟩ "态度" attitude).join
            return ({
              applies := fun (scope, worker, enterpriseEvidence, collectiveEvidence) =>
                scope.and (worker.and ((enterpriseEvidence enterprise ownership).or (collectiveEvidence collective)))
              blocked := fun _ => FactStatus.negated
              effect := (modality, requiredAttitude) } : CnLaw.RulePair.Rule
                (FactStatus × FactStatus × (ObjectId → ObjectId → FactStatus) × (ObjectId → FactStatus)) (NKind × ObjectId) FactStatus)⟩)
    -- AI 层级原文：名词短语｜国营企业和城乡集体经济组织的劳动者
    | NOUN
      -- AI 层级原文：名词短语·修饰｜国营企业和城乡集体经济组织的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜国营企业和城乡集体经济组织
        | NOUN
          | ([node_version retained_from .enacted1982 through .amended1988 =>
                (| NOUN
                  | NOUN "国营企业" =>
                      model_word stateEnterpriseOld : ObjectId × ObjectId :=
                        (operateAutonomously.runEnterprise, operateAutonomously.stateRun)
                        at_slot ⟨`stateEnterpriseOld, .nominal⟩ =>
                          { explanation := "1982 与 1988 版的国营企业；须按当版标准识别。",
                            value := .term stateEnterpriseOld.2 }),
              node_version retained_from .amended1993 =>
                (| NOUN
                  | NOUN "国有企业" =>
                      model_word stateEnterpriseNew : ObjectId × ObjectId :=
                        (operateAutonomously.ownedEnterprise, operateAutonomously.stateOwned)
                        at_slot ⟨`stateEnterpriseNew, .nominal⟩ =>
                          { explanation := "1993 年采用国有企业。与第十六条保持同一类别标识，认定由实际版次和证据决定。",
                            value := .term stateEnterpriseNew.2 })])
          | CCONJ "和"
          -- AI 层级原文：名词短语｜城乡集体经济组织
          | NOUN .conj
            | NOUN "城乡" =>
                model_word urbanRural : ObjectId := ⟨"cn.constitution.art42.urbanRural"⟩ =>
                  { explanation := "同时指城镇和乡村，不限农村。", value := .term urbanRural }
            | NOUN "集体经济组织" =>
                model_word collectiveOrganization : ObjectId := ⟨"cn.constitution.art42.collectiveOrganization"⟩ at_slot ⟨`collectiveOrganization, .nominal⟩ =>
                  { explanation := "另一并列机构类别；须核劳动者与该组织的关系。", value := .term collectiveOrganization }
        | PART "的"
      | NOUN "劳动者" =>
          model_word worker : ObjectId := ⟨"cn.constitution.art42.worker"⟩ =>
            { explanation := "限定为在上述两类组织劳动的人。", value := .term worker }
    -- AI 层级原文：动词短语｜都应当以国家主人翁的态度对待自己的劳动
    | VERB
      | ADV "都"
      | AUX "应当" =>
          model_word workDuty : NKind := .duty at_slot ⟨`workDuty, .predicate⟩ =>
            { explanation := "保留该职责的规范表达，不另设处罚。", value := .term workDuty }
      -- AI 层级原文：名词短语｜以国家主人翁的态度
      | NOUN .advmod
        | ADP "以"
        | NOUN "国家" =>
            model_word country : OrgId := stateNature.subject.id =>
              { explanation := "主人翁所指的国家。", value := .term country }
        | NOUN "主人翁" =>
            model_word master : ObjectId := ⟨"cn.constitution.art42.master"⟩ =>
              { explanation := "态度措辞不同于生产资产所有权。", value := .term master }
        | PART "的"
        | NOUN "态度" =>
            model_word attitude : ObjectId := ⟨"cn.constitution.art42.attitude"⟩ at_slot ⟨`attitude, .nominal⟩ =>
              { explanation := "本句描述对待劳动的态度。", value := .term attitude }
      | VERB "对待" =>
          model_word treat : ObjectId := ⟨"cn.constitution.art42.treat"⟩ =>
            { explanation := "对待自己的劳动。", value := .term treat }
      -- AI 层级原文：名词短语｜自己的劳动
      | NOUN
        | PRON "自己" =>
            model_word self : ObjectId := ⟨"cn.constitution.art42.self"⟩ =>
              { explanation := "指当前劳动者本人。", value := .term self }
        | PART "的"
        | NOUN "劳动" =>
            use_term laborRights.laborTerm =>
              model_word ownLabor : ObjectId := laborRights.labor =>
                { explanation := "同一劳动概念。", value := .term ownLabor }

    | PUNCT "。"

  -- AI 层级原文：句子｜国家提倡社会主义劳动竞赛，奖励劳动模范和先进工作者。
  | S promoteAndReward source 42 "3"
    | NOUN "国家" =>
        model_word government : OrgId := stateNature.subject.id =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。", value := .term government }
    -- AI 层级原文：动词短语｜提倡社会主义劳动竞赛
    | VERB
      | VERB "提倡" =>
          model_word encourage : NKind := .other =>
            { explanation := "提倡不是设置强制参加义务。", value := .term encourage }
      -- AI 层级原文：名词短语｜社会主义劳动竞赛
      | NOUN
        | NOUN "社会主义" =>
            model_word socialism : ObjectId := stateNature.ideology =>
              { explanation := "限定劳动竞赛的性质。", value := .term socialism }
        | NOUN "劳动" =>
            use_term laborRights.laborTerm =>
              model_word competitionLabor : ObjectId := laborRights.labor =>
                { explanation := "指劳动领域。", value := .term competitionLabor }
        | NOUN "竞赛" =>
            model_word competition : ObjectId := ⟨"cn.constitution.art42.competition"⟩ =>
              { explanation := "所提倡的活动。", value := .term competition }
      , { formalization := fun node =>
            model_phrase root_field competitionPolicy :
              (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus)) (NKind × ObjectId) FactStatus) :=
              { applies := fun (scope, actor) => scope.and (actor promoteAndReward.government)
                blocked := fun _ => .negated
                effect := (promoteAndReward.encourage, promoteAndReward.competition) } => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜奖励劳动模范和先进工作者
    | VERB
      | VERB "奖励" =>
          model_word reward : NKind := .other =>
            { explanation := "国家奖励的另一规范，不是参加竞赛即当然得奖。", value := .term reward }
      -- AI 层级原文：名词短语｜劳动模范和先进工作者
      | NOUN
        | NOUN "劳动模范" =>
            model_word modelWorker : ObjectId := ⟨"cn.constitution.art42.modelWorker"⟩ =>
              { explanation := "奖励所列主体之一。", value := .term modelWorker }
        | CCONJ "和"
        | NOUN "先进工作者" .conj =>
            model_word advancedWorker : ObjectId := ⟨"cn.constitution.art42.advancedWorker"⟩ =>
              { explanation := "独立并列，不要求兼为劳动模范。", value := .term advancedWorker }
      , { formalization := fun node =>
          model_phrase root_field awards : (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus) × (ObjectId → FactStatus)) NKind FactStatus) :=
            { applies := fun (scope, actor, qualifying) => scope.and ((actor promoteAndReward.government).and
                ((qualifying promoteAndReward.modelWorker).or (qualifying promoteAndReward.advancedWorker)))
              blocked := fun _ => .negated
              effect := promoteAndReward.reward } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家提倡公民从事义务劳动。
  | S promoteVolunteering source 42 "3"
    | NOUN "国家" =>
        model_word government : OrgId := stateNature.subject.id =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。", value := .term government }
    -- AI 层级原文：动词短语｜提倡公民从事义务劳动
    | VERB
      | VERB "提倡" =>
          model_word encouragement : NKind := .other =>
            { explanation := "政策倡导，而不是可强制的义务或处分依据。", value := .term encouragement }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word root_field citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "复用公民身份；不把劳动资格等同于国籍。", value := .term citizen }
      | VERB "从事" =>
          model_word participate : ObjectId := ⟨"cn.constitution.art42.participate"⟩ =>
            { explanation := "参加的行为对象为义务劳动。", value := .term participate }
      -- AI 层级原文：名词短语｜义务劳动
      | NOUN
        | NOUN "义务" =>
            model_word voluntaryCharacter : ObjectId := ⟨"cn.constitution.art42.volunteerLabor"⟩ =>
              { explanation := "义务劳动是所倡导的活动名称，非本句的规范类型。", value := .term voluntaryCharacter }
        | NOUN "劳动" =>
            use_term laborRights.laborTerm =>
              model_word volunteerLabor : ObjectId := laborRights.labor =>
                { explanation := "此处为倡导从事的义务劳动。", value := .term volunteerLabor }
      , { formalization := fun node =>
          model_phrase root_field encouragementRule : (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus) × FactStatus) (NKind × ObjectId) FactStatus) :=
            { applies := fun (scope, actor, citizen) => scope.and ((actor promoteVolunteering.government).and citizen)
              blocked := fun _ => .negated
              effect := (promoteVolunteering.encouragement, promoteVolunteering.voluntaryCharacter) } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家对就业前的公民进行必要的劳动就业训练。
  | S preEmploymentTraining source 42 "4"
    | NOUN "国家" =>
        model_word government : OrgId := stateNature.subject.id =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。", value := .term government }
    -- AI 层级原文：动词短语｜对就业前的公民进行必要的劳动就业训练
    | VERB
      -- AI 层级原文：名词短语｜对就业前的公民
      | NOUN
        | ADP "对"
        -- AI 层级原文：名词短语·修饰｜就业前的
        | NOUN .adjunction
          | NOUN "就业" =>
              use_term employmentMeasures.employmentTerm =>
                model_word employment : ObjectId := employmentMeasures.employment =>
                  { explanation := "就业阶段的参照。", value := .term employment }
          | NOUN "前" =>
              model_word beforeEmployment : ObjectId := ⟨"cn.constitution.art42.beforeEmployment"⟩ =>
                { explanation := "核定该公民在所问时点尚处于就业前。", value := .term beforeEmployment }
          | PART "的"
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model_word root_field trainee : ObjectId := protectListedOwnership.citizen =>
                { explanation := "复用公民身份；不把劳动资格等同于国籍。", value := .term trainee }
      | VERB "进行" =>
          model_word trainingDuty : NKind := .duty =>
            { explanation := "实施必要的就业训练。", value := .term trainingDuty }
      -- AI 层级原文：名词短语｜必要的劳动就业训练
      | NOUN
        -- AI 层级原文：名词短语·修饰｜必要的
        | NOUN .adjunction
          | ADJ "必要" =>
              model_word necessary : ObjectId := ⟨"cn.constitution.art42.necessary"⟩ =>
                { explanation := "训练须对该对象为必要。", value := .term necessary }
          | PART "的"
        | NOUN "劳动" =>
            use_term laborRights.laborTerm =>
              model_word trainingLabor : ObjectId := laborRights.labor =>
                { explanation := "第一款的劳动概念。", value := .term trainingLabor }
        | NOUN "就业" =>
            use_term employmentMeasures.employmentTerm =>
              model_word trainingEmployment : ObjectId := employmentMeasures.employment =>
                { explanation := "就业为训练目的。", value := .term trainingEmployment }
        | NOUN "训练" =>
            model_word training : ObjectId := ⟨"cn.constitution.art42.training"⟩ =>
              { explanation := "劳动就业训练的行为。", value := .term training }
      , { formalization := fun node =>
          model_phrase root_field trainingRule : (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus) × FactStatus × (ObjectId → FactStatus)) (NKind × ObjectId) FactStatus) :=
            { applies := fun (scope, actor, citizen, evidence) => scope.and ((actor preEmploymentTraining.government).and
                (citizen.and ((evidence preEmploymentTraining.beforeEmployment).and (evidence preEmploymentTraining.necessary))))
              blocked := fun _ => .negated
              effect := (preEmploymentTraining.trainingDuty, preEmploymentTraining.training) } => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LaborAndEmployment

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Syntax.SharedAdjunct

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.LaborAndEmployment
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateEnterprise

private def sentences := article42.reviewProjection.sentences
#guard sentences.length == 42
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 24

private def verifiedText (edition : Edition) (paragraph : Nat) : Bool :=
  ((editionFamily.reference? edition).bind fun ref =>
    CnLaw.Generated.Constitution.RetainedParagraphs.sourceAt? ref 42 paragraph).any fun source =>
      let actual := sentences.filter fun s =>
        s.source.provision.edition == source.provision.edition &&
          s.source.provision.paragraph == toString paragraph
      String.join (actual.map (·.source.quotation)) == source.quotation
#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => [1,2,3,4].all (verifiedText e))

private def firstRule := laborRights.model.expected.rightAndDuty
#guard firstRule.effect.1 == [.right, .duty]
#guard firstRule.activeStatus (.established, .established) == .established
#guard firstRule.activeStatus (.established, .undetermined) == .undetermined

private def base := employmentMeasures.model.expected.unconditionalMeasures
private def qualified := employmentMeasures.model.expected.qualifiedImprovement
private def state (id : OrgId) : FactStatus :=
  if id == employmentMeasures.government then .established else .negated
#guard base.effect.2.length == 3
#guard qualified.effect.2.length == 2
#guard qualified.effect.2.all (fun o => !(base.effect.2.contains o))
#guard base.activeStatus (.established, state) == .established
#guard qualified.activeStatus (.established, state, fun _ => .negated) == .negated
#guard qualified.activeStatus (.established, state, fun _ => .undetermined) == .undetermined
#guard qualified.activeStatus (.established, state, fun id =>
  if id == employmentMeasures.productionBasis then .established else .negated) == .established

private def methodStatus := employmentMeasures.model.expected.measureMethodStatus
private def evidenceStates : List FactStatus := [.established, .negated, .undetermined]
#guard base.effect.2.all (fun target => evidenceStates.all (fun status =>
  methodStatus target (fun object channel =>
    if object == target && channel == employmentMeasures.channels then status else .negated) == status))
#guard base.effect.2.all (fun target => methodStatus target
  (fun _ channel => if channel == employmentMeasures.channels then .negated else .established) == .negated)
#guard (sentences.filter (·.source.provision.paragraph == "2")).all (fun row =>
  row.sharedAdjunctAttachments.length == 3 &&
    row.sharedAdjunctAttachments.all (·.distribution == .distributive))
#guard employmentMeasures.channelScope.subject == employmentMeasures.channels

#guard capableLabor.capacityDuty.activeStatus (.established, .established, fun _ => .negated) == .negated
#guard capableLabor.capacityDuty.activeStatus (.established, .established, fun _ => .undetermined) == .undetermined
#guard capableLabor.capacityDuty.activeStatus (.established, .established, fun _ => .established)
  == .established

private def statuses : List FactStatus := [.established, .negated, .undetermined]

private def employerAt (edition : Edition) (run owned collective : FactStatus) : Bool :=
  let expected := if edition == .enacted1982 || edition == .amended1988 then run else owned
  (conductAtWork.modelAt edition).any fun m =>
    m.expected.activeStatus (.established, .established,
      fun enterprise nature =>
        if enterprise != operateAutonomously.runEnterprise then .negated
        else if nature == operateAutonomously.stateRun then run
        else if nature == operateAutonomously.stateOwned then owned
        else .negated,
      fun id => if id == conductAtWork.collectiveOrganization then collective else .negated)
      == expected.or collective

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => statuses.all fun run => statuses.all fun owned =>
    statuses.all fun collective => employerAt e run owned collective)

#guard promoteVolunteering.encouragementRule.effect.1 == .other
#guard promoteVolunteering.encouragementRule.effect.2 != firstRule.effect.2
#guard promoteAndReward.model.expected.competitionPolicy.activeStatus (.established, state) == .established
#guard promoteAndReward.model.expected.competitionPolicy.effect.1 == .other
#guard promoteAndReward.awards.activeStatus (.established, state, fun k =>
  if k == promoteAndReward.advancedWorker then .established else .negated) == .established
#guard promoteAndReward.awards.activeStatus (.established, state, fun k =>
  if k == promoteAndReward.modelWorker then .established else .negated) == .established
#guard promoteAndReward.awards.activeStatus (.established, state, fun _ => .undetermined) == .undetermined

#guard preEmploymentTraining.trainingRule.activeStatus (.established, state, .established, fun _ => .established)
  == .established
#guard preEmploymentTraining.trainingRule.activeStatus (.established, state, .established, fun k =>
  if k == preEmploymentTraining.beforeEmployment then .negated else .established) == .negated
#guard preEmploymentTraining.trainingRule.activeStatus (.established, state, .established, fun k =>
  if k == preEmploymentTraining.necessary then .undetermined else .established) == .undetermined

private def national1 := CnLawNational.N.Constitution.S001.i_98.rules
private def national2 := CnLawNational.N.Constitution.S001.i_99.rules
private def national3 := CnLawNational.N.Constitution.S001.i_100.rules
private def national4 := CnLawNational.N.Constitution.S001.i_101.rules
private def current := (sentences.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)
-- The published Norm snapshot omits the first sentence of paragraph 3, and
-- records paragraph 1 as a right; the source independently supplies both gaps.
#guard national3.length == 2
#guard national3[0]!.quote == current[3]!
#guard national3[1]!.quote == current[4]! ++ current[5]!
#guard national3.map (·.kind) == [.duty, .other]
#guard [national1[0]!.quote,national2[0]!.quote,national4[0]!.quote] ==
  [current[0]!,current[1]!,current[6]!]

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  row.source.quotation.endsWith "。" &&
  row.tree.constituentSpans.any (fun modifier =>
    spanText row modifier.span == "劳动的" && modifier.parent.isSome &&
    ["权利", "义务"].all (fun term => row.tree.constituentSpans.any fun member =>
      spanText row member.span == term && member.parent == modifier.parent))

#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  row.tree.constituentSpans.any fun foundation =>
    spanText row foundation.span == "在发展生产的基础上" &&
    row.tree.constituentSpans.any (fun increase =>
      spanText row increase.span == "提高劳动报酬和福利待遇" &&
      increase.parent == foundation.parent)

#print axioms conductAtWork.modelAt

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    let workforce := sentences.filter (fun row => row.source.provision.edition == ref.key &&
      row.source.quotation.endsWith "态度对待自己的劳动。")
    let expected := if e == .enacted1982 || e == .amended1988 then "国营企业" else "国有企业"
    workforce.length == 1 && workforce.all (fun row => row.source.quotation.startsWith expected))
#guard laborRights.termEntries.any (fun r => r.spelling == "劳动" && r.declaresTerm)
#guard employmentMeasures.termEntries.any (fun r => r.spelling == "劳动" && !r.declaresTerm)
#guard preEmploymentTraining.termEntries.any (fun r => r.spelling == "就业" && !r.declaresTerm)
CNLAW-END-TESTS -/
