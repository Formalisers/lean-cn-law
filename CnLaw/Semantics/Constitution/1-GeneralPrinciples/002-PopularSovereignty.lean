import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Kernel.LegalModel.EditionBindings
import CnLaw.Kernel.LegalModel.StructuredProjection
import CnLaw.Kernel.LegalModel.TemporalQuery
import CnLaw.Syntax.SemanticCompleteness
import CnLaw.Kernel.Norm
import CnLaw.Kernel.RulePair
import CnLaw.Syntax.Projection
import CnLaw.Syntax.Continuity
import CnLaw.Syntax.SharedAdjunct
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Shared.LegalIdentityRelations
import CnLaw.Semantics.Shared.Qualifiers
import CnLaw.Semantics.Shared.ReviewVocabulary

import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»


namespace CnLaw.Semantics.Constitution.StateInstitutions
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Syntax (ClauseTree NodeProjection)
open CnLaw.Interpretation (Candidate)
open CnLaw.Semantics.Shared.LegalIdentityRelations
open CnLaw.Semantics.Shared.Qualifiers (QualifierKind DegreeAdverbKind TemporalQualifier TemporalDegreeAdverb DegreeQualification)

open CnLaw.LegalModel
open CnLaw.Objects (ObjectId PersonId PropertyAttribution PropertyCoordination)
open CnLaw.Semantics.Shared.LegalIdentityRelations (TemporalPersonStatus)

open CnLaw.TemporalValidity (Day ProvisionWindow)

/-! ## 第2条：人民主权、国家权力机关与依法管理事务

三款各保留原句及句法层级。第一款说明国家权力的来源；第二款列出人民行使
国家权力的机关；第三款的「依照法律规定」「通过各种途径和形式」共同限定
三项管理。权力来源、行使机关与个案授权分开：本条不单独认定具体职权、程序或诉权。 -/

formalized_article article2
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国的一切权力属于人民。
  | S popularSovereignty source 2 "1"
    -- AI 层级原文：名词短语｜中华人民共和国的一切权力
    | NOUN
      -- AI 层级原文：名词短语·修饰｜中华人民共和国的
      | NOUN .adjunction
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm =>
              model_word root_field state : CnLaw.Organization.TemporalOrganization :=
                stateNature.subject =>
                  { explanation := "复用第一条对中华人民共和国的组织标识；这里只标识权力归属所系的国家。"
                    value := .term state
                    scopeFacets := [⟨"主体", "只标识同一国家，不另认定成立、存续或其具体职权。"⟩] }
        | PART "的" []
      -- AI 层级原文：名词短语｜一切权力
      | NOUN export_term allPowerTerm
        | DET "一切" =>
            model_word root_field quantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "「一切」限定权力归属的全称范围，不是逐项列举具体职权。"
                value := .term quantifier
                scopeFacets := [⟨"量化", "覆盖本款所称的一切权力；不表示每个公民逐一享有全部具体职权。"⟩] }
        | NOUN "权力" =>
            model_word root_field power : CnLaw.Objects.ObjectId :=
              ⟨"cn.constitution.allPower"⟩ =>
                { explanation := "「一切权力」是本款归属原则的对象总体，不列举某一项具体职权。"
                  value := .term power
                  scopeFacets := [⟨"对象范围", "具体机关如何取得并行使职权，须依宪法其他条文及法律另核。"⟩] }
    -- AI 层级原文：动词短语｜属于人民
    | VERB
      | VERB "属于" =>
          model_word root_field relation : CnLaw.Objects.ObjectId :=
            ⟨"cn.constitution.art2.belongsToPeople"⟩ =>
              { explanation := "「属于」表示国家权力归属人民这一宪法来源关系，不直接授予个案请求权。"
                value := .term relation
                scopeFacets := [⟨"规范性质", "权力归属的宪法原则；不等同于具体机关职权、具体诉权或可强制执行规则。"⟩] }
      | NOUN "人民" export_term peopleTerm =>
          model_word root_field holder : CnLaw.Objects.ObjectId :=
            ⟨"cn.constitution.people"⟩ =>
              { explanation := "「人民」是本款权力归属的主体，不是单个公民、组织或某个具体机关。"
                value := .term holder
                scopeFacets := [⟨"主体范围", "作为整体政治主体使用；成员、代表和行使程序不在本款展开。"⟩] }
      , { description := "「属于」连接一切权力与归属主体人民，说明权力来源原则。"
          formalization := fun node =>
            model_phrase modality : CnLaw.NKind := .purpose => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜人民行使国家权力的机关是全国人民代表大会和地方各级人民代表大会。
  | S powerOrgans source 2 "2"
    -- AI 层级原文：名词短语｜人民行使国家权力的机关
    | NOUN
      -- AI 层级原文：名词短语·修饰｜人民行使国家权力的
      | NOUN .adjunction
        | NOUN "人民" =>
            use_term popularSovereignty.peopleTerm =>
              model_word root_field actor : CnLaw.Objects.ObjectId := popularSovereignty.holder =>
                { explanation := "本款「人民」沿用前款同一政治主体身份，不另设人民或公民名单。"
                  value := .term actor
                  scopeFacets := [⟨"主体范围", "与第一款同一人民；本款不由此认定具体个人或组织可直接行使国家权力。"⟩] }
        | VERB "行使" =>
            model_word root_field action : CnLaw.Objects.ObjectId :=
              ⟨"cn.constitution.art2.exerciseStatePower"⟩ =>
                { explanation := "「行使」在本款指通过机关行使国家权力，与第三款一般管理公共事务的动作分开。"
                  value := .term action
                  scopeFacets := [⟨"动作范围", "只界定本款所称的权力行使关系，不单独证明具体权限或程序。"⟩] }
        -- AI 层级原文：名词短语｜国家权力
        | NOUN export_term statePowerTerm
          | NOUN "国家" =>
              model_word powerState : TemporalOrganization := stateNature.subject =>
                { explanation := "国家限定权力的归属范围，不是本款行使动作的主体。", value := .term powerState }
          | NOUN "权力" =>
              model_word root_field statePower : CnLaw.Objects.ObjectId :=
                ⟨"cn.constitution.statePower"⟩ =>
                  { explanation := "「国家权力」是本款行使关系的对象，区别于前款概括的「一切权力」。"
                    value := .term statePower
                    scopeFacets := [⟨"对象范围", "本款说明其行使机关，不另列举权力的具体内容或配置。"⟩] }
        | PART "的" []
      | NOUN "机关" =>
          model_word organKind : CnLaw.Objects.ObjectId :=
            ⟨"cn.constitution.statePowerOrgan"⟩ =>
              { explanation := "「机关」是中心词；本款以右侧的全国人大和地方各级人大限定其外延。"
                value := .term organKind
                scopeFacets := [⟨"类别限定", "本款只处理国家权力机关这一类别，不把其他国家机关或社会组织纳入。"⟩] }
      , { description := "「人民行使国家权力的」限定中心词「机关」；「人民」是行使的主语，「国家权力」是行使的对象。" }
    | VERB "是" =>
        model_word identification : NKind := .definition =>
          { explanation := "列明两类行使机关，不授予个案权限。", value := .term identification }
    -- AI 层级原文：名词短语｜全国人民代表大会和地方各级人民代表大会
    | NOUN
      | PROPN "全国人民代表大会" export_term npcTerm =>
          model_word root_field npc : CnLaw.Organization.OrgRef := (.organization npcOrgId) =>
            { explanation := "全国人民代表大会是具名中央机关；「全国人民代表大会」沿用既有机关身份。"
              value := .term npc
              scopeFacets := [⟨"机关身份", "只引用既有机关标识，不在此核查某一届组成或现实记录。"⟩] }
      | CCONJ "和" []
      -- AI 层级原文：名词短语｜地方各级人民代表大会
      | NOUN .conj export_term localCongressTerm
        -- AI 层级原文：名词短语·修饰｜地方各级
        | NOUN .adjunction export_term localLevelsTerm
          | NOUN "地方" export_term localLevelTerm =>
              model_word localLevel : CnLaw.Objects.ObjectId := ⟨"cn.constitution.localLevel"⟩ =>
                { explanation := "相对于中央的地方层级；本节点不指一个具名地区，也不枚举具体行政层级。"
                  value := .term localLevel }
          -- AI 层级原文：名词短语｜各级
          | NOUN
            | DET "各" =>
                model_word levelQuantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "覆盖相关的各个层级，不由这个量词枚举层级。"
                    value := .term levelQuantifier }
            | NOUN "级" =>
                model_word level : ObjectId := ⟨"cn.constitution.art2.organLevel"⟩ =>
                  { explanation := "层级是范围的一部分；不凭该词枚举具体辖级。", value := .term level }
          , { description := "以地方为范围，覆盖被修饰的机关实际具有的各个层级；不固定为人大的层级清单。"
              formalization := fun node =>
                model_phrase localLevels :
                  (CnLaw.Objects.ObjectId × CnLaw.LegalModel.ScopeQuantifier) :=
                  (powerOrgans.localLevel, powerOrgans.levelQuantifier) =>
                model_phrase localLevelAxes : (ObjectId × ObjectId × ScopeQuantifier) :=
                  (powerOrgans.localLevel, powerOrgans.level, powerOrgans.levelQuantifier) => node }
        | NOUN "人民代表大会" =>
            model_word localCongressHead : OrgRef := (.organizationType localCongressType) =>
              { explanation := "中心词为人大，地方各级限定类别，不指某一现实机关。",
                value := .term localCongressHead }
        , { formalization := fun node =>
              model_phrase root_field localCongress : CnLaw.Organization.OrgRef :=
                powerOrgans.localCongressHead => node }
      , { description := "全国人大与地方各级人大在谓项并列；各机关的具体职权由有关条文另定。"
          formalization := fun node =>
            model_phrase organs : (List CnLaw.Organization.OrgRef) :=
              [powerOrgans.npc, powerOrgans.localCongress] =>
            model_phrase identificationOf :
              (NKind × OrgId × ObjectId × List OrgRef) :=
              (powerOrgans.identification, powerOrgans.powerState.id, powerOrgans.statePower, organs) =>
            model_phrase exerciseThrough : (ObjectId → ObjectId → ObjectId → OrgRef → Bool) :=
              (fun actor action power organ =>
                actor == powerOrgans.actor && action == powerOrgans.action &&
                power == powerOrgans.statePower && organs.contains organ) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜人民依照法律规定，通过各种途径和形式，管理国家事务，管理经济和文化事业，管理社会事务。
  | S publicManagement source 2 "3"
    | NOUN "人民" =>
        use_term popularSovereignty.peopleTerm =>
          model_word root_field actor : CnLaw.Objects.ObjectId := popularSovereignty.holder =>
            { explanation := "本款「人民」沿用第一款同一政治主体身份。"
              value := .term actor
              scopeFacets := [⟨"主体范围", "与第一款同一人民；本款不把它缩减为任何单一机关或个人。"⟩] }
    -- AI 层级原文：动词短语｜依照法律规定，通过各种途径和形式，管理国家事务，管理经济和文化事业，管理社会事务
    | VERB
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照" =>
            model_word accordingTo : ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
              (fun evidence statute basis => evidence statute basis) =>
              { explanation := "引出三个管理分支共同适用的具体法律依据，不作授权结论。", value := .term accordingTo }
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律" =>
              model_word statute : ObjectId := ⟨"cn.constitution.art2.statute"⟩ =>
                { explanation := "法律限定具体规定的来源，不把任意文件作为法律。", value := .term statute }
          | NOUN "规定" condition_input legalBasis =>
              model_word root_field legalBasis : CnLaw.Objects.ObjectId :=
                ⟨"cn.constitution.art2.legalBasis"⟩ =>
                  { explanation := "「法律规定」是管理活动的法定依据要求；具体依据与程序须另查实际适用法律。"
                    value := .term legalBasis
                    scopeFacets := [⟨"适用条件", "人民管理事务须依照法律规定，不能由本句直接推出无法律依据的授权或权利。"⟩] }
        , { description := "以法律规定为依据。", adjunctDistribution := .distributive }
      | PUNCT "，"
      -- AI 层级原文：介词短语·修饰｜通过各种途径和形式
      | ADP .adjunction
        | ADP "通过" =>
            model_word throughMeans : ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
              (fun evidence channel form => evidence channel form) =>
              { explanation := "引出管理活动的实际途径和形式，不把原文的开放范围当成已给证据。", value := .term throughMeans }
        -- AI 层级原文：名词短语｜各种途径和形式
        | NOUN
          | DET "各种" =>
              model_word openMeansScope : ObjectId := ⟨"cn.constitution.art2.openMeansScope"⟩ =>
                { explanation := "限定整个「途径和形式」组合为开放范围，不豁免法律对具体方式的要求。",
                  value := .term openMeansScope }
          | NOUN "途径" =>
              model_word channel : ObjectId := ⟨"cn.constitution.art2.channel"⟩ =>
                { explanation := "表示人民参与管理的途径，不替代法律依据。", value := .term channel }
          | CCONJ "和" []
          | NOUN "形式" .conj condition_input channels =>
              model_word root_field channels : CnLaw.Objects.ObjectId :=
                ⟨"cn.constitution.channelsAndForms"⟩ =>
                  { explanation := "「各种途径和形式」是开放的方式限定，不是一份穷尽清单，也不豁免「依照法律规定」。"
                    value := .term channels
                    scopeFacets := [⟨"开放范围", "没有在宪法本款中固定渠道、组织或程序的名单；具体形式由法律规定及个案事实另核。"⟩] }
          , { description := "「各种」限定并列的「途径和形式」；该短语整体是「通过」的宾语。" }
        , { description := "说明管理采用的途径和形式。", adjunctDistribution := .distributive }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜管理国家事务，管理经济和文化事业，管理社会事务
      | VERB
        -- AI 层级原文：动词短语｜管理国家事务
        | VERB
          | VERB "管理" =>
              model_word root_field action : CnLaw.Objects.ObjectId :=
                ⟨"cn.constitution.art2.managePublicAffairs"⟩ =>
                  { explanation := "「管理」在本款是一般公共事务参与和管理，不等同于第二款通过国家权力机关行使国家权力。"
                    value := .term action
                    scopeFacets := [⟨"动作范围", "本词本身不授予具体职权。"⟩] }
          -- AI 层级原文：名词短语｜国家事务
          | NOUN
            | NOUN "国家" =>
                model_word stateDomain : OrgId := stateNature.subject.id =>
                  { explanation := "限定国家事务是国家层面的管理对象，不指行使者。", value := .term stateDomain }
            | NOUN "事务" =>
                model_word root_field stateAffairs : CnLaw.Objects.ObjectId :=
                  ⟨"cn.constitution.stateAffairs"⟩ =>
                    { explanation := "「国家事务」是本款第一项管理对象类别，不自行列举具体事项。"
                      value := .term stateAffairs
                      scopeFacets := [⟨"事项范围", "具体哪些事项属于国家事务，须依相应法律和实际职权另核。"⟩] }
            , { description := "「国家」限定「事务」；本短语是第一次「管理」的宾语。" }
        | PUNCT "，" []
        -- AI 层级原文：动词短语｜管理经济和文化事业
        | VERB .conj
          | VERB "管理" =>
              model_word manageEconomy : ObjectId := publicManagement.action =>
                { explanation := "", value := .term manageEconomy }
          -- AI 层级原文：名词短语｜经济和文化事业
          | NOUN export_term economyAffairs ["经济", "事业"] export_term culturalAffairs ["文化", "事业"]
            | NOUN "经济" =>
                model_word economyFacet : ObjectId := ⟨"cn.constitution.art2.economicAffairsFacet"⟩ =>
                  { explanation := "有别于文化方面，共用事业的中心词。", value := .term economyFacet }
            | CCONJ "和" []
            | NOUN "文化" .conj =>
                model_word cultureFacet : ObjectId := ⟨"cn.constitution.art2.culturalAffairsFacet"⟩ =>
                  { explanation := "有别于经济方面，共用事业的中心词。", value := .term cultureFacet }
            | NOUN "事业" =>
                model_word root_field economyCulture : CnLaw.Objects.ObjectId :=
                  ⟨"cn.constitution.economyCultureAffairs"⟩ =>
                    { explanation := "「经济和文化事业」是本款第二项管理对象类别，不能读成经济权或文化权已获直接授权。"
                      value := .term economyCulture
                      scopeFacets := [⟨"事项范围", "包含经济事业和文化事业两类；具体边界和法定程序另核。"⟩] }
            , { description := "「经济」和「文化」并列，不互相替代，共用「事业」这一词叶。" }
        | PUNCT "，" []
        -- AI 层级原文：动词短语｜管理社会事务
        | VERB .conj
          | VERB "管理" =>
              model_word manageSociety : ObjectId := publicManagement.action =>
                { explanation := "", value := .term manageSociety }
          -- AI 层级原文：名词短语｜社会事务
          | NOUN
            | NOUN "社会" =>
                model_word socialFacet : ObjectId := ⟨"cn.constitution.art2.socialAffairsFacet"⟩ =>
                  { explanation := "限制社会事务范围，不将社会与国家机关混同。", value := .term socialFacet }
            | NOUN "事务" =>
                model_word root_field socialAffairs : CnLaw.Objects.ObjectId :=
                  ⟨"cn.constitution.socialAffairs"⟩ =>
                    { explanation := "「社会事务」是本款第三项管理对象类别，与前两项并列且同样受到依法及方式限定。"
                      value := .term socialAffairs
                      scopeFacets := [⟨"事项范围", "具体范围和法定管理程序另依法查核，不由本款创设具体权限。"⟩] }
            , { description := "「社会事务」是本款第三项管理对象，与「国家事务」「经济和文化事业」并列。" }
      , { description := "法律依据和具体方式均需核实，同样适用于三项管理；满足两点也不等于授予职权。"
          formalization := fun node =>
            model_phrase root_field managementConditions :
              (CnLaw.Organization.FactStatus → CnLaw.Organization.FactStatus →
                CnLaw.Organization.FactStatus) :=
              CnLaw.Organization.FactStatus.and =>
            model_phrase meansScope : (PropertyAttribution ObjectId ObjectId) :=
              ⟨publicManagement.channels, publicManagement.openMeansScope⟩ =>
            model_phrase managementContext :
              ((ObjectId → ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun statute channels =>
                managementConditions
                  (publicManagement.accordingTo statute publicManagement.statute publicManagement.legalBasis)
                  (publicManagement.throughMeans channels publicManagement.channel meansScope.subject)) =>
            model_phrase managementInputsFor :
              (ObjectId → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) → Option FactStatus) :=
              (fun actor action matter evidence =>
                if actor == publicManagement.actor &&
                    [(publicManagement.action, publicManagement.stateAffairs),
                     (publicManagement.manageEconomy, publicManagement.economyCulture),
                     (publicManagement.manageSociety, publicManagement.socialAffairs)].contains (action, matter)
                then some (managementContext (fun _ => evidence matter) (fun _ => evidence matter))
                else none) =>
            model_phrase affairsDomains : (List (ObjectId × List ObjectId)) :=
              [(publicManagement.economyCulture, [publicManagement.economyFacet, publicManagement.cultureFacet]),
               (publicManagement.socialAffairs, [publicManagement.socialFacet])] => node }
    | PUNCT "。"

/-! ## 第2条：规范原文对照与授权来源

下列定型对照仍由 Norm 核验调用；不作为新的作者入口，也不代替上面句法树的
行使机关和管理条件。第一款的 2018 年原文引用仍用于公布程序的授权来源。
第二款「人民行使国家权力的」修饰「机关」，「是」列明两类机关。独立抽取以两类机关
为行权主体。两者可对照行权对象和机关名单，本条不据此授予具体职权。
第三款抽取把「通过各种途径和形式」留在行为描述中，仅将「依照法律规定」列为条件。
树内逐事项核查两项输入。原文未明列个人请求权及救济，不从管理关系反推权利模态。
两项查询只检查本款所列关系和证据，不能据旧投影推定完整语义相同。
-/

/-- 区别全国人大这一具名机关和地方各级人大的机关类别。 -/
@[legal_model] def statePowerOrganRefs : List OrgRef :=
  let m := (powerOrgansHistory.ruleAt ⟨.amended2018, by decide⟩).expected
  let (kind, state, power, organs) := powerOrgans.identificationOf
  if kind == .definition && state == stateNature.subject.id &&
      power == m.statePower && power.key == "cn.constitution.statePower" &&
      m.actor == popularSovereignty.holder && organs == [m.npc, m.localCongress] &&
      powerOrgans.levelQuantifier == .universal then organs else []

@[legal_model] def statePowerOrganRefsBinding : LegalModel (List OrgRef) :=
  ⟨{ source := (powerOrgansHistory.ruleAt ⟨.amended2018, by decide⟩).reading.source
     methods := [.literal,.systematic]
     conclusion := "本款所称人民行使国家权力的机关是全国人大和地方各级人大。"
     scopeNote := "机关相同与实际行权条件分开。"
     supporting := [⟨npcIdentity.reading.source,.relatedProvision,"全国人大身份。 "⟩,
      ⟨localCongressClass.reading.source,.relatedProvision,"地方人大类别。 "⟩] }, statePowerOrganRefs⟩

@[legal_model] def statePowerOrganRefsMapping : LegalModel.EnumerationMapping statePowerOrganRefsBinding :=
  { entries := [("全国人民代表大会",[.organization npcOrgId]),("地方各级人民代表大会",[.organizationType localCongressType])] }

example : statePowerOrganRefs.contains (.organization npcOrgId) = true := by decide
example : statePowerOrganRefs.contains (.organization stateCouncilOrgId) = false := by decide

@[legal_model] def popularSovereigntyPrinciple : LegalModel (List ObjectId) :=
  let source := (popularSovereigntyHistory.ruleAt ⟨.amended2018, by decide⟩).reading.source
  let m := (popularSovereigntyHistory.ruleAt ⟨.amended2018, by decide⟩).expected
  let principles := if m.state.id == stateNature.subject.id && m.quantifier == .universal &&
      m.power.key == "cn.constitution.allPower" && m.relation.key == "cn.constitution.art2.belongsToPeople" &&
      m.holder.key == "cn.constitution.people" then [m.relation] else []
  ⟨{ source := source
     methods := [.literal],conclusion := source.quotation
     scopeNote := "权力来源原则，并未列举直接行权方式。" }, principles⟩

@[legal_model] def popularSovereigntyMapping : EnumerationMapping popularSovereigntyPrinciple :=
  { entries := [(String.join (popularSovereignty.components.dropLast.map (·.text)),[popularSovereignty.relation])] }

@[norm_projection] def popularSovereigntyProjection : EnumerationProjection popularSovereigntyPrinciple :=
  { relation := .purpose,actor := "中华人民共和国",prerequisites := []
    decode := fun text => popularSovereigntyMapping.decode ("中华人民共和国的" ++ text) }

@[norm_projection] def statePowerOrganRefsProjection : EnumerationProjection statePowerOrganRefsBinding :=
  { relation := .authority,focus := .subject "行使国家权力",prerequisites := [],auditModelOmissions := true
    decode := decodeCoveredClauses "和" statePowerOrganRefsMapping.decode }

/-- 第2条第二款在同一权力来源下分别明确全国人大和地方各级人大。 -/
@[legal_model] def statePowerExercise : LegalModel (List (OrgRef × ObjectId)) :=
  let m := (powerOrgansHistory.ruleAt ⟨.amended2018, by decide⟩).expected
  let acts := if m.action.key == "cn.constitution.art2.exerciseStatePower" then
      statePowerOrganRefs.map (fun ref => (ref, m.action))
    else []
  ⟨statePowerOrganRefsBinding.reading, acts⟩

@[legal_model] def statePowerExerciseMapping : EnumerationMapping statePowerExercise :=
  { entries := [(String.join (powerOrgans.components.dropLast.map (·.text)),
      [(.organization npcOrgId,powerOrgans.action),(.organizationType localCongressType,powerOrgans.action)])]
    termsPresent := by simp; decide }

@[legal_model, legal_organization_use] def statePowerExerciseRefs : OrganizationReferences statePowerExerciseMapping :=
  ⟨fun (ref,_) => some ref⟩

@[norm_projection] def statePowerExerciseProjection : EnumerationProjection statePowerExercise :=
  { relation := .authority,focus := .subject "行使国家权力",prerequisites := [],auditModelOmissions := true
    decode := fun text => do
      let actors ← statePowerOrganRefsProjection.decode text
      return actors.map (fun ref => (ref,powerOrgans.action)) }

@[legal_model, legal_non_action] inductive PublicManagementMatter where
  | stateAffairs | economyCulture | socialAffairs
  deriving DecidableEq

/-- 第2条第三款的管理须依法律规定，通过各种法定途径和形式。
不能从权力属于人民的原则直接推定某个事实上的管理行为已获授权。 -/
@[legal_model] def publicManagementRequirements (_ : PublicManagementMatter)
    (legalBasis meansAndForms : FactStatus) : FactStatus :=
  publicManagement.model.expected.managementConditions legalBasis meansAndForms

/-- Read the two shared conditions from the fact context by their source-bound
model identities. A missing syntax binding must not certify the management act. -/
@[legal_model] def publicManagementRequirementsFromEvidence (_matter : PublicManagementMatter)
    (evidence : CnLaw.Objects.ObjectId → FactStatus) : Option FactStatus := do
  unless [`legalBasis, `channels].all
      (CnLaw.Syntax.SemanticCompleteness.hasUniqueInputLeaf publicManagement.syntax) do
    none
  return publicManagement.managementContext (fun _ key => evidence key) (fun _ key => evidence key)

@[legal_model] def publicManagementRequirementsBinding :
    LegalModel (PublicManagementMatter → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := (publicManagementHistory.ruleAt ⟨.amended2018, by decide⟩).reading.source
     methods := [.literal],conclusion := "人民通过依法规定的各种途径和形式管理国家、经济文化和社会事务。"
     scopeNote := "本款不闭合具体途径；实际适用法律和程序另核。"
     externalFacts := ["具体法律依据。", "实际采用的途径、形式及其适用程序。"] },
    publicManagementRequirements⟩

/-- The evidence query uses the same source and conditions as the direct query. -/
@[legal_model] def publicManagementEvidenceBinding :
    LegalModel (PublicManagementMatter → (ObjectId → FactStatus) → Option FactStatus) :=
  ⟨publicManagementRequirementsBinding.reading, publicManagementRequirementsFromEvidence⟩

@[legal_model] def publicManagementMatters : LegalModel (List (ObjectId × PublicManagementMatter)) :=
  let m := (publicManagementHistory.ruleAt ⟨.amended2018, by decide⟩).expected
  let matters := if m.actor == popularSovereignty.holder &&
      m.action.key == "cn.constitution.art2.managePublicAffairs" &&
      publicManagement.manageEconomy == m.action && publicManagement.manageSociety == m.action &&
      m.legalBasis.key == "cn.constitution.art2.legalBasis" && m.channels.key == "cn.constitution.channelsAndForms" then
    [m.stateAffairs, m.economyCulture, m.socialAffairs].filterMap fun domain =>
      match domain.key with
      | "cn.constitution.stateAffairs" => some (m.action, PublicManagementMatter.stateAffairs)
      | "cn.constitution.economyCultureAffairs" => some (m.action, .economyCulture)
      | "cn.constitution.socialAffairs" => some (m.action, .socialAffairs)
      | _ => none
    else []
  ⟨publicManagementRequirementsBinding.reading, matters⟩

@[legal_model] def publicManagementMattersMapping : EnumerationMapping publicManagementMatters :=
  { entries := [(String.join (publicManagement.components.dropLast.map (·.text)),
    [(publicManagement.action, .stateAffairs), (publicManagement.action, .economyCulture),
     (publicManagement.action, .socialAffairs)])]
    termsPresent := by simp; decide }

@[norm_projection] def publicManagementMattersProjection : EnumerationProjection publicManagementMatters :=
  { relation := .right,actor := "人民",prerequisites := ["依照法律规定"],auditModelOmissions := true
    decode := fun text => publicManagementMattersMapping.decode ("人民" ++ text) }

attribute [deprecated "Legacy Norm list. Read the relevant temporal organization property instead." (since := "2026-12-16")]
  popularSovereigntyPrinciple popularSovereigntyMapping popularSovereigntyProjection

end CnLaw.Semantics.Constitution.StateInstitutions

/- CNLAW-EMBEDDED-TESTS
import CnLawNormVerify.ArticleAlignment
import CnLawNational.N.Constitution.S001
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»

/-! Verify Article 2's six editions, syntax scopes and the limits of its
three-valued management conditions without assuming that they grant an office. -/
namespace CnLaw.ConstitutionArticle2Checks

open CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateInstitutions

private def quotations : List String :=
  ["中华人民共和国的一切权力属于人民。",
   "人民行使国家权力的机关是全国人民代表大会和地方各级人民代表大会。",
   "人民依照法律规定，通过各种途径和形式，管理国家事务，管理经济和文化事业，管理社会事务。"]

private def editions :=
  ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14", "2018-03-11"]

private def rows := article2.reviewProjection.sentences

#guard rows.length == 18
#guard editions.all fun edition =>
  ((rows.filter (·.source.provision.edition == edition)).map (·.source.quotation)) == quotations
#guard rows.all fun row => String.join row.tree.tokens == row.source.quotation

-- All compatibility readers must cite the 2018 occurrence, including when
-- the same quotation was already in force in 1982.
#guard [popularSovereigntyPrinciple.reading.source, statePowerOrganRefsBinding.reading.source,
    publicManagementMatters.reading.source] ==
  (rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source)
#guard statePowerExercise.reading.source == statePowerOrganRefsBinding.reading.source
#guard popularSovereigntyPrinciple.expected == [popularSovereignty.relation]
#guard statePowerExercise.expected == statePowerOrganRefs.map (fun ref => (ref, powerOrgans.action))
#guard publicManagementMatters.expected ==
  [(publicManagement.action, .stateAffairs), (publicManagement.action, .economyCulture),
   (publicManagement.action, .socialAffairs)]

private def spansOf (row : SentenceProjection) (text : String) :=
  row.tree.constituentSpans.filter fun part =>
    ((row.source.quotation.drop part.span.1).take (part.span.2 - part.span.1)).toString == text

private def siblings (row : SentenceProjection) (a b : String) : Bool :=
  (spansOf row a).any fun left => left.parent.isSome &&
    (spansOf row b).any (fun right => right.phrase && left.parent == right.parent)

private def exactParts (row : SentenceProjection) : Bool :=
  (spansOf row "地方各级人民代表大会").any (·.phrase) &&
  ["地方", "各", "级", "人民代表大会"].all (row.tree.tokens.contains ·) &&
  !(row.tree.tokens.contains "地方各级人民代表大会")

#guard (rows.filter (·.source.quotation == quotations[1]!)).all exactParts
#guard (rows.filter (·.source.quotation == quotations[1]!)).all fun row =>
  siblings row "机关" "人民行使国家权力的"


-- Test the modifier and coordination roles, including the level at which
-- each attaches. A lost adjunct label leaves both spelling and spans intact.
private def modifierOf (tree : Tree) (path : ChildPath) (text : String) : Bool :=
  (tree.atPath? path).any fun child =>
    String.join child.tokens == text && match child.value with
    | .phrase _ .adjunction => true
    | _ => false

private def coordinated (tree : Tree) (path : ChildPath) (parts : List String)
    (joined : Nat) : Bool :=
  (tree.atPath? path).any fun group =>
    group.children.map (String.join ∘ Tree.tokens) == parts &&
    (group.children[joined]?).any fun child => child.value.cat.dependency == some .conj

#guard rows.all fun row =>
  let t := row.tree
  match row.source.provision.paragraph with
  | "1" => modifierOf t [0, 0] "中华人民共和国的" &&
      (t.atPath? [0, 1]).any (fun part => part.tokens == ["一切", "权力"])
  | "2" => modifierOf t [0, 0] "人民行使国家权力的" &&
      coordinated t [2] ["全国人民代表大会", "和", "地方各级人民代表大会"] 2 &&
      modifierOf t [2, 2, 0] "地方各级" &&
      (t.atPath? [2, 2, 0, 1]).any (fun part => part.tokens == ["各", "级"])
  | "3" => coordinated t [1, 2, 1] ["各种", "途径", "和", "形式"] 3 &&
      coordinated t [1, 4, 2, 1] ["经济", "和", "文化", "事业"] 2
  | _ => false

private def managementGroup := "管理国家事务，管理经济和文化事业，管理社会事务"

-- The selected leaves expose their direct grammatical owner, not a legal model
-- or the text of an unrelated sibling. The two outer commas remain unmarked.
private def inheritedSyntaxMarkers (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) :
    List (String × String) :=
  tree.components.flatMap fun leaf =>
    match leaf.value with
    | .fromSyntax =>
      (leaf.scopeFacets.filter (·.1 == "所属句法层级")).map (fun facet => (leaf.text, facet.2))
    | _ => []

#guard inheritedSyntaxMarkers popularSovereignty.syntax == [("的", "中华人民共和国的")]
#guard inheritedSyntaxMarkers powerOrgans.syntax ==
  [("的", "人民行使国家权力的"), ("和", "全国人民代表大会和地方各级人民代表大会")]
#guard inheritedSyntaxMarkers publicManagement.syntax ==
  [("和", "各种途径和形式"), ("，", managementGroup), ("和", "经济和文化事业"),
    ("，", managementGroup)]


private def managementScopeMatches (row : SentenceProjection) : Bool :=
  siblings row "依照法律规定" managementGroup &&
  siblings row "通过各种途径和形式" managementGroup &&
  !siblings row "依照法律规定" "管理国家事务" &&
  !siblings row "通过各种途径和形式" "管理国家事务"

#guard (rows.filter (·.source.quotation == quotations[2]!)).all managementScopeMatches

#guard publicManagement.meansScope.subject == publicManagement.channels
#guard publicManagement.meansScope.property == publicManagement.openMeansScope
#guard publicManagement.openMeansScope != publicManagement.legalBasis


-- The selected edition yields six links, keyed by predicate occurrence, not
-- by the shared lexeme or the common action ID. The middle predicate stays one.
private def managementPredicates :=
  ["管理国家事务", "管理经济和文化事业", "管理社会事务"]

private def attachmentText (tree : Tree) (path : List Nat) : Option String :=
  (tree.atPath? path).map (String.join ∘ Tree.tokens)

#guard (rows.filter (·.source.quotation == quotations[2]!)).all fun row =>
  row.sharedAdjunctAttachments.map (fun edge =>
    (attachmentText row.tree edge.source, attachmentText row.tree edge.target, edge.distribution)) ==
  ["依照法律规定", "通过各种途径和形式"].flatMap fun modifier =>
    managementPredicates.map fun predicate => (some modifier, some predicate, .distributive)

#guard (rows.filter (·.source.quotation != quotations[2]!)).all
  (·.sharedAdjunctAttachments.isEmpty)

-- A separate complement of 禁止 groups the actor with 破坏, not with 禁止.
private def prohibitionRows :=
  article1.reviewProjection.sentences.filter
    (·.source.quotation == "禁止任何组织或者个人破坏社会主义制度。")

#guard prohibitionRows.length == 6
#guard prohibitionRows.all fun row =>
  String.join row.tree.tokens == row.source.quotation &&
  siblings row "任何组织或者个人" "破坏社会主义制度" &&
  siblings row "禁止" "任何组织或者个人破坏社会主义制度" &&
  !siblings row "禁止" "任何组织或者个人"

-- Change the compiled tree, not its source words. In the first mutant only the way
-- qualifier is narrowed; the second puts both qualifiers inside the first predicate.
private def wrongManagementScope (tree : Tree) (both : Bool) : Option Tree :=
  match tree with
  | .node root [actor, .node outer [basis, comma₁, way, comma₂,
      .node grouping (.node first body :: rest)], stop] =>
    let narrowed := .node first ((if both then [basis, comma₁] else []) ++ [way, comma₂] ++ body)
    let leadingNodes := if both then [] else [basis, comma₁]
    some (.node root [actor, .node outer (leadingNodes ++ [.node grouping (narrowed :: rest)]), stop])
  | _ => none

#guard (rows.filter (·.source.quotation == quotations[2]!)).all fun row =>
  [false, true].all fun both =>
    (wrongManagementScope row.tree both).any fun wrong =>
      String.join wrong.tokens == row.source.quotation &&
      !managementScopeMatches { row with tree := wrong } &&
      wrong.sharedAdjunctAttachments.length == (if both then 0 else 3)

#guard popularSovereignty.model.expected.quantifier == .universal
#guard popularSovereignty.model.expected.holder == ⟨"cn.constitution.people"⟩
#guard powerOrgans.model.expected.actor == popularSovereignty.model.expected.holder
#guard publicManagement.model.expected.actor == popularSovereignty.model.expected.holder

-- Existing Norm consumers and the syntax entry see the same organ identities.
example : powerOrgans.organs = statePowerOrganRefs := rfl
example : powerOrgans.organs =
    [powerOrgans.model.expected.npc, powerOrgans.model.expected.localCongress] := rfl

-- The modifier can be reused independently of the institution it modifies.
#guard powerOrgans.localLevels.1 == powerOrgans.localLevel
#guard powerOrgans.localLevels.2 == .universal
private def powerOrganExports := (powerOrgans.termEntries.filter (·.declaresTerm)).map (·.spelling)
#guard (powerOrganExports.filter (fun s => s == "地方" || s == "地方各级")).length == 2
#guard ["全国人民代表大会", "地方各级人民代表大会", "地方各级", "地方"].all powerOrganExports.contains

-- Export exactly the two terms. Both reuse the same head token from the original.
private def declaredTerms := publicManagement.termEntries.filter (·.declaresTerm)
#guard declaredTerms.map (·.term) ==
  [publicManagement.economyAffairs, publicManagement.culturalAffairs]
#guard declaredTerms.map (·.spelling) == ["经济事业", "文化事业"]
#guard declaredTerms.map (fun row => row.sourceSegments.map (·.text)) ==
  [["经济", "事业"], ["文化", "事业"]]
#guard declaredTerms.all (fun row => row.tokenCount == 0)
-- A shared head does not collapse its two distinct modifiers.
#guard publicManagement.economyFacet != publicManagement.cultureFacet
#guard publicManagement.affairsDomains.lookup publicManagement.model.expected.economyCulture ==
  some [publicManagement.economyFacet, publicManagement.cultureFacet]
#guard publicManagement.affairsDomains.lookup publicManagement.model.expected.socialAffairs ==
  some [publicManagement.socialFacet]
#guard powerOrgans.localLevelAxes ==
  (powerOrgans.localLevel, powerOrgans.level, .universal)
open CnLaw CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution.LocalOrgans in
#guard powerOrgans.identificationOf ==
  (.definition, stateNature.subject.id, powerOrgans.model.expected.statePower,
    [.organization npcOrgId, .organizationType localCongressType])
#guard publicManagement.manageEconomy == publicManagement.model.expected.action
#guard publicManagement.manageSociety == publicManagement.model.expected.action

-- This conjunction checks only the two conditions, never the grant of an authority.
#guard publicManagement.model.expected.managementConditions .established .established == .established
#guard publicManagement.model.expected.managementConditions .undetermined .established == .undetermined
#guard publicManagement.model.expected.managementConditions .established .undetermined == .undetermined
#guard publicManagement.model.expected.managementConditions .negated .established == .negated
#guard publicManagement.model.expected.managementConditions .established .negated == .negated

end CnLaw.ConstitutionArticle2Checks


-- Checking attachment alone misses consumers that never read the shared means condition.
namespace CnLaw.ConstitutionArticle2Checks

open CnLaw.Organization
open CnLaw.Semantics.Constitution.StateInstitutions

private def readsBothManagementConditions
    (query : PublicManagementMatter → FactStatus → FactStatus → FactStatus) : Bool :=
  [PublicManagementMatter.stateAffairs, .economyCulture, .socialAffairs].all fun matter =>
    query matter .established .established == .established &&
    query matter .established .undetermined == .undetermined &&
    query matter .established .negated == .negated &&
    query matter .undetermined .established == .undetermined &&
    query matter .negated .established == .negated

-- Each matter consumes the very same two inputs through either entry point.
-- The truth-table checks below independently test their combination.
example (matter : PublicManagementMatter) (evidence : CnLaw.Objects.ObjectId → FactStatus) :
    publicManagementEvidenceBinding.expected matter evidence =
      some (publicManagementRequirementsBinding.expected matter
        (evidence publicManagement.legalBasis) (evidence publicManagement.channels)) := rfl

-- No evidence from another matter or another input can affect this query.
open CnLaw.Objects in
private def matterId : PublicManagementMatter → ObjectId
  | .stateAffairs => publicManagement.stateAffairs
  | .economyCulture => publicManagement.economyCulture
  | .socialAffairs => publicManagement.socialAffairs

open CnLaw.Objects in
example (matter : PublicManagementMatter) (facts : ObjectId → ObjectId → FactStatus) :
    publicManagement.managementInputsFor popularSovereignty.holder publicManagement.action
      (matterId matter) facts = publicManagementEvidenceBinding.expected matter (facts (matterId matter)) := by
  cases matter <;> rfl

#guard readsBothManagementConditions publicManagementRequirementsBinding.expected

-- Both mutants still compile with the correct interface but ignore the indicated evidence.
#guard !readsBothManagementConditions (fun _ law _ => law)
#guard !readsBothManagementConditions (fun _ _ means => means)

end CnLaw.ConstitutionArticle2Checks

open CnLaw.Semantics.Constitution.StateInstitutions in
#guard stateNature.workerClassHead == `socialClass
open CnLaw.Semantics.Constitution.StateInstitutions in
#guard (stateNature.alliance Nat).id == stateNature.allianceHead
open CnLaw.Semantics.Constitution.StateInstitutions in
#guard !(prohibitUndermine.applicableSystemReading ⟨"unrelated-object-kind"⟩ none).isSome
open CnLaw.Semantics.Constitution.StateInstitutions in
#guard powerOrgans.identificationOf.2.2.2 == statePowerOrganRefs
open CnLaw.Semantics.Constitution.StateInstitutions in
#guard publicManagement.managementContext
    (fun law rule => if law == publicManagement.statute && rule == publicManagement.legalBasis
      then .established else .negated)
    (fun channel forms =>
      if channel == publicManagement.channel && forms == publicManagement.channels then .undetermined else .negated)
  == .undetermined

open CnLaw.Semantics.Constitution.StateInstitutions in
#guard ([.established, .negated, .undetermined] : List CnLaw.Organization.FactStatus).all (fun legal =>
  ([.established, .negated, .undetermined] : List CnLaw.Organization.FactStatus).all (fun method =>
    publicManagement.managementContext
      (fun law rule =>
        if law == publicManagement.statute && rule == publicManagement.legalBasis then legal else .negated)
      (fun channel forms =>
        if channel == publicManagement.channel && forms == publicManagement.channels then method else .negated)
      == legal.and method))

open CnLaw.Semantics.Constitution.StateInstitutions in
#guard ([.stateAffairs, .economyCulture, .socialAffairs] : List PublicManagementMatter).all (fun matter =>
  ([.established, .negated, .undetermined] : List CnLaw.Organization.FactStatus).all (fun legal =>
    ([.established, .negated, .undetermined] : List CnLaw.Organization.FactStatus).all (fun method =>
      publicManagementRequirementsFromEvidence matter
        (fun key =>
          if key == publicManagement.legalBasis then legal
          else if key == publicManagement.channels then method else .negated) ==
        some (legal.and method))))

namespace CnLaw.ConstitutionArticle2NormChecks

open CnLaw CnLaw.Syntax CnLaw.LawSource NormSemanticsPilot
open CnLaw.Semantics.Constitution.StateInstitutions
open CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution.LocalOrgans
open CnLawNormVerify.ArticleAlignment

private def snapshot : Snapshot :=
  ⟨"cn_01_001", "2018-03-11", CnLawNational.N.Constitution.S001.items, []⟩
private def compiled : List CompiledArticle := normverify_compiled_articles
private def effects : List CompiledModality := normverify_modalities
private def principle := popularSovereigntyHistory.ruleAt ⟨.amended2018, by decide⟩
private def organs := powerOrgansHistory.ruleAt ⟨.amended2018, by decide⟩
private def management := publicManagementHistory.ruleAt ⟨.amended2018, by decide⟩

-- Preserve the extraction's field boundary without reinterpreting the state as
-- the holder. The constitution attributes all power to the people.
private def project (name : Lean.Name) (s : SentenceProjection) (kind : NKind) : Option Norm := do
  let [row] := article2.reviewProjection.sentences.filter (·.source == s.source) | none
  guard (s.key == row.key && s.tree.shape == row.tree.shape &&
    name == `CnLaw.Semantics.Constitution.StateInstitutions ++ row.legacyDeclarationKey)
  if s.source == principle.reading.source then
    let [subject, relation, stop] := s.tree.children | none
    let [predicate, object] := relation.children | none
    guard (Tree.tokens stop == ["。"])
    let m := principle.expected
    guard (m.state == stateNature.subject && m.quantifier == .universal &&
      m.power.key == "cn.constitution.allPower" && m.relation.key == "cn.constitution.art2.belongsToPeople" &&
      m.holder.key == "cn.constitution.people")
    let [modifier, power] := subject.children | none
    let [state, particle] := modifier.children | none
    guard (Tree.tokens particle == ["的"])
    return { kind, who := String.join (Tree.tokens state), quote := s.source.quotation
             what := String.join (Tree.tokens power ++ Tree.tokens predicate ++ Tree.tokens object) }
  guard (s.source == organs.reading.source)
  let [subject, predicate, object, stop] := s.tree.children | none
  guard (Tree.tokens stop == ["。"])
  let m := organs.expected
  guard (m.actor == principle.expected.holder && m.action.key == "cn.constitution.art2.exerciseStatePower" &&
    m.statePower.key == "cn.constitution.statePower" && m.npc == .organization npcOrgId &&
    m.localCongress == .organizationType localCongressType && powerOrgans.levelQuantifier == .universal &&
    powerOrgans.identificationOf == (kind, stateNature.subject.id, m.statePower, [m.npc, m.localCongress]))
  let [_, link, _] := object.children | none
  guard (Tree.tokens link == ["和"])
  return { kind, who := String.join (Tree.tokens subject), quote := s.source.quotation
           what := String.join (Tree.tokens predicate ++ Tree.tokens object) }

private def results (base : Snapshot) (articles : List CompiledArticle) (values : List CompiledModality) :=
  let rows := comparePayloads base articles values project
  [principle.reading.source, organs.reading.source, management.reading.source].map fun source =>
    match rows.filter (·.1 == source) with
    | [(_, result)] => result
    | _ => .unavailable

-- The second sentence defines the organs. The extractor instead records a power.
-- The third has two modeled inputs and no typed modality granting a right.
#guard match align snapshot [article2.reviewProjection] organs.reading.source with
  | .aligned [r] => r.kind == .power && powerOrgans.identification == .definition
  | _ => false
#guard results snapshot compiled effects == [.agrees, .differs, .unavailable]
#guard results { snapshot with edition := "2004-03-14" } compiled effects == List.replicate 3 .unavailable
#guard results { snapshot with items := [] } compiled effects == List.replicate 3 .unavailable
#guard results snapshot compiled [] == List.replicate 3 .unavailable
#guard results snapshot [] effects == List.replicate 3 .unavailable
#guard results snapshot (compiled ++ compiled) effects == List.replicate 3 .unavailable
#guard results snapshot compiled (effects ++ effects) == List.replicate 3 .unavailable
#guard results snapshot compiled (effects.map fun e => { e with effect := .prohibition }) ==
  [.differs, .unavailable, .unavailable]

private def altered (f : Norm → Norm) : Snapshot :=
  { snapshot with items := snapshot.items.map fun item =>
    if item.loc.sec.articleId == .ordinary 2 then { item with rules := item.rules.map f } else item }

-- A known difference can hide further errors. Use a test-only definition
-- reading, independent of project, then change one field at a time.
private def definitionControl (change : Norm → Norm → Norm) :=
  let fixture := altered fun original =>
    if original.quote == organs.reading.source.quotation then
      change original { kind := .definition, who := "人民行使国家权力的机关"
                        what := "是全国人民代表大会和地方各级人民代表大会", quote := original.quote }
    else original
  results fixture compiled effects

#guard definitionControl (fun _ r => r) == [.agrees, .agrees, .unavailable]
#guard definitionControl (fun old r => { r with kind := old.kind }) == [.agrees, .differs, .unavailable]
#guard definitionControl (fun old r => { r with who := old.who }) == [.agrees, .differs, .unavailable]
#guard definitionControl (fun old r => { r with what := old.what }) == [.agrees, .differs, .unavailable]
#guard definitionControl (fun _ r => { r with cond := ["无关条件"] }) == [.agrees, .differs, .unavailable]

#guard results (altered fun r => { r with who := r.what }) compiled effects ==
  [.differs, .differs, .unavailable]
#guard results (altered fun r => { r with cond := ["无关条件"] }) compiled effects ==
  [.differs, .differs, .unavailable]
#guard (article2.reviewProjection.sentences.filter (·.source.provision.edition != snapshot.edition)).all
  fun s => align snapshot [article2.reviewProjection] s.source == .positionUnavailable .unavailableEdition

#guard match align snapshot [article2.reviewProjection] management.reading.source with
  | .aligned [r] => r.kind == .right && r.cond == ["依照法律规定"] &&
      management.expected.legalBasis.key == "cn.constitution.art2.legalBasis" &&
      management.expected.channels.key == "cn.constitution.channelsAndForms" &&
      management.expected.managementConditions .established .undetermined == .undetermined
  | _ => false

-- The second record describes the organs as actors of an exercise. The relative clause
-- names the people. Check the shared roles without conflating the modalities.
private def sharedExerciseFields (r : Norm) : Bool := Id.run do
  let [s] := article2.reviewProjection.sentences.filter (·.source == organs.reading.source) | return false
  let [subject, _, organsPhrase, _] := s.tree.children | return false
  let [modifier, _] := subject.children | return false
  let [_, action, power, _] := modifier.children | return false
  let m := organs.expected
  return r.who == String.join (Tree.tokens organsPhrase) &&
    r.what == String.join (Tree.tokens action ++ Tree.tokens power) && r.cond.isEmpty &&
    [m.npc, m.localCongress].all (powerOrgans.exerciseThrough principle.expected.holder m.action m.statePower)

#guard match align snapshot [article2.reviewProjection] organs.reading.source with
  | .aligned [r] => sharedExerciseFields r && !sharedExerciseFields { r with who := r.what } &&
      !sharedExerciseFields { r with what := r.who }
  | _ => false

private def individual : CnLaw.Objects.ObjectId := ⟨"case.individual"⟩

#guard results snapshot compiled (effects.map fun e =>
    if e.sentence == `CnLaw.Semantics.Constitution.StateInstitutions.powerOrgans then
      { e with effect := .power } else e) == [.agrees, .unavailable, .unavailable]

#guard
  let m := organs.expected
  !powerOrgans.exerciseThrough individual m.action m.statePower m.npc &&
  !powerOrgans.exerciseThrough m.actor management.expected.action m.statePower m.npc &&
  !powerOrgans.exerciseThrough m.actor m.action principle.expected.power m.npc &&
  !powerOrgans.exerciseThrough m.actor m.action m.statePower (.organization stateCouncilOrgId)

-- The third record includes the means in what, not as an independent cond entry.
private def sharedManagementFields (r : Norm) : Bool := Id.run do
  let [s] := article2.reviewProjection.sentences.filter (·.source == management.reading.source) | return false
  let [actor, predicate, _] := s.tree.children | return false
  let [basis, _, means, _, _] := predicate.children | return false
  return management.expected.actor == principle.expected.holder &&
    r.who == String.join (Tree.tokens actor) && r.what == String.join (Tree.tokens predicate) &&
    r.cond == [String.join (Tree.tokens basis)] && !(Tree.tokens means).isEmpty

#guard match align snapshot [article2.reviewProjection] management.reading.source with
  | .aligned [r] => sharedManagementFields r && !sharedManagementFields { r with who := r.what } &&
      !sharedManagementFields { r with what := r.who } && !sharedManagementFields { r with cond := [] }
  | _ => false

#guard
  let m := management.expected
  let query := publicManagement.managementInputsFor
  let full := fun _ _ => CnLaw.Organization.FactStatus.established
  query individual m.action m.stateAffairs full == none &&
  query m.actor organs.expected.action m.stateAffairs full == none &&
  query m.actor m.action organs.expected.statePower full == none &&
  [m.stateAffairs, m.economyCulture, m.socialAffairs].all fun matter =>
    let check := query m.actor m.action matter
    check full == some .established &&
    [m.channels, m.legalBasis].all fun missing =>
      check (fun domain input =>
        if domain == matter && input == missing then .undetermined else .established) == some .undetermined &&
      check (fun domain input =>
        if domain == matter && input == missing then .negated else .established) == some .negated

end CnLaw.ConstitutionArticle2NormChecks
CNLAW-END-TESTS -/
