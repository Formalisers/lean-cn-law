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
import CnLaw.Semantics.Shared.ActionVocabulary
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
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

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
              model_word powerState : OrgId := stateNature.subject.id =>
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
              (powerOrgans.identification, powerOrgans.powerState, powerOrgans.statePower, organs) => node }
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
            model_phrase affairsDomains : (List (ObjectId × List ObjectId)) :=
              [(publicManagement.economyCulture, [publicManagement.economyFacet, publicManagement.cultureFacet]),
               (publicManagement.socialAffairs, [publicManagement.socialFacet])] => node }
    | PUNCT "。"

/-! ## 第2条：规范原文对照与授权来源

下列定型对照仍由 Norm 核验调用；不作为新的作者入口，也不代替上面句法树的
行使机关和管理条件。第一款的 2018 年原文引用仍用于公布程序的授权来源。
-/

/-- 区别全国人大这一具名机关和地方各级人大的机关类别。 -/
@[legal_model] def statePowerOrganRefs : List OrgRef :=
  powerOrgans.organs

@[legal_model] def statePowerOrganRefsBinding : LegalModel (List OrgRef) :=
  ⟨{ source := constitutionFamily.source .amended2018 2 "2" "人民行使国家权力的机关是全国人民代表大会和地方各级人民代表大会。"
     methods := [.literal,.systematic]
     conclusion := "本款所称人民行使国家权力的机关是全国人大和地方各级人大。"
     scopeNote := "机关相同与实际行权条件分开。"
     supporting := [⟨npcIdentity.reading.source,.relatedProvision,"全国人大身份。 "⟩,
      ⟨localCongressClass.reading.source,.relatedProvision,"地方人大类别。 "⟩] }, statePowerOrganRefs⟩

@[legal_model] def statePowerOrganRefsMapping : LegalModel.EnumerationMapping statePowerOrganRefsBinding :=
  { entries := [("全国人民代表大会",[.organization npcOrgId]),("地方各级人民代表大会",[.organizationType localCongressType])] }

example : statePowerOrganRefs.contains (.organization npcOrgId) = true := by decide
example : statePowerOrganRefs.contains (.organization stateCouncilOrgId) = false := by decide

@[legal_model, legal_non_action] inductive StatePrinciple where
  | allPowerToPeople | democraticCentralism
  | centralUnifiedLeadership | localInitiative | localEnthusiasm
  deriving DecidableEq

def popularSovereigntySource : CnLaw.LawSource.SourceText :=
  editionFamily.source .amended2018 2 "1" "中华人民共和国的一切权力属于人民。"

@[legal_model] def popularSovereigntyPrinciple : LegalModel (List StatePrinciple) :=
  ⟨{ source := popularSovereigntySource
     methods := [.literal],conclusion := "中华人民共和国的一切权力属于人民。"
     scopeNote := "权力来源原则，并未列举直接行权方式。" },[.allPowerToPeople]⟩

@[legal_model] def popularSovereigntyMapping : EnumerationMapping popularSovereigntyPrinciple :=
  { entries := [("中华人民共和国的一切权力属于人民",[.allPowerToPeople])] }

@[norm_projection] def popularSovereigntyProjection : EnumerationProjection popularSovereigntyPrinciple :=
  { relation := .purpose,actor := "中华人民共和国",prerequisites := []
    decode := fun text => popularSovereigntyMapping.decode ("中华人民共和国的" ++ text) }

@[norm_projection] def statePowerOrganRefsProjection : EnumerationProjection statePowerOrganRefsBinding :=
  { relation := .authority,focus := .subject "行使国家权力",prerequisites := [],auditModelOmissions := true
    decode := decodeCoveredClauses "和" statePowerOrganRefsMapping.decode }

/-- 第2条第二款在同一权力来源下分别明确全国人大和地方各级人大。 -/
@[legal_model] def statePowerExercise : LegalModel (List (OrgRef × Action)) :=
  ⟨statePowerOrganRefsBinding.reading,statePowerOrganRefs.map (fun ref => (ref,.exerciseAuthority))⟩

@[legal_model] def statePowerExerciseMapping : EnumerationMapping statePowerExercise :=
  { entries := [("人民行使国家权力的机关是全国人民代表大会和地方各级人民代表大会",
      [(.organization npcOrgId,.exerciseAuthority),(.organizationType localCongressType,.exerciseAuthority)])]
    termsPresent := by simp }

@[legal_model, legal_organization_use] def statePowerExerciseRefs : OrganizationReferences statePowerExerciseMapping :=
  ⟨fun (ref,_) => some ref⟩

@[norm_projection] def statePowerExerciseProjection : EnumerationProjection statePowerExercise :=
  { relation := .authority,focus := .subject "行使国家权力",prerequisites := [],auditModelOmissions := true
    decode := fun text => do
      let actors ← statePowerOrganRefsProjection.decode text
      return actors.map (fun ref => (ref,.exerciseAuthority)) }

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
def publicManagementRequirementsFromEvidence (_matter : PublicManagementMatter)
    (evidence : CnLaw.Objects.ObjectId → FactStatus) : Option FactStatus := do
  unless [`legalBasis, `channels].all
      (CnLaw.Syntax.SemanticCompleteness.hasUniqueInputLeaf publicManagement.syntax) do
    none
  return publicManagement.managementContext (fun _ key => evidence key) (fun _ key => evidence key)

@[legal_model] def publicManagementRequirementsBinding :
    LegalModel (PublicManagementMatter → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := constitutionFamily.source .amended2018 2 "3" "人民依照法律规定，通过各种途径和形式，管理国家事务，管理经济和文化事业，管理社会事务。"
     methods := [.literal],conclusion := "人民通过依法规定的各种途径和形式管理国家、经济文化和社会事务。"
     scopeNote := "本款不闭合具体途径；实际适用法律和程序另核。"
     externalFacts := ["具体法律依据。", "实际采用的途径、形式及其适用程序。"] },
    publicManagementRequirements⟩

@[legal_model] def publicManagementMatters : LegalModel (List (Action × PublicManagementMatter)) :=
  ⟨publicManagementRequirementsBinding.reading,[(.manage,.stateAffairs),(.manage,.economyCulture),(.manage,.socialAffairs)]⟩

@[legal_model] def publicManagementMattersMapping : EnumerationMapping publicManagementMatters :=
  { entries := [("人民依照法律规定，通过各种途径和形式，管理国家事务，管理经济和文化事业，管理社会事务",
    [(.manage,.stateAffairs),(.manage,.economyCulture),(.manage,.socialAffairs)])]
    termsPresent := by simp }

@[norm_projection] def publicManagementMattersProjection : EnumerationProjection publicManagementMatters :=
  { relation := .right,actor := "人民",prerequisites := ["依照法律规定"],auditModelOmissions := true
    decode := fun text => publicManagementMattersMapping.decode ("人民" ++ text) }

attribute [deprecated "Legacy Norm list. Read the relevant temporal organization property instead." (since := "2026-12-16")]
  StatePrinciple
  popularSovereigntyPrinciple popularSovereigntyMapping popularSovereigntyProjection

end CnLaw.Semantics.Constitution.StateInstitutions
