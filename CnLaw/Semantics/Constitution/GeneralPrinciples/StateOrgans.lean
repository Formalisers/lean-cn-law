import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Kernel.LegalModel.EditionBindings
import CnLaw.Kernel.LegalModel.StructuredProjection
import CnLaw.Kernel.LegalModel.TemporalQuery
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

/-! 宪法总纲：尚未逐条迁移的国家权力与机构条文。 -/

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
          | NOUN "国家"
            , { explanation := "「国家」限定「权力」，使其成为本款国家权力行使关系的对象。"
                value := .fromSyntax }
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
    | VERB "是"
      , { explanation := "系词列明人民行使国家权力的两类机关，不是在本款确定个案权限。"
          value := .fromSyntax }
    -- AI 层级原文：名词短语｜全国人民代表大会和地方各级人民代表大会
    | NOUN
      | PROPN "全国人民代表大会" export_term npcTerm =>
          model_word npc : CnLaw.Organization.OrgRef := (CnLaw.Organization.OrgRef.organization npcOrgId) =>
            { explanation := "全国人民代表大会是具名中央机关；「全国人民代表大会」沿用既有机关身份。"
              value := .term npc
              scopeFacets := [⟨"机关身份", "只引用既有机关标识，不在此核查某一届组成或现实记录。"⟩] }
      | CCONJ "和" []
      -- AI 层级原文：名词短语｜地方各级人民代表大会
      | NOUN .conj export_term localCongressTerm
        -- AI 层级原文：名词短语·修饰｜地方各级
        | NOUN .adjunction
          | NOUN "地方"
            , { explanation := "限定为地方，不包括全国人民代表大会。", value := .fromSyntax }
          -- AI 层级原文：名词短语｜各级
          | NOUN
            | DET "各"
              , { explanation := "逐一限定实际设有人民代表大会的地方层级。", value := .fromSyntax }
            | NOUN "级"
              , { explanation := "表示行政层级，本款不列举其层级。", value := .fromSyntax }
        | NOUN "人民代表大会"
          , { explanation := "由地方各级限定；完整短语指机关类别，不是某个具体组织。"
              value := .fromSyntax }
      , { description := "全国人大与地方各级人大在谓项并列；各机关的具体职权由有关条文另定。"
          formalization := fun node =>
            model_phrase root_field organs : (List CnLaw.Organization.OrgRef) :=
              [.organization npcOrgId, .organizationType localCongressType] => node }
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
        | ADP "依照"
          , { explanation := "「依照」引出管理活动必须遵循的法律依据，是条件而非独立的目的。"
              value := .fromSyntax }
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律"
            , { explanation := "「法律」限定规定的来源，不把这里预设为任何具体法律名称、法规或任意规范性文件。"
                value := .fromSyntax }
          | NOUN "规定" =>
              model_word root_field legalBasis : CnLaw.Objects.ObjectId :=
                ⟨"cn.constitution.art2.legalBasis"⟩ =>
                  { explanation := "「法律规定」是管理活动的法定依据要求；具体依据与程序须另查实际适用法律。"
                    value := .term legalBasis
                    scopeFacets := [⟨"适用条件", "人民管理事务须依照法律规定，不能由本句直接推出无法律依据的授权或权利。"⟩] }
        , { description := "以法律规定为依据。", adjunctDistribution := .distributive }
      | PUNCT "，"
      -- AI 层级原文：介词短语·修饰｜通过各种途径和形式
      | ADP .adjunction
        | ADP "通过"
          , { explanation := "「通过」引出管理活动可以采用的途径和形式，不是仅限一种单一方式。"
              value := .fromSyntax }
        -- AI 层级原文：名词短语｜各种途径和形式
        | NOUN
          | DET "各种"
            , { explanation := "「各种」表示途径和形式的开放性，不把本款读成穷尽列举；具体边界仍受法律规定约束。"
                value := .fromSyntax }
          | NOUN "途径"
            , { explanation := "「途径」是达到管理目的的渠道，不自行授予任何主体或程序。"
                value := .fromSyntax }
          | CCONJ "和" []
          | NOUN "形式" .conj =>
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
            | NOUN "国家"
              , { explanation := "「国家」限定所管理的是国家层面的事务，不指国家作为权力归属主体本身。"
                  value := .fromSyntax }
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
            | NOUN "经济"
              , { explanation := "「经济」与「文化」并列，共同限定成为管理对象的事业。"
                  value := .fromSyntax }
            | CCONJ "和" []
            | NOUN "文化" .conj
              , { explanation := "「文化」与「经济」并列，限定本项事业的范围。"
                  value := .fromSyntax }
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
            | NOUN "社会"
              , { explanation := "「社会」限定所管理的是社会事务，不把社会等同于国家或某个国家机关。"
                  value := .fromSyntax }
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
              CnLaw.Organization.FactStatus.and => node }
    | PUNCT "。"

/-! ## 第2条：规范原文对照与授权来源

下列定型对照仍由 Norm 核验调用；不作为新的作者入口，也不代替上面句法树的
行使机关和管理条件。第一款的 2018 年原文引用仍用于公布程序的授权来源。
-/

/-- 区别全国人大这一具名机关和地方各级人大的机关类别。 -/
@[legal_model] def statePowerOrganRefs : List OrgRef :=
  powerOrgans.model.expected.organs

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

/-! ## 第3条：民主集中制、代表机关与中央地方的职权划分

四款分别说明国家机构的组织原则、人民代表大会对人民的关系、行政监察审判检察机关
与人民代表大会的关系，以及中央和地方国家机构职权划分的原则。第一款至第三款
不直接授予个案职权；第二款不区分直接选举与间接选举，第三款不把「人民代表大会」
改写成原文没有的「本级人民代表大会」。第三款自 2018 年起增加监察机关，其他列名
机关、其余三款及其余文字在 1982 年以来的六个登记版本中未变。

第三款只在并列主语内登记 2018 年增加的「监察机关」，其余成分沿用。
-/


formalized_article article3
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国的国家机构实行民主集中制的原则。
  | S democraticCentralism source 3 "1"
    -- AI 层级原文：名词短语｜中华人民共和国的国家机构
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm =>
            model_word root_field subject : TemporalOrganization := stateNature.subject =>
              { explanation := "复用第一条的中华人民共和国组织标识；本款只说明国家机构的组织原则。"
                value := .term subject
                scopeFacets := [⟨"主体", "只标识同一国家，不认定成立日期、存续或具体职权。"⟩] }
      | PART "的"
      | NOUN "国家机构" export_term stateOrganTerm =>
          model_word root_field organs : ObjectId :=
            ⟨"cn.constitution.art3.stateOrgans"⟩ =>
            { explanation := "「国家机构」是本款组织原则所及的机关类别；不是具体机关名册或个案授权。"
              value := .term organs
              scopeFacets := [⟨"类别范围", "具体机关身份、层级和职权另依有拘束力的法源及事实核对。"⟩] }
    | VERB "实行" =>
        model_word root_field implementation : ObjectId :=
          ⟨"cn.constitution.art3.implementDemocraticCentralism"⟩ =>
            { explanation := "「实行」把国家机构与本款原则联系起来，不在此推出某个表决或任免程序。"
              value := .term implementation
              scopeFacets := [⟨"规范性质", "原则性规范；具体实施制度仍须查其他条文及法律。"⟩] }
    -- AI 层级原文：名词短语｜民主集中制的原则
    | NOUN
      | NOUN "民主集中制" export_term democraticCentralismTerm =>
          model_word root_field principle : ObjectId :=
            ⟨"cn.constitution.democraticCentralism"⟩ =>
              { explanation := "「民主集中制」是本款国家机构的组织原则；名称不单独展开其制度内容。"
                value := .term principle
                scopeFacets := [⟨"含义范围", "不从该标识直接推出一切事项的表决规则，也不把它读成仅集中或仅民主。"⟩] }
      | PART "的"
      | NOUN "原则"
    | PUNCT "。"

  -- AI 层级原文：句子｜全国人民代表大会和地方各级人民代表大会都由民主选举产生，对人民负责，受人民监督。
  | S representativeOrigin source 3 "2"
    -- AI 层级原文：名词短语｜全国人民代表大会和地方各级人民代表大会
    | NOUN
      | PROPN "全国人民代表大会" =>
          use_term powerOrgans.npcTerm =>
            model_word npcOrgans : OrgRef := (.organization npcOrgId) =>
              { explanation := "「全国人民代表大会」复用第二条第二款的具名机关身份。"
                value := .term npcOrgans
                scopeFacets := [⟨"机关身份", "不复核某一届的组成或现实履职记录。"⟩] }
      | CCONJ "和"
      -- AI 层级原文：名词短语｜地方各级人民代表大会
      | NOUN
        -- AI 层级原文：名词短语·修饰｜地方各级
        | NOUN .adjunction
          | NOUN "地方"
          | NOUN "各级"
        | NOUN "人民代表大会"
        , { description := "「地方各级」限定其后的「人民代表大会」，不单指某一级或某个具名地方人大。"
            formalization := fun node => use_term powerOrgans.localCongressTerm => node }
      , { description := "全国人民代表大会和地方各级人民代表大会共同作主语，后面的三项谓语均由二者承担。"
          formalization := fun node =>
            model_phrase root_field representativeOrgans : (List OrgRef) :=
              powerOrgans.organs => node }
    | ADV "都" =>
        model_word root_field quantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
          { explanation := "「都」把后面的产生、负责和监督关系一并覆盖到两类人民代表大会。"
            value := .term quantifier
            scopeFacets := [⟨"量化范围", "覆盖本款列出的两类机关，不把某一类的属性误读为另一类的属性。"⟩] }
    -- AI 层级原文：动词短语｜由民主选举产生，对人民负责，受人民监督
    | VERB
      -- AI 层级原文：动词短语｜由民主选举产生
      | VERB
        | ADP "由"
        | NOUN "民主选举" export_term democraticElectionTerm =>
            model_word root_field election : ObjectId :=
              ⟨"cn.constitution.art3.democraticElection"⟩ =>
                { explanation := "「民主选举」是本款产生人民代表大会的方式；本款不区分直接选举与间接选举。"
                  value := .term election
                  scopeFacets := [⟨"方式范围", "具体选民、候选人和选举程序另依选举法律及事实核对，不由本款直接证明。"⟩] }
        | VERB "产生"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜对人民负责
      | VERB
        | ADP "对"
        | NOUN "人民" =>
            use_term popularSovereignty.peopleTerm =>
              model_word root_field people : ObjectId := popularSovereignty.holder =>
                { explanation := "「人民」复用第二条第一款的整体政治主体身份，不缩减为单个公民或机关。"
                  value := .term people
                  scopeFacets := [⟨"主体范围", "同一人民同时是负责的对象和之后监督关系的主体。"⟩] }
        | VERB "负责" =>
            model_word root_field accountability : ObjectId :=
              ⟨"cn.constitution.art3.accountableToPeople"⟩ =>
                { explanation := "「负责」表示人民代表大会对人民的宪法责任关系，不是具体追责程序。"
                  value := .term accountability
                  scopeFacets := [⟨"关系范围", "责任关系的具体实现方式、法律后果和救济程序另核。"⟩] }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜受人民监督
      | VERB
        | VERB "受"
        | NOUN "人民"
        | VERB "监督" =>
            model_word root_field supervision : ObjectId :=
              ⟨"cn.constitution.art3.supervisedByPeople"⟩ =>
                { explanation := "「受人民监督」表示人民代表大会处于人民监督之下的宪法关系。"
                  value := .term supervision
                  scopeFacets := [⟨"关系范围", "「监督」不等于具体罢免或诉讼程序；本款也未限定唯一监督渠道。"⟩] }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家行政机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。
  -- AI 层级原文：分版原文由下列同一棵树产生；2018 年版只在主语内增加一个成员。
  | S stateOrganAccountability source
      (open stateOrganAccountability in
        CnLaw.Syntax.RetainedSource.binaryRelations
          (fun edition => (editionFamily.reference? edition).bind fun ref =>
            CnLaw.Generated.Constitution.RetainedParagraphs.sourceAt? ref 3 3)
          "列名机关均与人民代表大会具有本款的三项关系。"
          "不由这三项关系推断同级机关或个案任免、报告及监督程序。"
          [administrationAtNode, supervisionCommissionAtNode, courtAtNode, procuratorateAtNode]
          congressCategoryAtNode [formationAtNode, accountabilityAtNode, supervisionAtNode]
          [pronounResponsibleAtNode, pronounSupervisedAtNode])
    | NOUN
      | NOUN "国家行政机关" =>
          model_word administration : OrgType := stateAdministrativeType
            at_slot ⟨`administration, .nominal⟩ =>
            { explanation := "", value := .term administration }
      | PUNCT "、"
      | ([node_version retained_from .enacted1982 through .amended2004 absent,
          node_version retained_from .amended2018 =>
            (| NOUN
              | NOUN "监察机关" =>
                  model_word supervisionCommission : OrgType := supervisionType
                    at_slot ⟨`supervisionCommission, .nominal⟩ =>
                    { explanation := "", value := .term supervisionCommission }
              | PUNCT "、")])
      | NOUN "审判机关" =>
          model_word court : OrgType := peopleCourtType
            at_slot ⟨`court, .nominal⟩ =>
            { explanation := "", value := .term court }
      | PUNCT "、"
      | NOUN "检察机关" =>
          model_word procuratorate : OrgType := peopleProcuratorateType
            at_slot ⟨`procuratorate, .nominal⟩ =>
            { explanation := "", value := .term procuratorate }
    | ADV "都"
    | VERB
      | VERB
        | ADP "由"
        | NOUN "人民代表大会" =>
            model_word congressCategory : ObjectId := ⟨"cn.constitution.art3.peopleCongress"⟩
              at_slot ⟨`congressCategory,  .predicate⟩ =>
              { explanation := "", value := .term congressCategory }
        | VERB "产生" =>
            model_word formation : ObjectId := ⟨"cn.constitution.art3.formedByCongress"⟩
              at_slot ⟨`formation,  .predicate⟩ =>
              { explanation := "", value := .term formation }
      | PUNCT "，"
      | VERB .conj
        | ADP "对"
        | PRON "它" =>
            model_word pronounResponsible : ObjectId := stateOrganAccountability.congressCategory
              at_slot ⟨`pronounResponsible,  .predicate⟩ =>
              { explanation := "", value := .term pronounResponsible }
        | VERB "负责" =>
            model_word accountability : ObjectId := ⟨"cn.constitution.art3.accountableToCongress"⟩
              at_slot ⟨`accountability,  .predicate⟩ =>
              { explanation := "", value := .term accountability }
      | PUNCT "，"
      | VERB .conj
        | VERB "受"
        | PRON "它" =>
            model_word pronounSupervised : ObjectId := stateOrganAccountability.congressCategory
              at_slot ⟨`pronounSupervised,  .predicate⟩ =>
              { explanation := "", value := .term pronounSupervised }
        | VERB "监督" =>
            model_word supervision : ObjectId := ⟨"cn.constitution.art3.supervisedByCongress"⟩
              at_slot ⟨`supervision,  .predicate⟩ =>
              { explanation := "", value := .term supervision }
    | PUNCT "。"

  -- AI 层级原文：句子｜中央和地方的国家机构职权的划分，遵循在中央的统一领导下，充分发挥地方的主动性、积极性的原则。
  | S centralLocalDivision source 3 "4"
    -- AI 层级原文：名词短语｜中央和地方的国家机构职权的划分
    | NOUN
      -- AI 层级原文：名词短语｜中央和地方的国家机构职权
      | NOUN
        -- AI 层级原文：名词短语｜中央和地方的国家机构
        | NOUN
          | NOUN "中央"
          | CCONJ "和"
          | NOUN "地方"
          | PART "的"
          | NOUN "国家机构"
          , { description := "「中央和地方」共同限定「国家机构」，是职权划分所涉的两端，而非两个割裂的句子。"
              formalization := fun node =>
                model_phrase root_field centralLocalOrgans : ObjectId :=
                  ⟨"cn.constitution.art3.centralAndLocalStateOrgans"⟩ => node }
        | NOUN "职权"
      | PART "的"
      | NOUN "划分" =>
          model_word root_field division : ObjectId :=
            ⟨"cn.constitution.art3.divisionOfFunctionsAndPowers"⟩ =>
              { explanation := "「职权划分」是本款所规范的对象，不等于已经完成或认可某一具体权限配置。"
                value := .term division
                scopeFacets := [⟨"对象范围", "本款只提出划分原则；具体职权须从有效法源及组织形式核对。"⟩] }
      , { description := "本句被规范的对象是中央和地方国家机构的职权划分。",
          syntaxRef := some `divisionTopic }
    | PUNCT "，"
    | VERB "遵循"
    -- AI 层级原文：名词短语｜在中央的统一领导下，充分发挥地方的主动性、积极性的原则
    | NOUN
      -- AI 层级原文：名词短语·修饰｜在中央的统一领导下，充分发挥地方的主动性、积极性的
      | NOUN .adjunction
        -- AI 层级原文：动词短语｜在中央的统一领导下，充分发挥地方的主动性、积极性
        | VERB
          -- AI 层级原文：介词短语·修饰｜在中央的统一领导下
          | ADP .adjunction
            | ADP "在"
            -- AI 层级原文：名词短语｜中央的统一领导
            | NOUN
              | NOUN "中央"
              | PART "的"
              | NOUN "统一领导"
              , { description := "「中央的统一领导」是「在……下」所引出的领导体制限定。"
                  formalization := fun node =>
                    model_phrase root_field centralLeadership : ObjectId :=
                      ⟨"cn.constitution.art3.centralUnifiedLeadership"⟩ => node }
            | NOUN "下"
            , { description := "默认直接限定「充分发挥」；不是独立的授权依据。"
                syntaxCandidates := [{
                  key := some `divisionBackground
                  fromTargets := [`localExercisePhrase]
                  target := `divisionTopic
                  reason := "逗号容许读成划分的总体背景；语序与中国政府网英译更支持限定「充分发挥」。" }] }
          | PUNCT "，"
          -- AI 层级原文：动词短语｜充分发挥地方的主动性、积极性
          | VERB
            | ADV "充分"
            | VERB "发挥" =>
                model_word root_field localExercise : ObjectId :=
                  ⟨"cn.constitution.art3.givePlayToLocalInitiative"⟩ =>
                    { explanation := "发挥地方主动性、积极性，不在此设立具体权力。", value := .term localExercise }
            -- AI 层级原文：名词短语｜地方的主动性、积极性
            | NOUN
              | NOUN "地方"
              | PART "的"
              -- AI 层级原文：名词短语｜主动性、积极性
              | NOUN
                | NOUN "主动性" export_term localInitiativeTerm =>
                    model_word root_field localInitiative : ObjectId :=
                      ⟨"cn.constitution.art3.localInitiative"⟩ =>
                        { explanation := "「主动性」是要求在中央统一领导下充分发挥的地方面向。"
                          value := .term localInitiative
                          scopeFacets := [⟨"关系范围", "主动性不是脱离中央统一领导或法律的自主权。"⟩] }
                | PUNCT "、"
                | NOUN "积极性" export_term localEnthusiasmTerm =>
                    model_word root_field localEnthusiasm : ObjectId :=
                      ⟨"cn.constitution.art3.localEnthusiasm"⟩ =>
                        { explanation := "「积极性」与「主动性」并列，是同一原则下并列要求充分发挥的另一个面向。"
                          value := .term localEnthusiasm
                          scopeFacets := [⟨"关系范围", "不把两个并列词读成互相替代，也不当成具体职权清单。"⟩] }
            , { description := "「充分发挥」是当前修饰对象。", syntaxRef := some `localExercisePhrase }
          , { description := "在中央统一领导下发挥地方主动性、积极性。"
              formalization := fun node =>
                model_phrase leadershipScope : (PropertyAttribution ObjectId ObjectId) :=
                  ⟨localExercise, centralLeadership⟩ => node }
        | PART "的" []
      | NOUN "原则" =>
          model_word root_field divisionPrinciple : ObjectId :=
            ⟨"cn.constitution.art3.centralLocalDivisionPrinciple"⟩ =>
              { explanation := "中心词「原则」承接整个前置修饰语。"
                value := .term divisionPrinciple
                scopeFacets := [⟨"规范性质", "本款规定划分原则，不自行列举任何机关的权限。"⟩] }
    | PUNCT "。"

/-! ## 第3条第3款：由人大产生、负责和受监督的机关类别 -/

@[legal_model] def congressAccountableClassesBinding : LegalModel (List OrgType) :=
  let selected := stateOrganAccountability.modelInEdition ⟨.amended2018, by decide⟩
  ⟨(stateOrganAccountability.readingAt .amended2018).get (by decide),
    (selected.expected.filterMap (fun rel => (rel.participants true).getLeft?)).eraseDups⟩

@[legal_model] def congressAccountableClassesMapping : LegalModel.EnumerationMapping congressAccountableClassesBinding :=
  { entries := [("国家行政机关",[stateAdministrativeType]),("监察机关",[supervisionType]),
    ("审判机关",[peopleCourtType]),("检察机关",[peopleProcuratorateType])] }

@[legal_model] def democraticCentralismPrinciple : LegalModel (List StatePrinciple) :=
  ⟨{ source := constitutionFamily.source .amended2018 3 "1" "中华人民共和国的国家机构实行民主集中制的原则。"
     methods := [.literal],conclusion := "国家机构实行民主集中制原则。"
     scopeNote := "原则本身不推出具体表决或机构授权程序。" },[.democraticCentralism]⟩

@[legal_model] def democraticCentralismMapping : EnumerationMapping democraticCentralismPrinciple :=
  { entries := [("中华人民共和国的国家机构实行民主集中制的原则",[.democraticCentralism])] }

@[norm_projection] def democraticCentralismProjection : EnumerationProjection democraticCentralismPrinciple :=
  { relation := .purpose,actor := "中华人民共和国的国家机构",prerequisites := []
    decode := fun text => democraticCentralismMapping.decode ("中华人民共和国的国家机构" ++ text) }

@[legal_model, legal_non_action] inductive RepresentativeOrganRelation where
  | democraticallyElected | accountableToPeople | supervisedByPeople
  | formedByCongress | accountableToCongress | supervisedByCongress
  deriving DecidableEq

@[legal_model] def representativeOrganRelations : LegalModel (List RepresentativeOrganRelation) :=
  ⟨{ source := constitutionFamily.source .amended2018 3 "2" "全国人民代表大会和地方各级人民代表大会都由民主选举产生，对人民负责，受人民监督。"
     methods := [.literal],conclusion := "各级人大由民主选举产生，并对人民负责、受人民监督。"
     scopeNote := "产生、负责和监督是三种关系；具体选举程序及监督方式另依法核验。" },
    [.democraticallyElected,.accountableToPeople,.supervisedByPeople]⟩

@[legal_model] def representativeOrganRelationsMapping : EnumerationMapping representativeOrganRelations :=
  { entries := [("全国人民代表大会和地方各级人民代表大会都由民主选举产生，对人民负责，受人民监督",
    [.democraticallyElected,.accountableToPeople,.supervisedByPeople])] }

@[norm_projection] def representativeOrganRelationsProjection : EnumerationProjection representativeOrganRelations :=
  { relation := .procedure,actor := "全国人民代表大会和地方各级人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := fun text => representativeOrganRelationsMapping.decode ("全国人民代表大会和地方各级人民代表大会都" ++ text) }

@[legal_model] def representativeOrganActors : LegalModel (List OrgRef) :=
  ⟨representativeOrganRelations.reading,statePowerOrganRefs⟩

@[legal_model] def representativeOrganActorsMapping : EnumerationMapping representativeOrganActors :=
  { entries := [("全国人民代表大会",[.organization npcOrgId]),("地方各级人民代表大会",[.organizationType localCongressType])] }

@[norm_projection] def representativeOrganActorsProjection : EnumerationProjection representativeOrganActors :=
  { relation := .procedure,focus := .subject "由民主选举产生，对人民负责，受人民监督",prerequisites := []
    decode := decodeCoveredClauses "和" representativeOrganActorsMapping.decode }

@[norm_projection] def congressAccountableClassesProjection : EnumerationProjection congressAccountableClassesBinding :=
  { relation := .procedure,focus := .subject "都由人民代表大会产生，对它负责，受它监督"
    prerequisites := [],decode := decodeCoveredClauses "、" congressAccountableClassesMapping.decode,auditModelOmissions := true }

@[legal_model] def congressAccountabilityRelations : LegalModel (List RepresentativeOrganRelation) :=
  let selected := stateOrganAccountability.modelInEdition ⟨.amended2018, by decide⟩
  let modes := (selected.expected.map (·.property)).eraseDups
  let decode := fun mode =>
    if mode == stateOrganAccountability.formation then some RepresentativeOrganRelation.formedByCongress
    else if mode == stateOrganAccountability.accountability then some .accountableToCongress
    else if mode == stateOrganAccountability.supervision then some .supervisedByCongress
    else none
  ⟨congressAccountableClassesBinding.reading, modes.filterMap decode⟩

-- Only the closed reduction of the already checked 2018 model needs extra recursion depth.
set_option maxRecDepth 2048 in
@[legal_model] def congressAccountabilityRelationsMapping : EnumerationMapping congressAccountabilityRelations :=
  { entries := [("都由人民代表大会产生，对它负责，受它监督",[.formedByCongress,.accountableToCongress,.supervisedByCongress])]
    complete := List.Perm.refl _ }

@[norm_projection] def congressAccountabilityRelationsProjection : EnumerationProjection congressAccountabilityRelations :=
  { relation := .procedure,actor := "国家行政机关、监察机关、审判机关、检察机关",prerequisites := []
    decode := congressAccountabilityRelationsMapping.decode,auditModelOmissions := true }

/-- 统一领导和地方的主动性、积极性同时构成职权划分原则，
本款没有给出某个机关的具体权限清单。 -/
@[legal_model] def centralLocalDivisionPrinciples : LegalModel (List StatePrinciple) :=
  ⟨{ source := constitutionFamily.source .amended2018 3 "4" "中央和地方的国家机构职权的划分，遵循在中央的统一领导下，充分发挥地方的主动性、积极性的原则。"
     methods := [.literal],conclusion := "在中央统一领导下发挥地方主动性、积极性。"
     scopeNote := "划分原则不自动推出特定机关的权限；各项权限另依法源。" },
    [.centralUnifiedLeadership,.localInitiative,.localEnthusiasm]⟩

@[legal_model] def centralLocalDivisionPrinciplesMapping : EnumerationMapping centralLocalDivisionPrinciples :=
  { entries := [("中央和地方的国家机构职权的划分，遵循在中央的统一领导下，充分发挥地方的主动性、积极性的原则",
    [.centralUnifiedLeadership,.localInitiative,.localEnthusiasm])]
    termsPresent := by simp }

@[norm_projection] def centralLocalDivisionPrinciplesProjection : EnumerationProjection centralLocalDivisionPrinciples :=
  { relation := .purpose,actor := "中央和地方的国家机构",prerequisites := []
    decode := fun text => do
      let clause ← text.dropPrefix? "职权的划分"
      centralLocalDivisionPrinciplesMapping.decode ("中央和地方的国家机构职权的划分，" ++ clause.toString) }

attribute [deprecated "Legacy Norm list. Read the relevant temporal organization property instead." (since := "2026-12-16")]
  StatePrinciple
  popularSovereigntyPrinciple popularSovereigntyMapping popularSovereigntyProjection
  democraticCentralismPrinciple democraticCentralismMapping democraticCentralismProjection
  centralLocalDivisionPrinciples centralLocalDivisionPrinciplesMapping centralLocalDivisionPrinciplesProjection

/-! ## 第29条：国家的武装力量类别 -/

/-- 不把武装力量这一宪法概念等同于某一个具名组织或具体行动指令。 -/
@[legal_model] def armedForcesType : OrgType := ⟨"prc.armed_forces"⟩

@[legal_model] def armedForcesIdentity : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 29 "1" "中华人民共和国的武装力量属于人民。它的任务是巩固国防，抵抗侵略，保卫祖国，保卫人民的和平劳动，参加国家建设事业，努力为人民服务。"
     methods := [.literal]
     conclusion := "武装力量属于人民，是本条概括的组织类别。"
     scopeNote := "不从此条推出某具体单位、具体行动或个人权限。" }, armedForcesType⟩

@[legal_model, legal_organization] def armedForcesNames : IdentityNames armedForcesIdentity :=
  ⟨["中华人民共和国的武装力量","武装力量"], by decide, by decide, by decide, false, []⟩

/-! ## 第29条：武装力量归属、宪法任务与国家建设职责
下列只表示宪法的抽象组织性质和任务类别，不推断任何现实行动、
部署、命令、执法权或具体机关的合法授权。 -/
@[legal_model, legal_non_action] inductive ArmedForcesPurpose where
  | belongsToPeople | consolidateDefense | resistAggression | protectCountry
  | protectPeacefulLabor | nationalConstruction | servePeople
  deriving DecidableEq

@[legal_model] def armedForcesPurposes : LegalModel (List ArmedForcesPurpose) :=
  ⟨{ source := armedForcesIdentity.reading.source
     methods := [.literal],conclusion := "武装力量归属人民并承担六项明示宪法任务。"
     scopeNote := "只表示条文明示任务类别，不把任务当作现实军事行动或具体权限。" },
    [.belongsToPeople,.consolidateDefense,.resistAggression,.protectCountry,.protectPeacefulLabor,.nationalConstruction,.servePeople]⟩

@[legal_model] def armedForcesPurposesMapping : EnumerationMapping armedForcesPurposes :=
  { entries := [("中华人民共和国的武装力量属于人民",[.belongsToPeople]),
      ("它的任务是巩固国防",[.consolidateDefense]),("抵抗侵略",[.resistAggression]),
      ("保卫祖国",[.protectCountry]),("保卫人民的和平劳动",[.protectPeacefulLabor]),
      ("参加国家建设事业",[.nationalConstruction]),("努力为人民服务",[.servePeople])] }

@[norm_projection] def armedForcesPurposesProjection : EnumerationProjection armedForcesPurposes :=
  { relation := .purpose,actor := "中华人民共和国的武装力量",prerequisites := [],auditModelOmissions := true
    decode := fun text => do
      let [ownership,tasks] := text.splitOn "。" | none
      let owner ← armedForcesPurposesMapping.decode ("中华人民共和国的武装力量" ++ ownership)
      let list ← decodeCoveredClauses "，" armedForcesPurposesMapping.decode tasks
      return owner ++ list }

@[legal_model, legal_non_action] inductive DefenseConstructionGoal where
  | revolutionary | modern | regular | strengthenedDefense
  deriving DecidableEq

@[legal_model] def defenseConstructionGoals : LegalModel (List DefenseConstructionGoal) :=
  ⟨{ source := constitutionFamily.source .amended2018 29 "2" "国家加强武装力量的革命化、现代化、正规化的建设，增强国防力量。"
     methods := [.literal],conclusion := "国家加强武装力量三方面建设，增强国防力量。"
     scopeNote := "宪法建设职责的抽象范围，不预设具体手段或现实现状。" },
    [.revolutionary,.modern,.regular,.strengthenedDefense]⟩

@[legal_model] def defenseConstructionGoalsMapping : EnumerationMapping defenseConstructionGoals :=
  { entries := [("国家加强武装力量的革命化、现代化、正规化的建设，增强国防力量",
    [.revolutionary,.modern,.regular,.strengthenedDefense])] }

@[norm_projection] def defenseConstructionGoalsProjection : EnumerationProjection defenseConstructionGoals :=
  { relation := .duty,actor := "国家",prerequisites := [],auditModelOmissions := true
    decode := fun text => defenseConstructionGoalsMapping.decode ("国家" ++ text) }

end CnLaw.Semantics.Constitution.StateInstitutions
