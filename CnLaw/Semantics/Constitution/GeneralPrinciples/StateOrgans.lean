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

import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»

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
