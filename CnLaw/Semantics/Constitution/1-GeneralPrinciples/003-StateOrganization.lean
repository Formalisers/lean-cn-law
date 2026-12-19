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
      -- AI 层级原文：名词短语·修饰｜中华人民共和国的
      | NOUN .adjunction
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm =>
              model_word root_field subject : TemporalOrganization := stateNature.subject =>
                { explanation := "复用第一条的中华人民共和国组织标识；本款只说明国家机构的组织原则。"
                  value := .term subject
                  scopeFacets := [⟨"主体", "只标识同一国家，不认定成立日期、存续或具体职权。"⟩] }
        | PART "的" []
      | NOUN "国家机构" export_term stateOrganTerm =>
          model_word root_field organs : ObjectId :=
            ⟨"cn.constitution.art3.stateOrgans"⟩ =>
            { explanation := "「国家机构」是本款组织原则所及的机关类别；不是具体机关名册或个案授权。"
              value := .term organs
              scopeFacets := [⟨"类别范围", "具体机关身份、层级和职权另依有拘束力的法源及事实核对。"⟩] }
    -- AI 层级原文：动词短语｜实行民主集中制的原则
    | VERB
      | VERB "实行" =>
          model_word root_field implementation : ObjectId :=
            ⟨"cn.constitution.art3.implementDemocraticCentralism"⟩ =>
              { explanation := "「实行」把国家机构与本款原则联系起来，不在此推出某个表决或任免程序。"
                value := .term implementation
                scopeFacets := [⟨"规范性质", "原则性规范；具体实施制度仍须查其他条文及法律。"⟩] }
      -- AI 层级原文：名词短语｜民主集中制的原则
      | NOUN
        -- AI 层级原文：名词短语·修饰｜民主集中制的
        | NOUN .adjunction
          | NOUN "民主集中制" export_term democraticCentralismTerm =>
              model_word root_field principle : ObjectId :=
                ⟨"cn.constitution.democraticCentralism"⟩ =>
                  { explanation := "「民主集中制」是本款实行的组织原则。"
                    value := .term principle
                    scopeFacets := [⟨"含义范围", "不直接推出具体表决规则，也不把它读成仅集中或仅民主。"⟩] }
          | PART "的" []
        | NOUN "原则" =>
            model_word principleHead : ObjectId := democraticCentralism.principle =>
              { explanation := "中心词「原则」承接民主集中制，不另设一项组织制度。"
                value := .term principleHead }
      , { description := "「实行」连接国家机构与民主集中制组织原则，不是个案授权。"
          formalization := fun node =>
            model_phrase principleRelation :
              (CnLaw.Objects.ObjectRelation Bool (ObjectId ⊕ ObjectId) ObjectId) :=
              ⟨(fun isOrgan => if isOrgan then .inl democraticCentralism.organs
                else .inr democraticCentralism.principle), democraticCentralism.implementation⟩ => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜全国人民代表大会和地方各级人民代表大会都由民主选举产生，对人民负责，受人民监督。
  | S representativeOrigin source 3 "2"
    -- AI 层级原文：名词短语｜全国人民代表大会和地方各级人民代表大会
    | NOUN
      | PROPN "全国人民代表大会" =>
          use_term powerOrgans.npcTerm =>
            model_word npcOrgans : OrgRef := powerOrgans.npc =>
              { explanation := "「全国人民代表大会」复用第二条第二款的具名机关身份。"
                value := .term npcOrgans
                scopeFacets := [⟨"机关身份", "不复核某一届的组成或现实履职记录。"⟩] }
      | CCONJ "和" []
      -- AI 层级原文：名词短语｜地方各级人民代表大会
      | NOUN .conj
        -- AI 层级原文：名词短语·修饰｜地方各级
        | NOUN .adjunction
          | NOUN "地方" =>
              use_term powerOrgans.localLevelTerm =>
                model_word representativeLocalLevel : ObjectId := powerOrgans.localLevel =>
                  { explanation := "复用第二条的地方层级。", value := .term representativeLocalLevel }
          -- AI 层级原文：名词短语｜各级
          | NOUN
            | DET "各" =>
                model_word representativeLevelQuantifier : CnLaw.LegalModel.ScopeQuantifier :=
                  powerOrgans.levelQuantifier =>
                    { explanation := "复用第二条的逐级量化；不列举具体层级。"
                      value := .term representativeLevelQuantifier }
            | NOUN "级" =>
                model_word representativeLevelScope :
                  (ObjectId × CnLaw.LegalModel.ScopeQuantifier) := powerOrgans.localLevels =>
                  { explanation := "「级」承接本短语的层级范围，不另设层级名单。"
                    value := .term representativeLevelScope }
          , { description := "复用第二条的地方各级范围，不在本款枚举人大层级。"
              formalization := fun node => use_term powerOrgans.localLevelsTerm =>
                model_phrase representativeLocalLevels :
                  (ObjectId × CnLaw.LegalModel.ScopeQuantifier) :=
                  representativeOrigin.representativeLevelScope => node }
        | NOUN "人民代表大会" =>
            model_word representativeLocalCongress : OrgRef := powerOrgans.localCongress =>
              { explanation := "中心词实指由本短语所限定的机关类别，不是任一具名机关。"
                value := .term representativeLocalCongress }
        , { description := "复用第二条已限定的地方各级人民代表大会类别，不另枚举层级。"
            formalization := fun node => use_term powerOrgans.localCongressTerm =>
              model_phrase root_field localCongress : OrgRef := representativeOrigin.representativeLocalCongress => node }
      , { description := "全国人民代表大会和地方各级人民代表大会共同作主语，后面的三项谓语均由二者承担。"
          formalization := fun node =>
            model_phrase representativeOrgans : (List OrgRef) :=
              [representativeOrigin.npcOrgans, representativeOrigin.localCongress] => node }
    -- AI 层级原文：动词短语｜都由民主选举产生，对人民负责，受人民监督
    | VERB
      | ADV "都" =>
          model_word root_field quantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "「都」把后面的产生、负责和监督关系一并覆盖到两类人民代表大会。"
              value := .term quantifier
              scopeFacets := [⟨"量化范围", "覆盖本款列出的两类机关，不把某一类的属性误读为另一类的属性。"⟩] }
      -- AI 层级原文：动词短语｜由民主选举产生
      | VERB
        | ADP "由" =>
            model_word formationBy : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              PropertyAttribution.mk =>
              { explanation := "民主选举是产生的方式，不是负责或监督的对象。", value := .term formationBy }
        | NOUN "民主选举" export_term democraticElectionTerm =>
            model_word root_field election : ObjectId :=
              ⟨"cn.constitution.art3.democraticElection"⟩ =>
                { explanation := "「民主选举」是本款产生人民代表大会的方式；本款不区分直接选举与间接选举。"
                  value := .term election
                  scopeFacets := [⟨"方式范围", "具体选民、候选人和选举程序另依选举法律及事实核对，不由本款直接证明。"⟩] }
        | VERB "产生" =>
            model_word elected : ObjectId := ⟨"cn.constitution.art3.formedByDemocraticElection"⟩ =>
              { explanation := "把人大作为产生的机关、民主选举作为产生方式。", value := .term elected }
      | PUNCT "，" []
      -- AI 层级原文：动词短语｜对人民负责
      | VERB .conj
        | ADP "对" =>
            model_word accountableTowards : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              PropertyAttribution.mk =>
              { explanation := "人民是负责所指向的对象。", value := .term accountableTowards }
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
      | PUNCT "，" []
      -- AI 层级原文：动词短语｜受人民监督
      | VERB .conj
        | AUX "受" =>
            model_word supervisedThrough : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              PropertyAttribution.mk =>
              { explanation := "人民是监督方，人大这一侧是受监督方。", value := .term supervisedThrough }
        | NOUN "人民" =>
            use_term popularSovereignty.peopleTerm =>
              model_word supervisingPeople : ObjectId := representativeOrigin.people =>
                { explanation := "这里的「人民」仍指前一谓语所及的人民，是本分句监督的主体。"
                  value := .term supervisingPeople }
        | VERB "监督" =>
            model_word root_field supervision : ObjectId :=
              ⟨"cn.constitution.art3.supervisedByPeople"⟩ =>
                { explanation := "「受人民监督」表示人民代表大会处于人民监督之下的宪法关系。"
                  value := .term supervision
                  scopeFacets := [⟨"关系范围", "「监督」不等于具体罢免或诉讼程序；本款也未限定唯一监督渠道。"⟩] }
      , { description := "「都」把三项关系分别施加于两类人民代表大会；三项各取自己的关系和对象。"
          formalization := fun node =>
            model_phrase representativeRelations :
              (List (CnLaw.Objects.ObjectRelation Bool (OrgRef ⊕ ObjectId) ObjectId)) :=
              (if representativeOrigin.quantifier == .universal then
                representativeOrigin.representativeOrgans.flatMap fun organ =>
                  [representativeOrigin.formationBy representativeOrigin.election representativeOrigin.elected,
                   representativeOrigin.accountableTowards representativeOrigin.people representativeOrigin.accountability,
                   representativeOrigin.supervisedThrough representativeOrigin.supervisingPeople representativeOrigin.supervision].map
                    fun link =>
                      ⟨fun isOrgan => if isOrgan then .inl organ else .inr link.subject, link.property⟩
               else []) => node }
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
          [pronounResponsibleAtNode, pronounSupervisedAtNode]
          (some allOrgansAtNode) [formationByAtNode, responsibilityTowardsAtNode, oversightThroughAtNode])
    | NOUN
      | NOUN "国家行政机关" =>
          model_word administration : OrgType := stateAdministrativeType
            at_slot ⟨`administration, .nominal⟩ =>
            { explanation := "国家行政机关属于本款列明的机关类别；不在此认定个案中的行政权限。", value := .term administration }
      | PUNCT "、"
      | ([node_version retained_from .enacted1982 through .amended2004 absent,
          node_version retained_from .amended2018 =>
            (| NOUN
              | NOUN "监察机关" =>
                  model_word supervisionCommission : OrgType := supervisionType
                    at_slot ⟨`supervisionCommission, .nominal⟩ =>
                    { explanation := "监察机关自 2018 年在本款的并列主语中出现；不把这一关系倒推到旧版。", value := .term supervisionCommission }
              | PUNCT "、")])
      | NOUN "审判机关" =>
          model_word court : OrgType := peopleCourtType
            at_slot ⟨`court, .nominal⟩ =>
            { explanation := "审判机关是本款列名的机关类别，不等于某一个具名人民法院。", value := .term court }
      | PUNCT "、"
      | NOUN "检察机关" =>
          model_word procuratorate : OrgType := peopleProcuratorateType
            at_slot ⟨`procuratorate, .nominal⟩ =>
            { explanation := "检察机关是本款列名的机关类别，不表示具体案件的管辖权。", value := .term procuratorate }
    -- AI 层级原文：动词短语｜都由人民代表大会产生，对它负责，受它监督
    | VERB
      | ADV "都" =>
          model_word allOrgans : ScopeQuantifier := .universal
            at_slot ⟨`allOrgans, .coordination⟩ =>
              { explanation := "「都」使三项关系分别适用于这一版列出的每类机关。"
                value := .term allOrgans }
      | VERB
        | ADP "由" =>
            model_word formationBy : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              PropertyAttribution.mk at_slot ⟨`formationBy, .predicate⟩ =>
                { explanation := "由人民代表大会产生，不把原文增读为本级人大。", value := .term formationBy }
        | NOUN "人民代表大会" =>
            model_word congressCategory : ObjectId := ⟨"cn.constitution.art3.peopleCongress"⟩
              at_slot ⟨`congressCategory, .predicate⟩ =>
              { explanation := "三项关系共同指向人民代表大会；本款文字未加「本级」。", value := .term congressCategory }
        | VERB "产生" =>
            model_word formation : ObjectId := ⟨"cn.constitution.art3.formedByCongress"⟩
              at_slot ⟨`formation, .predicate⟩ =>
              { explanation := "表示列名机关由人民代表大会产生，不等同具体任免程序。", value := .term formation }
      | PUNCT "，" []
      | VERB .conj
        | ADP "对" =>
            model_word responsibilityTowards : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              PropertyAttribution.mk at_slot ⟨`responsibilityTowards, .predicate⟩ =>
                { explanation := "所负责的对象是同句回指的人大。", value := .term responsibilityTowards }
        | PRON "它" =>
            model_word pronounResponsible : ObjectId := stateOrganAccountability.congressCategory
              at_slot ⟨`pronounResponsible, .predicate⟩ =>
              { explanation := "这个「它」回指前面同句的人民代表大会，是负责的对象。", value := .term pronounResponsible }
        | VERB "负责" =>
            model_word accountability : ObjectId := ⟨"cn.constitution.art3.accountableToCongress"⟩
              at_slot ⟨`accountability, .predicate⟩ =>
              { explanation := "表示列名机关对人民代表大会负责，具体追责程序不由本款单独决定。", value := .term accountability }
      | PUNCT "，" []
      | VERB .conj
        | AUX "受" =>
            model_word oversightThrough : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              PropertyAttribution.mk at_slot ⟨`oversightThrough, .predicate⟩ =>
                { explanation := "所列机关受监督，人大是监督方。", value := .term oversightThrough }
        | PRON "它" =>
            model_word pronounSupervised : ObjectId := stateOrganAccountability.congressCategory
              at_slot ⟨`pronounSupervised, .predicate⟩ =>
              { explanation := "这个「它」仍回指同一个人民代表大会，是监督的主体。", value := .term pronounSupervised }
        | VERB "监督" =>
            model_word supervision : ObjectId := ⟨"cn.constitution.art3.supervisedByCongress"⟩
              at_slot ⟨`supervision, .predicate⟩ =>
              { explanation := "表示列名机关受人民代表大会监督，不据此认定监督的具体方式。", value := .term supervision }
    | PUNCT "。"

  -- AI 层级原文：句子｜中央和地方的国家机构职权的划分，遵循在中央的统一领导下，充分发挥地方的主动性、积极性的原则。
  | S centralLocalDivision source 3 "4"
    -- AI 层级原文：名词短语｜中央和地方的国家机构职权的划分
    | NOUN
      -- AI 层级原文：名词短语·修饰｜中央和地方的国家机构职权的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜中央和地方的国家机构职权
        | NOUN
          -- AI 层级原文：名词短语｜中央和地方的国家机构
          | NOUN
            -- AI 层级原文：名词短语·修饰｜中央和地方的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜中央和地方
              | NOUN
                | NOUN "中央" =>
                    model_word centralTier : ObjectId := ⟨"cn.constitution.art3.centralTier"⟩ =>
                      { explanation := "中央是职权划分的一端，不是某个具名中央机关。"
                        value := .term centralTier }
                | CCONJ "和" []
                | NOUN "地方" .conj =>
                    use_term powerOrgans.localLevelTerm =>
                      model_word localTier : ObjectId := powerOrgans.localLevel =>
                        { explanation := "复用第二条的地方层级；这里作为职权划分与中央相对的一端。"
                          value := .term localTier }
              | PART "的" []
            | NOUN "国家机构" =>
                use_term democraticCentralism.stateOrganTerm =>
                  model_word organsInDivision : ObjectId := democraticCentralism.organs =>
                    { explanation := "沿用第一款的国家机构类别；上层分别限定中央与地方。"
                      value := .term organsInDivision }
            , { description := "「中央和地方」共同限定「国家机构」，是职权划分所涉的两端，而非两个割裂的句子。"
                formalization := fun node =>
                  model_phrase root_field centralLocalOrgans : ObjectId :=
                    ⟨"cn.constitution.art3.centralAndLocalStateOrgans"⟩ => node }
          | NOUN "职权" =>
              model_word competence : ObjectId := ⟨"cn.constitution.art3.institutionalCompetence"⟩ =>
                { explanation := "被划分的是这些机关的职权，不是机关身份或行政区域。"
                  value := .term competence }
        | PART "的" []
      | NOUN "划分" =>
          model_word root_field division : ObjectId :=
            ⟨"cn.constitution.art3.divisionOfFunctionsAndPowers"⟩ =>
              { explanation := "「职权划分」是本款所规范的对象，不等于已经完成或认可某一具体权限配置。"
                value := .term division
                scopeFacets := [⟨"对象范围", "本款只提出划分原则；具体职权须从有效法源及组织形式核对。"⟩] }
      , { description := "本句被规范的对象是中央和地方国家机构的职权划分。",
          syntaxRef := some `divisionTopic }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜遵循在中央的统一领导下，充分发挥地方的主动性、积极性的原则
    | VERB
      | VERB "遵循" =>
          model_word compliance : ObjectId := ⟨"cn.constitution.art3.governedByPrinciple"⟩ =>
            { explanation := "连接职权划分及其遵循的原则，不是具体职权的授予。"
              value := .term compliance }
      -- AI 层级原文：名词短语｜在中央的统一领导下，充分发挥地方的主动性、积极性的原则
      | NOUN
        -- AI 层级原文：名词短语·修饰｜在中央的统一领导下，充分发挥地方的主动性、积极性的
        | NOUN .adjunction
          -- AI 层级原文：动词短语｜在中央的统一领导下，充分发挥地方的主动性、积极性
          | VERB
            -- AI 层级原文：介词短语·修饰｜在中央的统一领导下
            | ADP .adjunction
              | ADP "在" []
                , { explanation := "与「下」成对，引出后面行为所处的领导背景。" }
              -- AI 层级原文：名词短语｜中央的统一领导
              | NOUN
                -- AI 层级原文：名词短语·修饰｜中央的
                | NOUN .adjunction
                  | NOUN "中央" =>
                      model_word leadingTier : ObjectId := centralLocalDivision.centralTier =>
                        { explanation := "复用本句的中央一端，是领导关系的主体。"
                          value := .term leadingTier }
                  | PART "的" []
                | NOUN "统一领导" =>
                    model_word root_field centralLeadership : ObjectId :=
                      ⟨"cn.constitution.art3.centralUnifiedLeadership"⟩ =>
                        { explanation := "领导关系由同层的「中央的」限定；不等于对具体行为授权。"
                          value := .term centralLeadership }
                , { description := "「中央的统一领导」是「在……下」所引出的领导体制限定。" }
              | ADP "下" []
                , { explanation := "与「在」成对，闭合统摄「充分发挥」的领导背景。" }
              , { description := "默认直接限定「充分发挥」；不是独立的授权依据。"
                  syntaxCandidates := [{
                    key := some `divisionBackground
                    fromTargets := [`localExercisePhrase]
                    target := `divisionTopic
                    reason := "逗号容许读成划分的总体背景；语序与中国政府网英译更支持限定「充分发挥」。" }] }
            | PUNCT "，"
            -- AI 层级原文：动词短语｜充分发挥地方的主动性、积极性
            | VERB
              | ADV "充分" =>
                  model_word extent : ObjectId := ⟨"cn.constitution.art3.fullExercise"⟩ =>
                    { explanation := "定性限定「发挥」的程度，不规定任何数值门槛。"
                      value := .term extent }
              | VERB "发挥" =>
                  model_word root_field localExercise : ObjectId :=
                    ⟨"cn.constitution.art3.givePlayToLocalInitiative"⟩ =>
                      { explanation := "发挥地方主动性、积极性，不在此设立具体权力。", value := .term localExercise }
              -- AI 层级原文：名词短语｜地方的主动性、积极性
              | NOUN
                -- AI 层级原文：名词短语·修饰｜地方的
                | NOUN .adjunction
                  | NOUN "地方" =>
                      model_word localActor : ObjectId := centralLocalDivision.localTier =>
                        { explanation := "复用本句的地方一端；主动性与积极性同属地方。"
                          value := .term localActor }
                  | PART "的" []
                -- AI 层级原文：名词短语｜主动性、积极性
                | NOUN
                  | NOUN "主动性" =>
                      model_word root_field localInitiative : ObjectId :=
                        ⟨"cn.constitution.art3.localInitiative"⟩ =>
                          { explanation := "「主动性」是要求在中央统一领导下充分发挥的地方面向。"
                            value := .term localInitiative
                            scopeFacets := [⟨"关系范围", "主动性不是脱离中央统一领导或法律的自主权。"⟩] }
                  | PUNCT "、" []
                  | NOUN "积极性" .conj =>
                      model_word root_field localEnthusiasm : ObjectId :=
                        ⟨"cn.constitution.art3.localEnthusiasm"⟩ =>
                          { explanation := "「积极性」与「主动性」并列，是同一原则下并列要求充分发挥的另一个面向。"
                            value := .term localEnthusiasm
                            scopeFacets := [⟨"关系范围", "不把两个并列词读成互相替代，也不当成具体职权清单。"⟩] }
              , { description := "「充分」限定「发挥」；这一活动也是外层领导状语的修饰对象。"
                  syntaxRef := some `localExercisePhrase
                  formalization := fun node =>
                    model_phrase exerciseExtent : (PropertyAttribution ObjectId ObjectId) :=
                      ⟨centralLocalDivision.localExercise, centralLocalDivision.extent⟩ => node }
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
      , { description := "职权划分遵循原文明示的一项复合原则。"
          formalization := fun node =>
            model_phrase allocationRule :
              (CnLaw.Objects.ObjectRelation Bool (ObjectId ⊕ ObjectId) ObjectId) :=
              ⟨(fun isDivision => if isDivision then .inl centralLocalDivision.division
                else .inr centralLocalDivision.divisionPrinciple), centralLocalDivision.compliance⟩ => node }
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
    (representativeOrigin.representativeRelations.map (·.property)).eraseDups.filterMap fun mode =>
      if mode == representativeOrigin.elected then some .democraticallyElected
      else if mode == representativeOrigin.accountability then some .accountableToPeople
      else if mode == representativeOrigin.supervision then some .supervisedByPeople
      else none⟩

@[legal_model] def representativeOrganRelationsMapping : EnumerationMapping representativeOrganRelations :=
  { entries := [("全国人民代表大会和地方各级人民代表大会都由民主选举产生，对人民负责，受人民监督",
    [.democraticallyElected,.accountableToPeople,.supervisedByPeople])] }

@[norm_projection] def representativeOrganRelationsProjection : EnumerationProjection representativeOrganRelations :=
  { relation := .procedure,actor := "全国人民代表大会和地方各级人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := fun text => representativeOrganRelationsMapping.decode ("全国人民代表大会和地方各级人民代表大会都" ++ text) }

@[legal_model] def representativeOrganActors : LegalModel (List OrgRef) :=
  ⟨representativeOrganRelations.reading,representativeOrigin.representativeOrgans⟩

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

end CnLaw.Semantics.Constitution.StateInstitutions
