import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Kernel.LegalModel.EditionBindings
import CnLaw.Kernel.LegalModel.StructuredProjection
import CnLaw.Kernel.LegalModel.TemporalQuery
import CnLaw.Kernel.Norm
import CnLaw.Kernel.LegalModel.NormProjection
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
            model_phrase normEffect : SimpleNormEffect := ⟨.purpose⟩ =>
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
            model_phrase normEffect : RelationalNormEffect := ⟨.procedure, some representativeOrigin.quantifier⟩ =>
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
          (some fun tree => (allOrgansAtNode tree).map (·.bind (·.distribution)))
          [formationByAtNode, responsibilityTowardsAtNode, oversightThroughAtNode])
    | NOUN
      | NOUN "国家行政机关" =>
          model_word administration : OrgType := stateAdministrativeType
            at_slot ⟨`administration, .coordination⟩ =>
            { explanation := "国家行政机关属于本款列明的机关类别；不在此认定个案中的行政权限。", value := .term administration }
      | PUNCT "、"
      | ([node_version retained_from .enacted1982 through .amended2004 absent,
          node_version retained_from .amended2018 =>
            (ClauseTree.withDependency
              (ClauseTree.writtenTokenUsing .NOUN "监察机关" (fun spelling =>
                model_word supervisionCommission : OrgType := supervisionType
                  at_slot ⟨`supervisionCommission, .coordination⟩ =>
                  { explanation := spelling ++ "自 2018 年在本款的并列主语中出现；不把这一关系倒推到旧版。", value := .term supervisionCommission }))
              .conj)])
      | ([node_version retained_from .enacted1982 through .amended2004 absent,
          node_version retained_from .amended2018 => (ClauseTree.writtenToken .PUNCT "、")])
      | NOUN "审判机关" .conj =>
          model_word court : OrgType := peopleCourtType
            at_slot ⟨`court, .coordination⟩ =>
            { explanation := "审判机关是本款列名的机关类别，不等于某一个具名人民法院。", value := .term court }
      | PUNCT "、"
      | NOUN "检察机关" .conj =>
          model_word procuratorate : OrgType := peopleProcuratorateType
            at_slot ⟨`procuratorate, .coordination⟩ =>
            { explanation := "检察机关是本款列名的机关类别，不表示具体案件的管辖权。", value := .term procuratorate }
    -- AI 层级原文：动词短语｜都由人民代表大会产生，对它负责，受它监督
    | VERB
      | ADV "都" =>
          model_word allOrgans : RelationalNormEffect := ⟨.procedure, some .universal⟩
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
                , { description := "「中央的统一领导」是「在……下」所引出的领导体制限定。"
                    formalization := fun node =>
                      model_phrase leadership : (PropertyAttribution ObjectId ObjectId) :=
                        ⟨leadingTier, centralLeadership⟩ => node }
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
                , { description := "地方的主动性和积极性共同作为发挥的对象。"
                    formalization := fun node =>
                      model_phrase localQualities : (PropertyCoordination ObjectId ObjectId) :=
                        ⟨localActor, localInitiative, localEnthusiasm⟩ => node }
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
            model_phrase normEffect : RelationalNormEffect := ⟨.purpose, none⟩ =>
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

@[legal_model, legal_non_action] inductive StatePrinciple where
  | democraticCentralism
  | centralUnifiedLeadership | localInitiative | localEnthusiasm
  deriving DecidableEq

@[legal_model] def democraticCentralismPrinciple : LegalModel (List StatePrinciple) :=
  let selected := democraticCentralismHistory.ruleAt ⟨.amended2018, by decide⟩
  let link := democraticCentralism.principleRelation
  let fields := selected.expected
  let principles :=
    if democraticCentralism.normEffect.kind == .purpose &&
        link.participants true == .inl fields.organs &&
        link.participants false == .inr fields.principle &&
        link.property == fields.implementation &&
        fields.principle.key == "cn.constitution.democraticCentralism" then
      [StatePrinciple.democraticCentralism]
    else []
  ⟨{ selected.reading with methods := [.literal], conclusion := "国家机构实行民主集中制原则。"
                           scopeNote := "原则本身不推出具体表决或机构授权程序。" }, principles⟩

@[legal_model] def democraticCentralismMapping : EnumerationMapping democraticCentralismPrinciple :=
  { entries := [(String.join (democraticCentralism.components.dropLast.map (·.text)),
      [.democraticCentralism])]
    termsPresent := by simp; decide }

@[norm_projection] def democraticCentralismProjection : EnumerationProjection democraticCentralismPrinciple :=
  { relation := .purpose,actor := "中华人民共和国的国家机构",prerequisites := []
    decode := fun text => democraticCentralismMapping.decode ("中华人民共和国的国家机构" ++ text) }

@[legal_model, legal_non_action] inductive RepresentativeOrganRelation where
  | democraticallyElected | accountableToPeople | supervisedByPeople
  | formedByCongress | accountableToCongress | supervisedByCongress
  deriving DecidableEq

@[legal_model] def representativeOrganRelations : LegalModel (List RepresentativeOrganRelation) :=
  ⟨{ source := (representativeOriginHistory.ruleAt ⟨.amended2018, by decide⟩).reading.source
     methods := [.literal],conclusion := "各级人大由民主选举产生，并对人民负责、受人民监督。"
     scopeNote := "产生、负责和监督是三种关系；具体选举程序及监督方式另依法核验。" },
    (representativeOrigin.representativeRelations.map (·.property)).eraseDups.filterMap fun mode =>
      if mode == representativeOrigin.elected then some .democraticallyElected
      else if mode == representativeOrigin.accountability then some .accountableToPeople
      else if mode == representativeOrigin.supervision then some .supervisedByPeople
      else none⟩

@[legal_model] def representativeOrganRelationsMapping : EnumerationMapping representativeOrganRelations :=
  { entries := [(String.join (representativeOrigin.components.dropLast.map (·.text)),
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
  let selected := centralLocalDivisionHistory.ruleAt ⟨.amended2018, by decide⟩
  let fields := selected.expected
  let rule := centralLocalDivision.allocationRule
  let leadership := centralLocalDivision.leadership
  let localPair := centralLocalDivision.localQualities
  let scope := centralLocalDivision.leadershipScope
  let principles :=
    if centralLocalDivision.normEffect.kind == .purpose &&
        rule.participants true == .inl fields.division &&
        rule.participants false == .inr fields.divisionPrinciple &&
        rule.property == centralLocalDivision.compliance &&
        leadership.subject == centralLocalDivision.centralTier &&
        leadership.property == fields.centralLeadership &&
        scope.subject == fields.localExercise && scope.property == leadership.property &&
        localPair.subject == centralLocalDivision.localTier &&
        localPair.previous == fields.localInitiative && localPair.next == fields.localEnthusiasm then
      [leadership.property, localPair.previous, localPair.next].filterMap fun property =>
        match property.key with
        | "cn.constitution.art3.centralUnifiedLeadership" => some StatePrinciple.centralUnifiedLeadership
        | "cn.constitution.art3.localInitiative" => some .localInitiative
        | "cn.constitution.art3.localEnthusiasm" => some .localEnthusiasm
        | _ => none
    else []
  ⟨{ selected.reading with methods := [.literal], conclusion := "在中央统一领导下发挥地方主动性、积极性。"
                           scopeNote := "划分原则不自动推出特定机关的权限；各项权限另依法源。" }, principles⟩

@[legal_model] def centralLocalDivisionPrinciplesMapping : EnumerationMapping centralLocalDivisionPrinciples :=
  { entries := [(String.join (centralLocalDivision.components.dropLast.map (·.text)),
      [.centralUnifiedLeadership,.localInitiative,.localEnthusiasm])]
    termsPresent := by simp; decide }

@[norm_projection] def centralLocalDivisionPrinciplesProjection : EnumerationProjection centralLocalDivisionPrinciples :=
  { relation := .purpose,actor := "中央和地方的国家机构",prerequisites := []
    decode := fun text => do
      let clause ← text.dropPrefix? "职权的划分"
      centralLocalDivisionPrinciplesMapping.decode ("中央和地方的国家机构职权的划分，" ++ clause.toString) }

attribute [deprecated "Legacy Norm list. Read the relevant temporal organization property instead." (since := "2026-12-16")]
  StatePrinciple democraticCentralismPrinciple democraticCentralismMapping democraticCentralismProjection
  centralLocalDivisionPrinciples centralLocalDivisionPrinciplesMapping centralLocalDivisionPrinciplesProjection

end CnLaw.Semantics.Constitution.StateInstitutions

/- CNLAW-EMBEDDED-TESTS
import CnLawNormVerify.ConstitutionOrganization
import CnLawNational.N.Constitution.S001
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»

/-! Verify Article 3's six registered editions, the 2018 addition of the
supervision commission, the shared-subject syntax and the typed values used by
the syntax tree. This checks the entry and its generated projections, not the
validity of the constitutional text or any concrete exercise of power. -/
namespace CnLaw.ConstitutionArticle3Checks

open CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateInstitutions
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans

private def firstQuotation := "中华人民共和国的国家机构实行民主集中制的原则。"
private def secondQuotation :=
  "全国人民代表大会和地方各级人民代表大会都由民主选举产生，对人民负责，受人民监督。"
private def oldThirdQuotation :=
  "国家行政机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"
private def currentThirdQuotation :=
  "国家行政机关、监察机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"
private def fourthQuotation :=
  "中央和地方的国家机构职权的划分，遵循在中央的统一领导下，充分发挥地方的主动性、积极性的原则。"

private def editions :=
  ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14", "2018-03-11"]

private def rows := article3.reviewProjection.sentences

private def quotationsFor (edition : String) : List String :=
  [firstQuotation, secondQuotation,
    if edition == "2018-03-11" then currentThirdQuotation else oldThirdQuotation,
    fourthQuotation]

#guard rows.length == 24
#guard editions.all fun edition =>
  ((rows.filter (·.source.provision.edition == edition)).map (·.source.quotation)) ==
    quotationsFor edition
#guard rows.all fun row => String.join row.tree.tokens == row.source.quotation
#guard (rows.map fun row => row.source.provision.paragraph) ==
  (editions.flatMap fun _ => ["1", "2", "3", "4"])
#guard (rows.filter (·.source.provision.paragraph == "3")).all fun row =>
  row.source.quotation ==
    (if row.source.provision.edition == "2018-03-11" then currentThirdQuotation else oldThirdQuotation)
#guard (rows.filter (·.source.quotation == currentThirdQuotation)).all fun row =>
  row.source.provision.edition == "2018-03-11" && row.tree.tokens.contains "监察机关"
#guard (rows.filter (·.source.quotation == oldThirdQuotation)).all fun row =>
  row.source.provision.edition != "2018-03-11" && !(row.tree.tokens.contains "监察机关")

private def spansOf (row : SentenceProjection) (text : String) :=
  row.tree.constituentSpans.filter fun part =>
    ((row.source.quotation.drop part.span.1).take (part.span.2 - part.span.1)).toString == text

private def siblings (row : SentenceProjection) (a b : String) : Bool :=
  (spansOf row a).any fun left => left.parent.isSome &&
    (spansOf row b).any (fun right => left.parent == right.parent)

private def secondRows := rows.filter (·.source.quotation == secondQuotation)

#guard (secondRows.filter (·.source.provision.edition == "2018-03-11")).map (·.source) ==
  [representativeOrganRelations.reading.source]
#guard representativeOrganActors.reading.source == representativeOrganRelations.reading.source

-- The two organ names share the same subject and the three consequence phrases
-- are coordinated predications, not three separate subjects.
#guard secondRows.all fun row =>
  siblings row "全国人民代表大会" "地方各级人民代表大会" &&
  siblings row "由民主选举产生" "对人民负责" &&
  siblings row "由民主选举产生" "受人民监督" &&
  siblings row "对人民负责" "受人民监督" &&
  !siblings row "对人民负责" "产生"

private def markerCount (row : SentenceProjection) (group marker : String) (count : Nat) : Bool :=
  (spansOf row group).any fun whole =>
    whole.phrase && ((spansOf row marker).filter (fun leaf =>
      !leaf.phrase && leaf.parent == some whole.id)).length == count

#guard secondRows.all fun row =>
  markerCount row "都由民主选举产生，对人民负责，受人民监督" "，" 2
#guard (rows.filter (·.source.provision.paragraph == "3")).all fun row =>
  markerCount row "都由人民代表大会产生，对它负责，受它监督" "，" 2

-- A punctuation mark must not turn the 2018 insertion into one noun with
-- a trailing separator. Check direct siblings, their order and their roles.
private def coordinationAt (t : Tree) (path : ChildPath) (parts : List String)
    (conjuncts : List Nat) : Bool :=
  (t.atPath? path).any fun group =>
    group.children.map (String.join ∘ Tree.tokens) == parts &&
    group.children.zipIdx.all fun (child, i) =>
      (child.value.cat.dependency == some .conj) == conjuncts.contains i

#guard rows.all fun row =>
  let t := row.tree
  match row.source.provision.paragraph with
  | "2" =>
    coordinationAt t [0] ["全国人民代表大会", "和", "地方各级人民代表大会"] [2] &&
    coordinationAt t [1] ["都", "由民主选举产生", "，", "对人民负责", "，", "受人民监督"] [3, 5]
  | "3" =>
    coordinationAt t [1] ["都", "由人民代表大会产生", "，", "对它负责", "，", "受它监督"] [3, 5] &&
    if row.source.provision.edition == "2018-03-11" then
      coordinationAt t [0] ["国家行政机关", "、", "监察机关", "、", "审判机关", "、", "检察机关"] [2, 4, 6]
    else coordinationAt t [0] ["国家行政机关", "、", "审判机关", "、", "检察机关"] [2, 4]
  | "4" =>
    coordinationAt t [0, 0, 0, 0, 0, 0] ["中央", "和", "地方"] [2] &&
    coordinationAt t [2, 1, 0, 0, 2, 2, 1] ["主动性", "、", "积极性"] [2]
  | _ => true

private def fourthRows := rows.filter (·.source.quotation == fourthQuotation)

-- The leadership phrase attaches to the exercise, not directly to the
-- principle noun or to each object. The broader allocation reading is visible
-- only as a syntax candidate and supplies no separate authority.
#guard fourthRows.length == 6
#guard fourthRows.all fun row =>
  markerCount row "在中央的统一领导下" "在" 1 &&
  markerCount row "在中央的统一领导下" "下" 1 &&
  markerCount row "主动性、积极性" "、" 1 &&
  siblings row "在中央的统一领导下" "充分发挥地方的主动性、积极性" &&
  !siblings row "在中央的统一领导下" "原则" &&
  siblings row "在中央的统一领导下，充分发挥地方的主动性、积极性的" "原则" &&
  siblings row "地方的" "主动性、积极性" &&
  !siblings row "地方的主动性、积极性" "在中央的统一领导下" &&
  row.tree.subtrees.any fun part =>
    part.value.cat.review.any fun review =>
      review.scope.any fun entry => entry.1 == "句法候选（非默认）"

example : centralLocalDivision.leadershipScope =
  (⟨centralLocalDivision.localExercise, centralLocalDivision.centralLeadership⟩ :
    CnLaw.Objects.PropertyAttribution CnLaw.Objects.ObjectId CnLaw.Objects.ObjectId) := rfl
example : centralLocalDivision.leadershipScope ≠
  (⟨centralLocalDivision.division, centralLocalDivision.centralLeadership⟩ :
    CnLaw.Objects.PropertyAttribution CnLaw.Objects.ObjectId CnLaw.Objects.ObjectId) := by
  intro equal
  have target := congrArg CnLaw.Objects.PropertyAttribution.subject equal
  exact (by decide : centralLocalDivision.localExercise ≠ centralLocalDivision.division) target

#guard democraticCentralism.model.expected.subject == stateNature.subject
#guard democraticCentralism.model.expected.organs ==
  (⟨"cn.constitution.art3.stateOrgans"⟩ : CnLaw.Objects.ObjectId)
#guard democraticCentralism.model.expected.implementation ==
  (⟨"cn.constitution.art3.implementDemocraticCentralism"⟩ : CnLaw.Objects.ObjectId)
#guard democraticCentralism.model.expected.principle ==
  (⟨"cn.constitution.democraticCentralism"⟩ : CnLaw.Objects.ObjectId)

private def firstRows := rows.filter (·.source.quotation == firstQuotation)
#guard firstRows.all fun row =>
  siblings row "中华人民共和国的国家机构" "实行民主集中制的原则" &&
  siblings row "中华人民共和国的" "国家机构" &&
  siblings row "民主集中制的" "原则"

#guard democraticCentralism.principleRelation.participants true == .inl democraticCentralism.organs
#guard democraticCentralism.principleRelation.participants false == .inr democraticCentralism.principle
#guard democraticCentralism.principleRelation.property == democraticCentralism.implementation

#guard representativeOrigin.model.expected.quantifier == .universal
#guard representativeOrigin.representativeOrgans == powerOrgans.organs
#guard representativeOrigin.representativeOrgans ==
  [.organization npcOrgId, .organizationType localCongressType]
#guard representativeOrigin.model.expected.people == popularSovereignty.holder
#guard representativeOrigin.model.expected.election ==
  (⟨"cn.constitution.art3.democraticElection"⟩ : CnLaw.Objects.ObjectId)
#guard representativeOrigin.model.expected.accountability ==
  (⟨"cn.constitution.art3.accountableToPeople"⟩ : CnLaw.Objects.ObjectId)
#guard representativeOrigin.model.expected.supervision ==
  (⟨"cn.constitution.art3.supervisedByPeople"⟩ : CnLaw.Objects.ObjectId)

#guard representativeOrigin.supervisingPeople == representativeOrigin.people

private abbrev ThirdRoleReader :=
  ClauseTree CnLaw.LegalModel.ReviewTypeBinding →
    Option (Option (CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId →
      CnLaw.Objects.PropertyAttribution CnLaw.Objects.ObjectId CnLaw.Objects.ObjectId))

private def article3RoleReaders : List ThirdRoleReader :=
  [stateOrganAccountability.formationByAtNode, stateOrganAccountability.responsibilityTowardsAtNode,
    stateOrganAccountability.oversightThroughAtNode]

-- Same-valued role functions are observationally interchangeable. Verify
-- which readers the compiled source actually passes, then their availability.
open Lean in
run_cmd do
  let some actual := (← getConstInfo ``stateOrganAccountability.retainedSource).value?
    | throwError "Missing retained source"
  let some expected := (← getConstInfo ``article3RoleReaders).value?
    | throwError "Missing role control"
  let names := fun (expr : Lean.Expr) => Id.run do
    let mut rest := expr
    let mut result := []
    for _ in [:3] do
      unless rest.isAppOf ``List.cons do return none
      let some name := rest.getAppArgs[1]!.constName? | return none
      result := name :: result
      rest := rest.getAppArgs[2]!
    return if rest.isAppOf ``List.nil then some result else none
  unless actual.isAppOf ``CnLaw.Syntax.RetainedSource.binaryRelations &&
      (names expected).isSome && names actual.getAppArgs.back! == names expected do
    throwError "Article 3(3) needs the distinct role readers in predicate order"

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018].all fun edition =>
  (stateOrganAccountability.retainedSyntax edition).join.any fun tree =>
    article3RoleReaders.all fun read => (read tree).join.isSome

private def withThirdQuantifier (q : Option CnLaw.LegalModel.ScopeQuantifier)
    (roles : List ThirdRoleReader := article3RoleReaders) :=
  match (stateOrganAccountability.retainedSyntax .amended2018).join with
  | none => none
  | some tree =>
    let source := RetainedSource.binaryRelations
      (fun (edition : CnLaw.Semantics.Constitution.Edition) =>
        (stateOrganAccountability.readingAt edition).map (fun (r : CnLaw.LegalModel.ConceptReading) => r.source))
      "测试" "只替换量词，保持机关类别、端点和谓词不变。"
      [stateOrganAccountability.administrationAtNode, stateOrganAccountability.supervisionCommissionAtNode,
        stateOrganAccountability.courtAtNode, stateOrganAccountability.procuratorateAtNode]
      stateOrganAccountability.congressCategoryAtNode
      [stateOrganAccountability.formationAtNode, stateOrganAccountability.accountabilityAtNode,
        stateOrganAccountability.supervisionAtNode]
      [stateOrganAccountability.pronounResponsibleAtNode, stateOrganAccountability.pronounSupervisedAtNode]
      (some (fun _ => some q)) roles
    source.evaluate .amended2018 tree

#guard (withThirdQuantifier (some .universal)).any (·.length == 12)
#guard (withThirdQuantifier (some .existential)).isNone
#guard (withThirdQuantifier none).isNone
#guard (withThirdQuantifier (some .universal) [stateOrganAccountability.formationByAtNode]).isNone
#guard (withThirdQuantifier (some .universal)
  [stateOrganAccountability.formationByAtNode, (fun _ => some none),
    stateOrganAccountability.oversightThroughAtNode]).isNone


-- Role readers witness the source pair. A reader can typecheck yet replace
-- either field because the predicate and endpoint both use ObjectId.
private def firstRoleAccepted
    (bind : CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId →
      CnLaw.Objects.PropertyAttribution CnLaw.Objects.ObjectId CnLaw.Objects.ObjectId) : Bool :=
  (withThirdQuantifier (some .universal)
    [fun _ => some (some bind), stateOrganAccountability.responsibilityTowardsAtNode,
      stateOrganAccountability.oversightThroughAtNode]).isSome

#guard firstRoleAccepted (fun congress formation => ⟨congress, formation⟩)
#guard !firstRoleAccepted (fun congress formation => ⟨formation, congress⟩)
#guard !firstRoleAccepted (fun _ formation => ⟨popularSovereignty.holder, formation⟩)
#guard !firstRoleAccepted (fun congress _ => ⟨congress, stateOrganAccountability.supervision⟩)

-- The optional typed word is bound once, and is not available in earlier
-- editions merely because its stable declaration exists.
#guard ((stateOrganAccountability.retainedSyntax .enacted1982).join.bind
  stateOrganAccountability.supervisionCommissionAtNode) == some none
#guard ((stateOrganAccountability.retainedSyntax .amended2018).join.bind
  stateOrganAccountability.supervisionCommissionAtNode) == some (some supervisionType)
#guard ((stateOrganAccountability.retainedSyntax .amended2018).join.bind
  stateOrganAccountability.pronounSupervisedAtNode) ==
    some (some stateOrganAccountability.congressCategory)

#guard (stateOrganAccountability.modelAt .enacted1982).map (fun row => (row.expected.filterMap (fun rel => (rel.participants true).getLeft?)).eraseDups) ==
  some [stateAdministrativeType, peopleCourtType, peopleProcuratorateType]
#guard (stateOrganAccountability.modelAt .amended2018).map (fun row => (row.expected.filterMap (fun rel => (rel.participants true).getLeft?)).eraseDups) ==
  some [stateAdministrativeType, supervisionType, peopleCourtType, peopleProcuratorateType]
#guard (stateOrganAccountability.modelAt .enacted1982).any (fun row => row.expected.length == 9)
#guard (stateOrganAccountability.modelAt .amended2018).any (fun row =>
  row.expected.length == 12 &&
  row.expected.all (fun rel => rel.participants false == .inr stateOrganAccountability.congressCategory) &&
  (row.expected.map (·.property)).eraseDups.length == 3)
#guard (stateOrganAccountability.modelAt .amended1980).isNone
-- One category was inserted; no real endpoint or existing norm changes.
private def accountabilityEdges (edition : CnLaw.Semantics.Constitution.Edition) :=
  ((stateOrganAccountability.modelAt edition).map fun row =>
    row.expected.map fun rel => (rel.participants true, rel.participants false, rel.property)).getD []

private def earlyAccountability := accountabilityEdges .amended2004
private def revisedAccountability := accountabilityEdges .amended2018
#guard earlyAccountability.eraseDups.length == 9
#guard revisedAccountability.eraseDups.length == 12
#guard revisedAccountability.filter (·.1 != .inl supervisionType) == earlyAccountability
#guard revisedAccountability.filter (·.1 == .inl supervisionType) ==
  ([stateOrganAccountability.formation, stateOrganAccountability.accountability,
      stateOrganAccountability.supervision].map fun mode =>
    (.inl supervisionType, .inr stateOrganAccountability.congressCategory, mode))


#guard fourthRows.all fun row => siblings row "中央和地方的" "国家机构"
#guard centralLocalDivision.leadingTier == centralLocalDivision.centralTier
#guard centralLocalDivision.localActor == centralLocalDivision.localTier
#guard article3.reviewProjection.sentences.filter (fun row => row.source.quotation == secondQuotation)
    |>.all (fun row =>
      siblings row "地方各级" "人民代表大会" && siblings row "各" "级")
#guard representativeOrganActors.expected ==
  [representativeOrigin.npcOrgans, representativeOrigin.localCongress]
#guard representativeOrigin.representativeLocalLevel == powerOrgans.localLevel
#guard representativeOrigin.representativeLocalLevels.1 == powerOrgans.localLevels.1
#guard representativeOrigin.representativeLocalLevels.2 == powerOrgans.localLevels.2
#guard centralLocalDivision.localTier == powerOrgans.localLevel
#guard centralLocalDivision.organsInDivision == democraticCentralism.organs
#guard centralLocalDivision.exerciseExtent.subject == centralLocalDivision.localExercise
#guard centralLocalDivision.exerciseExtent.property == centralLocalDivision.extent
#guard centralLocalDivision.allocationRule.participants true == .inl centralLocalDivision.division
#guard centralLocalDivision.allocationRule.participants false == .inr centralLocalDivision.divisionPrinciple
#guard centralLocalDivision.allocationRule.property == centralLocalDivision.compliance

#guard centralLocalDivision.model.expected.centralLocalOrgans ==
  (⟨"cn.constitution.art3.centralAndLocalStateOrgans"⟩ : CnLaw.Objects.ObjectId)
#guard centralLocalDivision.model.expected.division ==
  (⟨"cn.constitution.art3.divisionOfFunctionsAndPowers"⟩ : CnLaw.Objects.ObjectId)
#guard centralLocalDivision.model.expected.centralLeadership ==
  (⟨"cn.constitution.art3.centralUnifiedLeadership"⟩ : CnLaw.Objects.ObjectId)
#guard centralLocalDivision.model.expected.localInitiative ==
  (⟨"cn.constitution.art3.localInitiative"⟩ : CnLaw.Objects.ObjectId)
#guard centralLocalDivision.model.expected.localEnthusiasm ==
  (⟨"cn.constitution.art3.localEnthusiasm"⟩ : CnLaw.Objects.ObjectId)
#guard centralLocalDivision.model.expected.divisionPrinciple ==
  (⟨"cn.constitution.art3.centralLocalDivisionPrinciple"⟩ : CnLaw.Objects.ObjectId)

-- The expected identifiers are independent of the slots being checked.
private def accountabilityRolesStable (edition : CnLaw.Semantics.Constitution.Edition) : Bool :=
  (stateOrganAccountability.modelAt edition).any fun row =>
    (row.expected.map (·.property.key)).eraseDups ==
      ["cn.constitution.art3.formedByCongress",
       "cn.constitution.art3.accountableToCongress",
       "cn.constitution.art3.supervisedByCongress"]

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993, .amended1999,
  .amended2004, .amended2018].all accountabilityRolesStable

-- The author tree drives all three predicates, with the distinct right endpoint
-- for formation and the correct People's reference for each later predicate.
#guard representativeOrigin.representativeRelations.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  representativeOrigin.representativeOrgans.flatMap (fun organ =>
    [(.inl organ, .inr representativeOrigin.election, representativeOrigin.elected),
     (.inl organ, .inr representativeOrigin.people, representativeOrigin.accountability),
     (.inl organ, .inr representativeOrigin.supervisingPeople, representativeOrigin.supervision)])
#guard representativeOrganRelations.expected ==
  [.democraticallyElected, .accountableToPeople, .supervisedByPeople]
#guard representativeOrganActors.expected == powerOrgans.organs

-- The current article 3(3) relationship roles cannot collapse into the
-- second paragraph's distinct relations to the people.
#guard (stateOrganAccountability.modelAt .amended2018).any (fun row =>
  row.expected.all (fun rel =>
    rel.property != representativeOrigin.model.expected.accountability &&
    rel.property != representativeOrigin.model.expected.supervision))

private def declared (entries : List CnLaw.Syntax.Terminology.Entry) :=
  entries.filter (·.declaresTerm)

#guard (declared democraticCentralism.termEntries).map (·.spelling) ==
  ["国家机构", "民主集中制"]
#guard (declared representativeOrigin.termEntries).map (·.spelling) == ["民主选举"]
-- Contextual facets keep their typed models without widening the public vocabulary.
#guard (declared centralLocalDivision.termEntries).isEmpty
#guard centralLocalDivision.localInitiative != centralLocalDivision.localEnthusiasm


-- The two head leaves use Article 2's contextual meanings. The surrounding
-- phrase must consume these typed leaves, not pass on a grammar-only label.
#guard representativeOrigin.representativeLocalLevels == representativeOrigin.representativeLevelScope
#guard representativeOrigin.model.expected.localCongress == representativeOrigin.representativeLocalCongress

end CnLaw.ConstitutionArticle3Checks

namespace CnLaw.ConstitutionArticle3NormChecks

open CnLaw CnLaw.Syntax CnLaw.LawSource NormSemanticsPilot
open CnLawNormVerify.ArticleAlignment

private def snapshot : Snapshot :=
  ⟨"cn_01_001", "2018-03-11", CnLawNational.N.Constitution.S001.items, []⟩
private def discovered : List ArticleProjection := article_review_projections
private def articleThree := (discover snapshot discovered).filter
  (fun row => row.1.provision.article == .ordinary 3)

#guard articleThree.map (fun row => row.1.provision.paragraph) == ["1", "2", "3", "4"]
#guard articleThree.map (fun row => match row.2 with
  | .aligned [r] => some r.kind
  | _ => none) == [some .purpose, some .procedure, some .procedure, some .purpose]

-- The generated enumeration driver still calls both deprecated projections.
-- Check its field split and ordered values against the same 2018 records.
open CnLaw.Semantics.Constitution.StateInstitutions in
set_option linter.deprecated false in
#guard
  let compatible := fun (model : LegalModel (List StatePrinciple))
      (projection : LegalModel.EnumerationProjection model) (values : List StatePrinciple) =>
    match articleThree.filter (fun row => row.1 == model.reading.source) with
    | [(_, .aligned [record])] =>
      record.kind == .purpose && record.who == projection.actor &&
      projection.decode record.what == some values && model.expected == values &&
      (projection.decode (record.what ++ "。")).isNone
    | _ => false
  compatible democraticCentralismPrinciple democraticCentralismProjection [.democraticCentralism] &&
  compatible centralLocalDivisionPrinciples centralLocalDivisionPrinciplesProjection
    [.centralUnifiedLeadership, .localInitiative, .localEnthusiasm]

private def wrongQuotes : Snapshot :=
  { snapshot with items := snapshot.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 3 then
        { item with rules := item.rules.map (fun rule => { rule with quote := rule.quote ++ " " }) }
      else item }

#guard articleThree.all fun row =>
  align wrongQuotes discovered row.1 == .missingExactQuote &&
  align { snapshot with edition := "1999-03-15" } discovered row.1 ==
    .positionUnavailable .unavailableEdition &&
  align snapshot (discovered ++ discovered) row.1 == .duplicateSentence

-- The extractor may emit two different records on one quote; neither is
-- silently preferred and neither is counted as agreement by alignment.
private def addedReading : Snapshot :=
  { snapshot with items := snapshot.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 3 then
        { item with rules := item.rules.flatMap (fun rule => [rule, { rule with kind := .other }]) }
      else item }

#guard articleThree.all fun row =>
  match align addedReading discovered row.1 with
  | .aligned [_, other] => other.kind == .other
  | _ => false

private def wrongIndependentRoles : Snapshot :=
  { snapshot with items := snapshot.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 3 && item.loc.path == "1" then
        { item with rules := item.rules.map (fun rule => { rule with who := rule.what, what := rule.who }) }
      else item }

private def compiled : List CompiledArticle := normverify_compiled_articles
private def effects : List CompiledEffect := normverify_simple_effects
private def results (base : Snapshot) (models : List CompiledEffect) :=
  (compareDiscovered base compiled models).filterMap fun (source, result) =>
    if source.provision.article == .ordinary 3 then some result else none

#guard results snapshot effects == [.agrees, .unavailable, .unavailable, .unavailable]
#guard results snapshot [] == List.replicate 4 .unavailable
#guard results snapshot (effects ++ effects) == List.replicate 4 .unavailable
#guard results snapshot (effects.map fun e => { e with effect := ⟨.power⟩ }) ==
  [.differs, .unavailable, .unavailable, .unavailable]
#guard results wrongIndependentRoles effects ==
  [.differs, .unavailable, .unavailable, .unavailable]
#guard results addedReading effects == List.replicate 4 .unavailable

open CnLawNormVerify.ConstitutionOrganization

private def relations : List CompiledRelation := normverify_relational_effects

private def compareRelations (base : Snapshot) (models : List CompiledRelation)
    (fields : Fields := .extraction) :=
  (compareArticle base compiled effects models fields).filterMap fun (source, result) =>
    if source.provision.article == .ordinary 3 && source.provision.paragraph != "1" then
      some result else none

#guard (compareArticle snapshot compiled effects relations).map Prod.snd == List.replicate 4 .agrees
#guard (compareArticle { snapshot with edition := "2004-03-14" } compiled effects relations).map
  Prod.snd == List.replicate 4 .unavailable
#guard (compareArticle snapshot (compiled ++ compiled) effects relations).map Prod.snd ==
  List.replicate 4 .unavailable
#guard (compareArticle snapshot compiled effects
  (⟨`CnLaw.Semantics.Constitution.StateInstitutions.democraticCentralism, ⟨.purpose, none⟩⟩ ::
    relations)).map Prod.snd == [.unavailable, .agrees, .agrees, .agrees]

-- The literal subject/predicate split differs in paragraphs 2 and 4.
-- Retain that observation alongside the explicit extractor field convention.
#guard compareRelations snapshot relations .syntax == [.differs, .agrees, .differs]
#guard compareRelations snapshot relations == List.replicate 3 .agrees
#guard compareRelations snapshot [] == List.replicate 3 .unavailable
#guard compareRelations snapshot (relations ++ relations) == List.replicate 3 .unavailable
#guard compareRelations addedReading relations == List.replicate 3 .unavailable
#guard compareRelations { snapshot with items := [] } relations == List.replicate 3 .unavailable
#guard compareRelations snapshot (relations.map fun row =>
  { row with effect := { row.effect with kind := .power } }) == List.replicate 3 .differs
#guard compareRelations snapshot (relations.map fun row =>
  { row with effect := { row.effect with distribution := some .existential } }) ==
    List.replicate 3 .unavailable

private def changeFields (edit : Norm → Norm) : Snapshot :=
  { snapshot with items := snapshot.items.map fun item =>
    if item.loc.sec.articleId == .ordinary 3 then { item with rules := item.rules.map edit }
    else item }

#guard compareRelations (changeFields fun r => { r with who := r.what }) relations ==
  List.replicate 3 .differs
#guard compareRelations (changeFields fun r => { r with what := r.who }) relations ==
  List.replicate 3 .differs
#guard compareRelations (changeFields fun r => { r with cond := ["unsupported"] }) relations ==
  List.replicate 3 .differs
#guard compareRelations (changeFields fun r => { r with kind := .power }) relations ==
  List.replicate 3 .differs

-- Earlier editions have a model, but no independent historical snapshot here.
-- Never treat the current edition's records as proof for a previous version.
private def organizationRows := Semantics.Constitution.StateInstitutions.article3.reviewProjection.sentences
private def checksRow (row : SentenceProjection) : Bool :=
  if row.source.provision.paragraph == "1" then true else
    let name := `CnLaw.Semantics.Constitution.StateInstitutions ++ row.legacyDeclarationKey
    match relations.filter (·.sentence == name) with
    | [binding] =>
      (project .extraction name row binding.effect).isSome &&
      (project .extraction name {row with key := `wrongEvidence} binding.effect).isNone &&
      (row.source.provision.edition == snapshot.edition ||
        align snapshot discovered row.source == .positionUnavailable .unavailableEdition)
    | _ => false

private def rejectedRows := (organizationRows.filter fun row => !(checksRow row)).map fun row =>
  (row.source.provision.edition, row.source.provision.paragraph)

#eval show IO Unit from do
  unless rejectedRows.isEmpty do
    throw (IO.userError s!"Article 3 projection failed (edition, paragraph) {repr rejectedRows}")

end CnLaw.ConstitutionArticle3NormChecks
CNLAW-END-TESTS -/
