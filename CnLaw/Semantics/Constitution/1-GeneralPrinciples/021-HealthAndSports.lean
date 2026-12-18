import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»

/-!
# 宪法总纲：医疗卫生与体育

分别记录发展医疗卫生和医药、支持举办设施、开展卫生活动、保护健康以及体育职责。
支持兴办医疗卫生设施不等于准予营业，也不由医药类别判定具体治疗的效果或准入。
-/
namespace CnLaw.Semantics.Constitution.HealthAndSports

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature popularSovereignty)
open CnLaw.Semantics.Constitution.CollectiveEconomy
open CnLaw.Semantics.Constitution.Education

formalized_article article21
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家发展医疗卫生事业，发展现代医药和我国传统医药，鼓励和支持农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施，开展群众性的卫生活动，保护人民健康。
  | S promotePublicHealth source 21 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "各项医疗卫生职责和支持政策共用主体；不指定个案执行机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜发展医疗卫生事业，发展现代医药和我国传统医药，鼓励和支持农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施，开展群众性的卫生活动，保护人民健康
    | VERB
      -- AI 层级原文：动词短语｜发展医疗卫生事业
      | VERB
        | VERB "发展" =>
            model_word developServices : ObjectId := ⟨"cn.constitution.art21.developServices"⟩ =>
              { explanation := "发展医疗卫生事业。", value := .term developServices }
        -- AI 层级原文：名词短语｜医疗卫生事业
        | NOUN export_term healthServicesTerm
          -- AI 层级原文：名词短语｜医疗卫生
          | NOUN
            | NOUN "医疗"
            | NOUN "卫生"
          | NOUN "事业" =>
              model_word healthServices : ObjectId := ⟨"cn.constitution.art21.healthServices"⟩ =>
                { explanation := "医疗卫生事业的发展任务，不直接产生给付资格。",
                  value := .term healthServices }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜发展现代医药和我国传统医药
      | VERB .conj
        | VERB "发展" =>
            model_word developMedicines : ObjectId := ⟨"cn.constitution.art21.developMedicines"⟩ =>
              { explanation := "现代医药、我国传统医药是两个发展对象。", value := .term developMedicines }
        -- AI 层级原文：名词短语｜现代医药和我国传统医药
        | NOUN
          -- AI 层级原文：名词短语｜现代医药
          | NOUN export_term modernMedicineTerm
            | ADJ "现代"
            | NOUN "医药" =>
                model_word modernMedicine : ObjectId := ⟨"cn.constitution.art21.modernMedicine"⟩ =>
                  { explanation := "发展医药的对象之一，和本国传统医药并列。",
                    value := .term modernMedicine }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜我国传统医药
          | NOUN .conj export_term domesticTraditionalMedicineTerm
            | PRON "我国"
            | ADJ "传统"
            | NOUN "医药" =>
                model_word traditionalMedicine : ObjectId := ⟨"cn.constitution.art21.traditionalMedicine"⟩ =>
                  { explanation := "「我国」直接限定此项；并列不代表对任一疗法作同等效果认定。",
                    value := .term traditionalMedicine }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜鼓励和支持农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施
      | VERB .conj
        -- AI 层级原文：动词短语｜鼓励和支持
        | VERB
          | VERB "鼓励" =>
              model_word encourageFacilities : ObjectId := ⟨"cn.constitution.art21.encourageFacilities"⟩ =>
                { explanation := "政策上的鼓励；不从此认定设施审批。", value := .term encourageFacilities }
          | CCONJ "和"
          | VERB "支持" .conj =>
              model_word supportFacilities : ObjectId := ⟨"cn.constitution.art21.supportFacilities"⟩ =>
                { explanation := "与鼓励共用举办设施的从句。", value := .term supportFacilities }
        -- AI 层级原文：从句｜农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施
        | S
          -- AI 层级原文：名词短语｜农村集体经济组织、国家企业事业组织和街道组织
          | NOUN
            -- AI 层级原文：名词短语｜农村集体经济组织
            | NOUN
              | ADJ "农村"
              | ADJ "集体"
              | NOUN "经济"
              | NOUN "组织"
              , { formalization := fun node => use_term boundedRuralRights.ruralCollectiveOrganizationTerm => node }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜国家企业事业组织
            | NOUN .conj
              | NOUN "国家"
              | NOUN "企业"
              | NOUN "事业"
              | NOUN "组织"
              , { formalization := fun node => use_term encourageSocialEducation.stateEnterpriseInstitutionTerm => node }
            | CCONJ "和"
            -- AI 层级原文：名词短语｜街道组织
            | NOUN .conj export_term streetOrganizationsTerm
              | NOUN "街道"
              | NOUN "组织" =>
                  model_word streetOrganization : ObjectId := ⟨"cn.constitution.art21.streetOrganization"⟩ =>
                    { explanation := "组织类型，并非直接指一个街道办事处。", value := .term streetOrganization }
          -- AI 层级原文：动词短语｜举办各种医疗卫生设施
          | VERB
            | VERB "举办" =>
                model_word hostingHealthFacility : ObjectId := ⟨"cn.constitution.art21.hostingHealthFacility"⟩ =>
                  { explanation := "所鼓励的行为是举办各种医疗卫生设施。", value := .term hostingHealthFacility }
            -- AI 层级原文：名词短语｜各种医疗卫生设施
            | NOUN
              | DET "各种"
              -- AI 层级原文：名词短语｜医疗卫生
              | NOUN
                | NOUN "医疗"
                | NOUN "卫生"
              | NOUN "设施"
        , { description := "鼓励和支持共同作用于三类组织办设施；街道组织不径行等同于街道办事处。",
            formalization := fun node =>
              model_phrase root_field support :
                (CnLaw.RulePair.Rule
                  (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, ruralCollective, stateEnterpriseOrInstitution, streetOrg, hostsFacility) =>
                    inScope.and ((ruralCollective.or (stateEnterpriseOrInstitution.or streetOrg)).and hostsFacility)
                  blocked := fun _ => .negated
                  effect := .purpose } =>
              model_phrase root_field supportFor :
                (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                  List (NKind × ObjectId × FactStatus)) :=
                (fun scope classify conduct =>
                  let rule := promotePublicHealth.support
                  let evidence := (scope, classify boundedRuralRights.participatingOrganization,
                      classify encourageSocialEducation.stateInstitution, classify promotePublicHealth.streetOrganization,
                      conduct promotePublicHealth.hostingHealthFacility)
                  [promotePublicHealth.encourageFacilities, promotePublicHealth.supportFacilities].map
                    (fun action => (rule.effect, action, rule.activeStatus evidence))) => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜开展群众性的卫生活动
      | VERB .conj
        | VERB "开展" =>
            model_word runHealthActivities : ObjectId := ⟨"cn.constitution.art21.runHealthActivities"⟩ =>
              { explanation := "国家开展群众性的卫生活动，独立于上一分句。", value := .term runHealthActivities }
        -- AI 层级原文：名词短语｜群众性的卫生活动
        | NOUN
          -- AI 层级原文：形容词短语·修饰｜群众性的
          | ADJ .adjunction
            | ADJ "群众性"
            | PART "的"
          | NOUN "卫生"
          | NOUN "活动" =>
              model_word healthActivities : ObjectId := ⟨"cn.constitution.art21.healthActivities"⟩ =>
                { explanation := "国家开展的群众性卫生活动，不是前项所支持的唯一设施类型。",
                  value := .term healthActivities }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜保护人民健康
      | VERB .conj
        | VERB "保护" =>
            model_word protectHealth : ObjectId := ⟨"cn.constitution.art21.protectHealth"⟩ =>
              { explanation := "保护人民健康，不是给付或个案效果。", value := .term protectHealth }
        -- AI 层级原文：名词短语｜人民健康
        | NOUN
          | NOUN "人民" =>
              use_term popularSovereignty.peopleTerm => ClauseTree.writtenToken .NOUN spelling
          | NOUN "健康" =>
              model_word publicHealth : ObjectId := ⟨"cn.constitution.art21.publicHealth"⟩ =>
                { explanation := "保护对象是人民健康；不能由此直接判定个案措施已经实现该目的。",
                  value := .term publicHealth }
      , { description := "「开展」和「保护」仍由国家承接；第二款用同样的排比列举国家职责。"
          formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field duties :
              (OrgId → List (ObjectId × ObjectId)) :=
              (fun actor => if actor == promotePublicHealth.state then
                [(promotePublicHealth.developServices, promotePublicHealth.healthServices),
                 (promotePublicHealth.developMedicines, promotePublicHealth.modernMedicine),
                 (promotePublicHealth.developMedicines, promotePublicHealth.traditionalMedicine),
                 (promotePublicHealth.runHealthActivities, promotePublicHealth.healthActivities),
                 (promotePublicHealth.protectHealth, promotePublicHealth.publicHealth)] else []) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家发展体育事业，开展群众性的体育活动，增强人民体质。
  | S promoteSports source 21 "2"
    | NOUN "国家"
    -- AI 层级原文：动词短语｜发展体育事业，开展群众性的体育活动，增强人民体质
    | VERB
      -- AI 层级原文：动词短语｜发展体育事业
      | VERB
        | VERB "发展" =>
            model_word developSports : ObjectId := ⟨"cn.constitution.art21.developSports"⟩ =>
              { explanation := "发展体育事业。", value := .term developSports }
        -- AI 层级原文：名词短语｜体育事业
        | NOUN export_term sportsServicesTerm
          | NOUN "体育"
          | NOUN "事业" =>
              model_word sportServices : ObjectId := ⟨"cn.constitution.art21.sportServices"⟩ =>
                { explanation := "体育事业是第二款独立的职责领域。", value := .term sportServices }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜开展群众性的体育活动
      | VERB .conj
        | VERB "开展" =>
            model_word runSports : ObjectId := ⟨"cn.constitution.art21.runSports"⟩ =>
              { explanation := "群众性的体育活动，与上款的卫生活动不同。", value := .term runSports }
        -- AI 层级原文：名词短语｜群众性的体育活动
        | NOUN
          -- AI 层级原文：形容词短语·修饰｜群众性的
          | ADJ .adjunction
            | ADJ "群众性"
            | PART "的"
          | NOUN "体育"
          | NOUN "活动" =>
              model_word sportsActivities : ObjectId := ⟨"cn.constitution.art21.sportsActivities"⟩ =>
                { explanation := "群众性在本款限定体育活动，不复用上款卫生活动的对象。",
                  value := .term sportsActivities }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜增强人民体质
      | VERB .conj
        | VERB "增强" =>
            model_word strengthenPhysique : ObjectId := ⟨"cn.constitution.art21.strengthenPhysique"⟩ =>
              { explanation := "目标是人民体质，不断言个体已达标。", value := .term strengthenPhysique }
        -- AI 层级原文：名词短语｜人民体质
        | NOUN
          | NOUN "人民" =>
              use_term popularSovereignty.peopleTerm => ClauseTree.writtenToken .NOUN spelling
          | NOUN "体质" =>
              model_word physique : ObjectId := ⟨"cn.constitution.art21.physique"⟩ =>
                { explanation := "第三项以增强人民体质为目标，不推出具体公民的结果。",
                  value := .term physique }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field duties :
              (OrgId → List (ObjectId × ObjectId)) :=
              (fun actor => if actor == stateNature.subject.id then
                [(promoteSports.developSports, promoteSports.sportServices),
                 (promoteSports.runSports, promoteSports.sportsActivities),
                 (promoteSports.strengthenPhysique, promoteSports.physique)] else []) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.HealthAndSports
