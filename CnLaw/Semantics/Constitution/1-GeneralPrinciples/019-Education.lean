import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»

/-!
# 宪法总纲：教育事业、教育范围与普通话

区分国家发展教育的职责、教育对象及社会力量依法办教育的鼓励。
普及初等义务教育的规范不自动延伸到其他教育阶段；推广普通话不等于禁止其他语言。
-/
namespace CnLaw.Semantics.Constitution.Education

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature popularSovereignty)
open CnLaw.Semantics.Constitution.CollectiveEnterprise

formalized_article article19
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家发展社会主义的教育事业，提高全国人民的科学文化水平。
  | S developEducation source 19 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "两项职责共用主体，不指派某个具体机关。", value := .term state }
    -- AI 层级原文：动词短语｜发展社会主义的教育事业，提高全国人民的科学文化水平
    | VERB
      -- AI 层级原文：动词短语｜发展社会主义的教育事业
      | VERB
        | VERB "发展" =>
            model_word expansion : ObjectId := ⟨"cn.constitution.art19.educationDevelopment"⟩ =>
              { explanation := "以教育事业为对象的第一项国家职责。", value := .term expansion }
        -- AI 层级原文：名词短语｜社会主义的教育事业
        | NOUN
          -- AI 层级原文：名词短语·修饰｜社会主义的
          | NOUN .adjunction
            | NOUN "社会主义"
            | PART "的"
          -- AI 层级原文：名词短语｜教育事业
          | NOUN
            | NOUN "教育"
            | NOUN "事业" =>
                model_word education : ObjectId := ⟨"cn.constitution.art19.socialistEducation"⟩ =>
                  { explanation := "本款规定发展这一教育事业；下款具体教育措施另列。",
                    value := .term education }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜提高全国人民的科学文化水平
      | VERB .conj
        | VERB "提高" =>
            model_word advanceLiteracy : ObjectId := ⟨"cn.constitution.art19.raiseLiteracy"⟩ =>
              { explanation := "以全国人民科学文化水平为对象的第二项职责。", value := .term advanceLiteracy }
        -- AI 层级原文：名词短语｜全国人民的科学文化水平
        | NOUN
          -- AI 层级原文：名词短语·修饰｜全国人民的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜全国人民
            | NOUN
              | NOUN "全国"
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm => ClauseTree.writtenToken .NOUN spelling
            | PART "的"
          -- AI 层级原文：名词短语｜科学文化水平
          | NOUN
            | NOUN "科学"
            | NOUN "文化"
            | NOUN "水平" =>
                model_word literacy : ObjectId := ⟨"cn.constitution.art19.scientificCulturalLiteracy"⟩ =>
                  { explanation := "全民科学文化水平是提高的对象，不是已完成的指标或一个学历条件。",
                    value := .term literacy }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field duties :
              (OrgId → List (NKind × ObjectId × ObjectId)) :=
              (fun who => if who == developEducation.state then
                [(.duty, developEducation.expansion, developEducation.education),
                 (.duty, developEducation.advanceLiteracy, developEducation.literacy)] else []) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家举办各种学校，普及初等义务教育，发展中等教育、职业教育和高等教育，并且发展学前教育。
  | S educationalStages source 19 "2"
    | NOUN "国家"
    -- AI 层级原文：动词短语｜举办各种学校，普及初等义务教育，发展中等教育、职业教育和高等教育，并且发展学前教育
    | VERB
      -- AI 层级原文：动词短语｜举办各种学校
      | VERB
        | VERB "举办" =>
            model_word runSchools : ObjectId := ⟨"cn.constitution.art19.runSchools"⟩ =>
              { explanation := "举办各种学校，无封闭的学校类型表。", value := .term runSchools }
        -- AI 层级原文：名词短语｜各种学校
        | NOUN
          | DET "各种"
          | NOUN "学校" =>
              model_word schools : ObjectId := ⟨"cn.constitution.art19.schools"⟩ =>
                { explanation := "「各种」不设封闭的学校种类清单。", value := .term schools }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜普及初等义务教育
      | VERB .conj
        | VERB "普及" =>
            model_word universalize : ObjectId := ⟨"cn.constitution.art19.universalize"⟩ =>
              { explanation := "所普及者只有初等义务教育。", value := .term universalize }
        -- AI 层级原文：名词短语｜初等义务教育
        | NOUN export_term compulsoryPrimaryTerm
          | ADJ "初等"
          | NOUN "义务"
          | NOUN "教育" =>
              model_word compulsoryPrimary : ObjectId := ⟨"cn.constitution.art19.compulsoryPrimary"⟩ =>
                { explanation := "普及所指为初等义务教育，不能由此把以后各项都当作义务教育。",
                  value := .term compulsoryPrimary }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜发展中等教育、职业教育和高等教育
      | VERB .conj
        | VERB "发展" =>
            model_word expandFurtherEducation : ObjectId := ⟨"cn.constitution.art19.expandFurtherEducation"⟩ =>
              { explanation := "同时支配中等、职业、高等教育。", value := .term expandFurtherEducation }
        -- AI 层级原文：名词短语｜中等教育、职业教育和高等教育
        | NOUN
          -- AI 层级原文：名词短语｜中等教育
          | NOUN export_term secondaryEducationTerm
            | ADJ "中等"
            | NOUN "教育" =>
                model_word secondary : ObjectId := ⟨"cn.constitution.art19.secondaryEducation"⟩ =>
                  { explanation := "发展共有三类列举对象之一：中等教育。", value := .term secondary }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜职业教育
          | NOUN .conj export_term vocationalEducationTerm
            | NOUN "职业"
            | NOUN "教育" =>
                model_word vocational : ObjectId := ⟨"cn.constitution.art19.vocationalEducation"⟩ =>
                  { explanation := "发展共有三类列举对象之一：职业教育。", value := .term vocational }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜高等教育
          | NOUN .conj export_term higherEducationTerm
            | ADJ "高等"
            | NOUN "教育" =>
                model_word higher : ObjectId := ⟨"cn.constitution.art19.higherEducation"⟩ =>
                  { explanation := "发展共有三类列举对象之一：高等教育。", value := .term higher }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜并且发展学前教育
      | VERB .conj
        | CCONJ "并且"
        | VERB "发展" =>
            model_word expandPreschool : ObjectId := ⟨"cn.constitution.art19.expandPreschool"⟩ =>
              { explanation := "并且另列发展学前教育。", value := .term expandPreschool }
        -- AI 层级原文：名词短语｜学前教育
        | NOUN export_term preschoolEducationTerm
          | ADJ "学前"
          | NOUN "教育" =>
              model_word preschool : ObjectId := ⟨"cn.constitution.art19.preschoolEducation"⟩ =>
                { explanation := "学前教育是另外明列的发展职责，并非初等义务教育。",
                  value := .term preschool }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field priorities : (List (ObjectId × ObjectId)) :=
              [(educationalStages.runSchools, educationalStages.schools),
               (educationalStages.universalize, educationalStages.compulsoryPrimary),
               (educationalStages.expandFurtherEducation, educationalStages.secondary),
               (educationalStages.expandFurtherEducation, educationalStages.vocational),
               (educationalStages.expandFurtherEducation, educationalStages.higher),
               (educationalStages.expandPreschool, educationalStages.preschool)] => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家发展各种教育设施，扫除文盲，对工人、农民、国家工作人员和其他劳动者进行政治、文化、科学、技术、业务的教育，鼓励自学成才。
  | S widerEducation source 19 "3"
    | NOUN "国家"
    -- AI 层级原文：动词短语｜发展各种教育设施，扫除文盲，对工人、农民、国家工作人员和其他劳动者进行政治、文化、科学、技术、业务的教育，鼓励自学成才
    | VERB
      -- AI 层级原文：动词短语｜发展各种教育设施
      | VERB
        | VERB "发展"
        -- AI 层级原文：名词短语｜各种教育设施
        | NOUN
          | DET "各种"
          | NOUN "教育"
          | NOUN "设施" =>
              model_word facilities : ObjectId := ⟨"cn.constitution.art19.educationFacilities"⟩ =>
                { explanation := "教育设施发展是一项独立职责，不限于后段列举的劳动者。",
                  value := .term facilities }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜扫除文盲
      | VERB .conj
        | VERB "扫除" =>
            model_word removeIlliteracy : ObjectId := ⟨"cn.constitution.art19.removeIlliteracy"⟩ =>
              { explanation := "扫除文盲是职责，不由条文认定个人或群体识字情况。",
                value := .term removeIlliteracy }
        | NOUN "文盲"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜对工人、农民、国家工作人员和其他劳动者进行政治、文化、科学、技术、业务的教育
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜对工人、农民、国家工作人员和其他劳动者
        | ADP .adjunction
          | ADP "对" =>
              model_word participants : (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
                (fun (workers, peasants, stateStaff, otherWorkers) =>
                  workers.or (peasants.or (stateStaff.or otherWorkers))) =>
                { explanation := "限定受教对象，四类身份择一。", value := .term participants }
          -- AI 层级原文：名词短语｜工人、农民、国家工作人员和其他劳动者
          | NOUN
            | NOUN "工人" =>
                model_word workers : ObjectId := ⟨"cn.constitution.art19.workers"⟩ =>
                  { explanation := "受教对象之一；不等同所有具体工人都具备同一资格。", value := .term workers }
            | PUNCT "、"
            | NOUN "农民" .conj =>
                model_word farmers : ObjectId := ⟨"cn.constitution.art19.farmers"⟩ =>
                  { explanation := "与工人并列，不限于工农联盟成员。", value := .term farmers }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜国家工作人员
            | NOUN .conj export_term stateWorkerTerm
              | NOUN "国家"
              | NOUN "工作"
              | NOUN "人员" =>
                  model_word stateStaff : ObjectId := ⟨"cn.constitution.art19.stateStaff"⟩ =>
                    { explanation := "这个完整短语指国家工作人员。", value := .term stateStaff }
            | CCONJ "和"
            -- AI 层级原文：名词短语｜其他劳动者
            | NOUN .conj
              | ADJ "其他"
              | NOUN "劳动者" =>
                  model_word otherWorkers : ObjectId := ⟨"cn.constitution.art19.otherWorkers"⟩ =>
                    { explanation := "此外的劳动者；不把四项当作同时成立。", value := .term otherWorkers }
          , { description := "四类对象仅限定「进行……的教育」；不要求同一人兼具各类身份。" }
        | VERB "进行"
        -- AI 层级原文：名词短语｜政治、文化、科学、技术、业务的教育
        | NOUN
          -- AI 层级原文：名词短语·修饰｜政治、文化、科学、技术、业务的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜政治、文化、科学、技术、业务
            | NOUN
              | NOUN "政治" =>
                  model_word politics : ObjectId := ⟨"cn.constitution.art19.politics"⟩ =>
                    { explanation := "五项教育内容均由进行教育统领。", value := .term politics }
              | PUNCT "、"
              | NOUN "文化" .conj =>
                  model_word culture : ObjectId := ⟨"cn.constitution.art19.culture"⟩ =>
                    { explanation := "这里只标教育内容，不判定具体课程。", value := .term culture }
              | PUNCT "、"
              | NOUN "科学" .conj =>
                  model_word science : ObjectId := ⟨"cn.constitution.art19.science"⟩ =>
                    { explanation := "科学教育内容。", value := .term science }
              | PUNCT "、"
              | NOUN "技术" .conj =>
                  model_word technology : ObjectId := ⟨"cn.constitution.art19.technology"⟩ =>
                    { explanation := "技术教育内容。", value := .term technology }
              | PUNCT "、"
              | NOUN "业务" .conj =>
                  model_word professionalSkills : ObjectId := ⟨"cn.constitution.art19.professionalSkills"⟩ =>
                    { explanation := "业务教育内容。", value := .term professionalSkills }
            | PART "的"
          | NOUN "教育"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜鼓励自学成才
      | VERB .conj
        | VERB "鼓励"
        -- AI 层级原文：动词短语｜自学成才
        | VERB
          | VERB "自学"
          | VERB "成才" =>
              model_word selfStudy : ObjectId := ⟨"cn.constitution.art19.selfDirectedStudy"⟩ =>
                { explanation := "鼓励自学成才另成一项，不被前一项的教育对象倒挂限制。",
                  value := .term selfStudy }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field programs :
              (FactStatus → (ObjectId → FactStatus) →
                List (ObjectId × FactStatus) × List (ObjectId × FactStatus)) :=
              (fun scope classify =>
                let participants := widerEducation.participants
                  (classify widerEducation.workers, classify widerEducation.farmers,
                   classify widerEducation.stateStaff, classify widerEducation.otherWorkers)
                ([(widerEducation.facilities, scope), (widerEducation.removeIlliteracy, scope),
                  (widerEducation.selfStudy, scope)],
                 [widerEducation.politics, widerEducation.culture, widerEducation.science,
                  widerEducation.technology, widerEducation.professionalSkills].map fun topic =>
                    (topic, scope.and participants))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家鼓励集体经济组织、国家企业事业组织和其他社会力量依照法律规定举办各种教育事业。
  | S encourageSocialEducation source 19 "4"
    | NOUN "国家"
    -- AI 层级原文：动词短语｜鼓励集体经济组织、国家企业事业组织和其他社会力量依照法律规定举办各种教育事业
    | VERB
      | VERB "鼓励"
      -- AI 层级原文：从句｜集体经济组织、国家企业事业组织和其他社会力量依照法律规定举办各种教育事业
      | S
        -- AI 层级原文：名词短语｜集体经济组织、国家企业事业组织和其他社会力量
        | NOUN
          -- AI 层级原文：名词短语｜集体经济组织
          | NOUN
            | ADJ "集体"
            | NOUN "经济"
            | NOUN "组织"
            , { formalization := fun node => use_term economicAutonomy.collectiveOrganizationTerm => node }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜国家企业事业组织
          | NOUN .conj export_term stateEnterpriseInstitutionTerm
            | NOUN "国家"
            | NOUN "企业"
            | NOUN "事业"
            | NOUN "组织" =>
                model_word stateInstitution : ObjectId := ⟨"cn.constitution.art19.stateInstitution"⟩ =>
                  { explanation := "国家企业事业组织是第二类办学主体。", value := .term stateInstitution }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜其他社会力量
          | NOUN .conj
            | ADJ "其他"
            | NOUN "社会"
            | NOUN "力量" =>
                model_word otherSocial : ObjectId := ⟨"cn.constitution.art19.otherSocial"⟩ =>
                  { explanation := "其他社会力量是开放类别，不凭本句认定办学资格。", value := .term otherSocial }
        -- AI 层级原文：动词短语｜依照法律规定举办各种教育事业
        | VERB
          -- AI 层级原文：介词短语·修饰｜依照法律规定
          | ADP .adjunction
            | ADP "依照"
            -- AI 层级原文：名词短语｜法律规定
            | NOUN
              | NOUN "法律"
              | NOUN "规定" =>
                  model_word schoolLegalBasis : ObjectId := ⟨"cn.constitution.art19.schoolLegalBasis"⟩ =>
                    { explanation := "法定依据限定被鼓励的办学活动。", value := .term schoolLegalBasis }
          | VERB "举办"
          -- AI 层级原文：名词短语｜各种教育事业
          | NOUN
            | DET "各种"
            | NOUN "教育"
            | NOUN "事业"
      , { description := "国家鼓励三类主体依法办教育；这不是某一学校已经依法取得准入的证明。",
          formalization := fun node =>
            model_phrase root_field support :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, collective, stateEnterpriseOrInstitution, otherSocial, legalBasis) =>
                  inScope.and ((collective.or (stateEnterpriseOrInstitution.or otherSocial)).and legalBasis)
                blocked := fun _ => .negated
                effect := .purpose } =>
            model_phrase root_field encourageFor :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus) :=
              (fun scope classify legal =>
                encourageSocialEducation.support.activeStatus
                  (scope, classify economicAutonomy.organization,
                   classify encourageSocialEducation.stateInstitution, classify encourageSocialEducation.otherSocial,
                   legal encourageSocialEducation.schoolLegalBasis)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家推广全国通用的普通话。
  | S promotePutonghua source 19 "5"
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "推广普通话的规范主体。", value := .term state }
    -- AI 层级原文：动词短语｜推广全国通用的普通话
    | VERB
      | VERB "推广" =>
          model_word promote : ObjectId := ⟨"cn.constitution.art19.promoteStandardMandarin"⟩ =>
            { explanation := "推广只规定积极行动，不能推出禁止语言或方言。", value := .term promote }
      -- AI 层级原文：名词短语｜全国通用的普通话
      | NOUN
        -- AI 层级原文：动词短语·修饰｜全国通用的
        | VERB .adjunction
          | NOUN "全国"
          | VERB "通用"
          | PART "的"
        | NOUN "普通话" export_term putonghuaTerm =>
            model_word putonghua : ObjectId := ⟨"cn.constitution.art19.putonghua"⟩ =>
              { explanation := "推广的对象；本款并未规定禁止使用其他语言或方言。",
                value := .term putonghua }
      , { formalization := fun node =>
            model_phrase root_field promotion : NKind := .duty =>
            model_phrase root_field policy :
              (OrgId → Option (NKind × ObjectId × ObjectId)) :=
              (fun who => if who == promotePutonghua.state then
                some (promotePutonghua.promotion, promotePutonghua.promote, promotePutonghua.putonghua)
                else none) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Education
