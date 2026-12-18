import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：教育事业、教育范围与普通话

区分国家发展教育的职责、教育对象及社会力量依法办教育的鼓励。
普及初等义务教育的规范不自动延伸到其他教育阶段；推广普通话不等于禁止其他语言。
-/
namespace CnLaw.Semantics.Constitution.Education

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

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
        | VERB "发展"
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
                model_word root_field education : ObjectId := ⟨"cn.constitution.art19.socialistEducation"⟩ =>
                  { explanation := "本款规定发展这一教育事业；下款具体教育措施另列。",
                    value := .term education }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜提高全国人民的科学文化水平
      | VERB .conj
        | VERB "提高"
        -- AI 层级原文：名词短语｜全国人民的科学文化水平
        | NOUN
          -- AI 层级原文：名词短语·修饰｜全国人民的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜全国人民
            | NOUN
              | NOUN "全国"
              | NOUN "人民"
            | PART "的"
          -- AI 层级原文：名词短语｜科学文化水平
          | NOUN
            | NOUN "科学"
            | NOUN "文化"
            | NOUN "水平" =>
                model_word root_field literacy : ObjectId := ⟨"cn.constitution.art19.scientificCulturalLiteracy"⟩ =>
                  { explanation := "全民科学文化水平是提高的对象，不是已完成的指标或一个学历条件。",
                    value := .term literacy }
      , { formalization := fun node => model_phrase root_field modality : NKind := .duty => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家举办各种学校，普及初等义务教育，发展中等教育、职业教育和高等教育，并且发展学前教育。
  | S educationalStages source 19 "2"
    | NOUN "国家"
    -- AI 层级原文：动词短语｜举办各种学校，普及初等义务教育，发展中等教育、职业教育和高等教育，并且发展学前教育
    | VERB
      -- AI 层级原文：动词短语｜举办各种学校
      | VERB
        | VERB "举办"
        -- AI 层级原文：名词短语｜各种学校
        | NOUN
          | DET "各种"
          | NOUN "学校" =>
              model_word root_field schools : ObjectId := ⟨"cn.constitution.art19.schools"⟩ =>
                { explanation := "「各种」不设封闭的学校种类清单。", value := .term schools }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜普及初等义务教育
      | VERB .conj
        | VERB "普及"
        -- AI 层级原文：名词短语｜初等义务教育
        | NOUN
          | ADJ "初等"
          | NOUN "义务"
          | NOUN "教育" =>
              model_word root_field compulsoryPrimary : ObjectId := ⟨"cn.constitution.art19.compulsoryPrimary"⟩ =>
                { explanation := "普及所指为初等义务教育，不能由此把以后各项都当作义务教育。",
                  value := .term compulsoryPrimary }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜发展中等教育、职业教育和高等教育
      | VERB .conj
        | VERB "发展"
        -- AI 层级原文：名词短语｜中等教育、职业教育和高等教育
        | NOUN
          -- AI 层级原文：名词短语｜中等教育
          | NOUN
            | ADJ "中等"
            | NOUN "教育" =>
                model_word root_field secondary : ObjectId := ⟨"cn.constitution.art19.secondaryEducation"⟩ =>
                  { explanation := "发展共有三类列举对象之一：中等教育。", value := .term secondary }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜职业教育
          | NOUN .conj
            | NOUN "职业"
            | NOUN "教育" =>
                model_word root_field vocational : ObjectId := ⟨"cn.constitution.art19.vocationalEducation"⟩ =>
                  { explanation := "发展共有三类列举对象之一：职业教育。", value := .term vocational }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜高等教育
          | NOUN .conj
            | ADJ "高等"
            | NOUN "教育" =>
                model_word root_field higher : ObjectId := ⟨"cn.constitution.art19.higherEducation"⟩ =>
                  { explanation := "发展共有三类列举对象之一：高等教育。", value := .term higher }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜并且发展学前教育
      | VERB .conj
        | CCONJ "并且"
        | VERB "发展"
        -- AI 层级原文：名词短语｜学前教育
        | NOUN
          | ADJ "学前"
          | NOUN "教育" =>
              model_word root_field preschool : ObjectId := ⟨"cn.constitution.art19.preschoolEducation"⟩ =>
                { explanation := "学前教育是另外明列的发展职责，并非初等义务教育。",
                  value := .term preschool }
      , { formalization := fun node => model_phrase root_field modality : NKind := .duty => node }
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
              model_word root_field facilities : ObjectId := ⟨"cn.constitution.art19.educationFacilities"⟩ =>
                { explanation := "教育设施发展是一项独立职责，不限于后段列举的劳动者。",
                  value := .term facilities }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜扫除文盲
      | VERB .conj
        | VERB "扫除" =>
            model_word root_field removeIlliteracy : ObjectId := ⟨"cn.constitution.art19.removeIlliteracy"⟩ =>
              { explanation := "扫除文盲是职责，不由条文认定个人或群体识字情况。",
                value := .term removeIlliteracy }
        | NOUN "文盲"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜对工人、农民、国家工作人员和其他劳动者进行政治、文化、科学、技术、业务的教育
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜对工人、农民、国家工作人员和其他劳动者
        | ADP .adjunction
          | ADP "对"
          -- AI 层级原文：名词短语｜工人、农民、国家工作人员和其他劳动者
          | NOUN
            | NOUN "工人"
            | PUNCT "、"
            | NOUN "农民" .conj
            | PUNCT "、"
            -- AI 层级原文：名词短语｜国家工作人员
            | NOUN .conj
              | NOUN "国家"
              | NOUN "工作"
              | NOUN "人员"
            | CCONJ "和"
            -- AI 层级原文：名词短语｜其他劳动者
            | NOUN .conj
              | ADJ "其他"
              | NOUN "劳动者"
          , { description := "四类对象仅限定「进行……的教育」；不要求同一人兼具各类身份。",
              formalization := fun node =>
                model_phrase root_field participants :
                  (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
                  (fun (workers, peasants, stateStaff, otherWorkers) =>
                    workers.or (peasants.or (stateStaff.or otherWorkers))) => node }
        | VERB "进行"
        -- AI 层级原文：名词短语｜政治、文化、科学、技术、业务的教育
        | NOUN
          -- AI 层级原文：名词短语·修饰｜政治、文化、科学、技术、业务的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜政治、文化、科学、技术、业务
            | NOUN
              | NOUN "政治"
              | PUNCT "、"
              | NOUN "文化" .conj
              | PUNCT "、"
              | NOUN "科学" .conj
              | PUNCT "、"
              | NOUN "技术" .conj
              | PUNCT "、"
              | NOUN "业务" .conj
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
              model_word root_field selfStudy : ObjectId := ⟨"cn.constitution.art19.selfDirectedStudy"⟩ =>
                { explanation := "鼓励自学成才另成一项，不被前一项的教育对象倒挂限制。",
                  value := .term selfStudy }
      , { formalization := fun node => model_phrase root_field modality : NKind := .duty => node }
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
          | PUNCT "、"
          -- AI 层级原文：名词短语｜国家企业事业组织
          | NOUN .conj
            | NOUN "国家"
            | NOUN "企业"
            | NOUN "事业"
            | NOUN "组织"
          | CCONJ "和"
          -- AI 层级原文：名词短语｜其他社会力量
          | NOUN .conj
            | ADJ "其他"
            | NOUN "社会"
            | NOUN "力量"
        -- AI 层级原文：动词短语｜依照法律规定举办各种教育事业
        | VERB
          -- AI 层级原文：介词短语·修饰｜依照法律规定
          | ADP .adjunction
            | ADP "依照"
            -- AI 层级原文：名词短语｜法律规定
            | NOUN
              | NOUN "法律"
              | NOUN "规定"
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
                effect := .purpose } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家推广全国通用的普通话。
  | S promotePutonghua source 19 "5"
    | NOUN "国家"
    -- AI 层级原文：动词短语｜推广全国通用的普通话
    | VERB
      | VERB "推广"
      -- AI 层级原文：名词短语｜全国通用的普通话
      | NOUN
        -- AI 层级原文：动词短语·修饰｜全国通用的
        | VERB .adjunction
          | NOUN "全国"
          | VERB "通用"
          | PART "的"
        | NOUN "普通话" =>
            model_word root_field putonghua : ObjectId := ⟨"cn.constitution.art19.putonghua"⟩ =>
              { explanation := "推广的对象；本款并未规定禁止使用其他语言或方言。",
                value := .term putonghua }
      , { formalization := fun node => model_phrase root_field promotion : NKind := .duty => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Education
