import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：文化事业与历史文化遗产

区分发展各类文化事业、开展群众性文化活动和保护历史文化遗产。
服务目标不直接构成准入条件；遗产保护并不替代个案认定或文物登记。
-/
namespace CnLaw.Semantics.Constitution.CultureAndHeritage

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article22
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家发展为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业，开展群众性的文化活动。
  | S developCulture source 22 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "发展事业、开展活动的共同国家主体，不直接指定执行机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜发展为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业，开展群众性的文化活动
    | VERB
      -- AI 层级原文：动词短语｜发展为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业
      | VERB
        | VERB "发展"
        -- AI 层级原文：名词短语｜为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业
        | NOUN
          -- AI 层级原文：动词短语·修饰｜为人民服务、为社会主义服务的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜为人民服务
            | VERB
              -- AI 层级原文：介词短语·修饰｜为人民
              | ADP .adjunction
                | ADP "为"
                | NOUN "人民"
              | VERB "服务"
            | PUNCT "、"
            -- AI 层级原文：动词短语｜为社会主义服务
            | VERB .conj
              -- AI 层级原文：介词短语·修饰｜为社会主义
              | ADP .adjunction
                | ADP "为"
                | NOUN "社会主义"
              | VERB "服务"
            | PART "的"
            , { description := "本读法取两项目标共同限定后列文化事业；不以此直接推出经营许可条件。",
                syntaxCandidates := [{ key := some `onlyLiterature, fromTargets := [`culturalServices], target := `literatureOnly, reason := "也可就近只修饰文学艺术事业。" }],
                formalization := fun node =>
                  model_phrase root_field serviceGoals : (FactStatus → FactStatus → FactStatus) :=
                    FactStatus.and => node }
          -- AI 层级原文：名词短语｜文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业
          | NOUN
            -- AI 层级原文：名词短语｜文学艺术事业
            | NOUN
              | NOUN "文学"
              | NOUN "艺术"
              | NOUN "事业" =>
                  model_word root_field literatureArts : ObjectId := ⟨"cn.constitution.art22.literatureArts"⟩ =>
                    { explanation := "文化事业列表中的文学艺术事业。", value := .term literatureArts }
              , { description := "就近读法的修饰对象。", syntaxRef := some `literatureOnly }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜新闻广播电视事业
            | NOUN .conj
              | NOUN "新闻"
              | NOUN "广播"
              | NOUN "电视"
              | NOUN "事业" =>
                  model_word root_field newsAndBroadcast : ObjectId := ⟨"cn.constitution.art22.newsAndBroadcast"⟩ =>
                    { explanation := "新闻、广播与电视共同承接「事业」。", value := .term newsAndBroadcast }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜出版发行事业
            | NOUN .conj
              | VERB "出版"
              | VERB "发行"
              | NOUN "事业" =>
                  model_word root_field publishing : ObjectId := ⟨"cn.constitution.art22.publishing"⟩ =>
                    { explanation := "出版发行事业亦属列明发展对象。", value := .term publishing }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜图书馆博物馆文化馆
            | NOUN .conj
              | NOUN "图书馆" =>
                  model_word root_field library : ObjectId := ⟨"cn.constitution.art22.library"⟩ =>
                    { explanation := "图书馆与博物馆、文化馆为并列机构种类。", value := .term library }
              | NOUN "博物馆" .conj =>
                  model_word root_field museum : ObjectId := ⟨"cn.constitution.art22.museum"⟩ =>
                    { explanation := "并列第二区分项，不与图书馆合为一个法人。", value := .term museum }
              | NOUN "文化馆" .conj =>
                  model_word root_field culturalCenter : ObjectId := ⟨"cn.constitution.art22.culturalCenter"⟩ =>
                    { explanation := "并列第三区分项，不要求与前两类同时成立。", value := .term culturalCenter }
            | CCONJ "和"
            -- AI 层级原文：名词短语｜其他文化事业
            | NOUN .conj
              | ADJ "其他"
              | NOUN "文化"
              | NOUN "事业"
              , { description := "「其他」保留开放类别；不凭名称为未列项目认定法律资格。" }
            , { description := "当前修饰对象是整个并列组。", syntaxRef := some `culturalServices }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜开展群众性的文化活动
      | VERB .conj
        | VERB "开展"
        -- AI 层级原文：名词短语｜群众性的文化活动
        | NOUN
          -- AI 层级原文：形容词短语·修饰｜群众性的
          | ADJ .adjunction
            | ADJ "群众性"
            | PART "的"
          | NOUN "文化"
          | NOUN "活动" =>
              model_word root_field publicCulture : ObjectId := ⟨"cn.constitution.art22.publicCulture"⟩ =>
                { explanation := "群众性限制此项活动，不倒挂为前项各文化机构的设立条件。",
                  value := .term publicCulture }
      , { formalization := fun node => model_phrase root_field modality : NKind := .duty => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护名胜古迹、珍贵文物和其他重要历史文化遗产。
  | S protectHeritage source 22 "2"
    | NOUN "国家"
    -- AI 层级原文：动词短语｜保护名胜古迹、珍贵文物和其他重要历史文化遗产
    | VERB
      | VERB "保护"
      -- AI 层级原文：名词短语｜名胜古迹、珍贵文物和其他重要历史文化遗产
      | NOUN
        -- AI 层级原文：名词短语｜名胜古迹
        | NOUN
          | NOUN "名胜"
          | NOUN "古迹"
        | PUNCT "、"
        -- AI 层级原文：名词短语｜珍贵文物
        | NOUN .conj
          | ADJ "珍贵"
          | NOUN "文物"
        | CCONJ "和"
        -- AI 层级原文：名词短语｜其他重要历史文化遗产
        | NOUN .conj
          | ADJ "其他"
          | ADJ "重要"
          -- AI 层级原文：名词短语｜历史文化遗产
          | NOUN
            | NOUN "历史"
            | NOUN "文化"
            | NOUN "遗产"
        , { description := "三类保护对象任一成立即可；其他遗产须有重要历史文化遗产的依据。" }
      , { description := "职责并不当然确认个案财物已登记为文物，也未规定处罚。",
          formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, landmarks, preciousRelics, otherImportantHeritage) =>
                  inScope.and (landmarks.or (preciousRelics.or otherImportantHeritage))
                blocked := fun _ => .negated
                effect := .duty } => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CultureAndHeritage
