import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»

/-!
# 宪法总纲：精神文明建设与公德教育

区分建设的两组途径与第二款倡导、教育、反对思想的国家职责。
2018 年只在第二款句内增加核心价值观的倡导；不把政策表述转成对个人的禁令或处罚。
-/
namespace CnLaw.Semantics.Constitution.CivicEducation

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature popularSovereignty)
open CnLaw.Generated.Constitution.RetainedParagraphs

formalized_article article24
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家通过普及理想教育、道德教育、文化教育、纪律和法制教育，通过在城乡不同范围的群众中制定和执行各种守则、公约，加强社会主义精神文明的建设。
  | S buildCivicCulture source 24 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "两组建设途径共用主体，不由本款给某团体设立制定罚则的权限。",
            value := .term state }
    -- AI 层级原文：介词短语·修饰｜通过普及理想教育、道德教育、文化教育、纪律和法制教育
    | ADP .adjunction
      | ADP "通过"
      -- AI 层级原文：动词短语｜普及理想教育、道德教育、文化教育、纪律和法制教育
      | VERB
        | VERB "普及" =>
            model_word popularize : ObjectId := ⟨"cn.constitution.art24.promoteCivicTeaching"⟩ =>
              { explanation := "统领五种教育内容，不支配第二组制定执行。", value := .term popularize }
        -- AI 层级原文：名词短语｜理想教育、道德教育、文化教育、纪律和法制教育
        | NOUN
          -- AI 层级原文：名词短语｜理想教育
          | NOUN
            | NOUN "理想" =>
                model_word ideals : ObjectId := ⟨"cn.constitution.art24.ideals"⟩ =>
                    { explanation := "所普及教育的不同内容。", value := .term ideals }
            | NOUN "教育" =>
                model_word idealEducation : ObjectId := ⟨"cn.constitution.art24.civicEducation"⟩ =>
                  { explanation := "理想是普及教育的内容，非个人制裁。", value := .term idealEducation }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜道德教育
          | NOUN .conj
            | NOUN "道德" =>
                model_word ethics : ObjectId := ⟨"cn.constitution.art24.ethics"⟩ =>
                    { explanation := "与理想、文化等教育并列。", value := .term ethics }
            | NOUN "教育" =>
                model_word ethicsEducation : ObjectId := buildCivicCulture.idealEducation =>
                  { explanation := "承接同一教育中心语，道德内容另有绑定。", value := .term ethicsEducation }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜文化教育
          | NOUN .conj
            | NOUN "文化" =>
                model_word culture : ObjectId := ⟨"cn.constitution.art24.culture"⟩ =>
                    { explanation := "第一组途径的教育内容，不限定守则制定。", value := .term culture }
            | NOUN "教育" =>
                model_word culturalEducation : ObjectId := buildCivicCulture.idealEducation =>
                  { explanation := "限定文化教育这一项途径，保持同一教育身份。", value := .term culturalEducation }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜纪律和法制教育
          | NOUN .conj
            -- AI 层级原文：名词短语·修饰｜纪律和法制
            | NOUN .adjunction
              | NOUN "纪律" =>
                  model_word discipline : ObjectId := ⟨"cn.constitution.art24.discipline"⟩ =>
                      { explanation := "与法制共享教育中心语。", value := .term discipline }
              | CCONJ "和"
              | NOUN "法制" .conj =>
                  model_word legalEducation : ObjectId := ⟨"cn.constitution.art24.legalEducation"⟩ =>
                      { explanation := "是法制教育，不是个人守法违法判定。", value := .term legalEducation }
            | NOUN "教育" =>
                model_word sharedEducation : ObjectId := buildCivicCulture.idealEducation =>
                  { explanation := "纪律与法制共用的教育中心语。", value := .term sharedEducation }
    | PUNCT "，"
    -- AI 层级原文：介词短语·修饰｜通过在城乡不同范围的群众中制定和执行各种守则、公约
    | ADP .adjunction
      | ADP "通过"
      -- AI 层级原文：动词短语｜在城乡不同范围的群众中制定和执行各种守则、公约
      | VERB
        -- AI 层级原文：介词短语·修饰｜在城乡不同范围的群众中
        | ADP .adjunction
          | ADP "在"
          -- AI 层级原文：名词短语｜城乡不同范围的群众
          | NOUN
            -- AI 层级原文：名词短语·修饰｜城乡不同范围的
            | NOUN .adjunction
              -- AI 层级原文：名词短语｜城乡不同范围
              | NOUN
                | NOUN "城乡" =>
                    model_word urbanRural : ObjectId := ⟨"cn.constitution.art24.urbanRuralApplicability"⟩ =>
                      { explanation := "城乡都在本途径范围内。", value := .term urbanRural }
                | ADJ "不同" =>
                    model_word scopeDiversity : ObjectId := ⟨"cn.constitution.art24.varyingCommunityScopes"⟩ =>
                      { explanation := "不规定一套固定范围适用于所有公约。", value := .term scopeDiversity }
                | NOUN "范围" =>
                    model_word localScope : ObjectId := ⟨"cn.constitution.art24.communityScope"⟩ =>
                      { explanation := "须指向具体群众范围，不把规约放大为法律。", value := .term localScope }
              | PART "的"
            | NOUN "群众" =>
                model_word participants : ObjectId := ⟨"cn.constitution.art24.communityParticipants"⟩ =>
                  { explanation := "制定、执行均在群众中进行。", value := .term participants }
          | ADP "中" =>
              model_word urbanRuralCommunities : ObjectId := ⟨"cn.constitution.art24.urbanRuralCommunities"⟩ =>
                  { explanation := "仅限定制定和执行公约这条途径。", value := .term urbanRuralCommunities }
        -- AI 层级原文：动词短语｜制定和执行
        | VERB
          | VERB "制定" =>
              model_word enact : ObjectId := ⟨"cn.constitution.art24.enact"⟩ =>
                  { explanation := "制定并不证明已经执行。", value := .term enact }
          | CCONJ "和"
          | VERB "执行" .conj =>
              model_word implement : ObjectId := ⟨"cn.constitution.art24.implement"⟩ =>
                  { explanation := "执行不由制定自动推出。", value := .term implement }
        -- AI 层级原文：名词短语｜各种守则、公约
        | NOUN
          | DET "各种"
          | NOUN "守则" =>
              model_word codes : ObjectId := ⟨"cn.constitution.art24.codes"⟩ =>
                  { explanation := "规范对象之一，不从此授予罚则权限。", value := .term codes }
          | PUNCT "、"
          | NOUN "公约" .conj =>
              model_word conventions : ObjectId := ⟨"cn.constitution.art24.conventions"⟩ =>
                  { explanation := "与守则分别核对，不等同于法律。", value := .term conventions }
      , { description := "城乡群众只限定本组途径。此处查询制定、执行中任一项是否命中，不证明两项均已完成。",
          formalization := fun node =>
            model_phrase root_field communityMeasures :
              (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (communityContext, enact, implement, codeOrConvention) =>
                communityContext.and ((enact.or implement).and codeOrConvention)) =>
            model_phrase root_field communityFor :
              ((ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                List (ObjectId × ObjectId × FactStatus)) :=
              (fun context conduct => [buildCivicCulture.enact, buildCivicCulture.implement].flatMap fun action =>
                [buildCivicCulture.codes, buildCivicCulture.conventions].map fun object =>
                  (action, object, (context buildCivicCulture.urbanRuralCommunities).and (conduct action object))) =>
            model_phrase communityForContext :
              ((ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → List (ObjectId × ObjectId × FactStatus)) :=
              (fun belongs conduct =>
                let context := fun id => if id == buildCivicCulture.urbanRuralCommunities then
                  belongs buildCivicCulture.urbanRural buildCivicCulture.scopeDiversity
                    buildCivicCulture.localScope buildCivicCulture.participants else .negated
                communityFor context conduct) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜加强社会主义精神文明的建设
    | VERB
      | VERB "加强" =>
          model_word strengthen : ObjectId := ⟨"cn.constitution.art24.strengthenCivilization"⟩ =>
            { explanation := "两组手段均指向加强建设。", value := .term strengthen }
      -- AI 层级原文：名词短语｜社会主义精神文明的建设
      | NOUN
        -- AI 层级原文：名词短语·修饰｜社会主义精神文明的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜社会主义精神文明
          | NOUN export_term spiritualCivilizationTerm
            | NOUN "社会主义" =>
                model_word socialistCharacter : ObjectId := stateNature.ideology =>
                  { explanation := "限定精神文明的社会主义性质。", value := .term socialistCharacter }
            | NOUN "精神" =>
                model_word spiritual : ObjectId := ⟨"cn.constitution.art24.spiritualAspect"⟩ =>
                  { explanation := "与其他非此项文明目标有别。", value := .term spiritual }
            | NOUN "文明" =>
                model_word spiritualCivilization : ObjectId := ⟨"cn.constitution.art24.spiritualCivilization"⟩ =>
                    { explanation := "本款所述建设目标。", value := .term spiritualCivilization }
          | PART "的"
        | NOUN "建设" =>
            model_word construction : ObjectId := ⟨"cn.constitution.art24.civilizationConstruction"⟩ =>
              { explanation := "是加强的宾语，也是前两组活动的共同制度目标。", value := .term construction }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := .duty =>
            model_phrase root_field educationFor :
              (FactStatus → (ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
              (fun scope evidence =>
                [buildCivicCulture.ideals, buildCivicCulture.ethics, buildCivicCulture.culture,
                 buildCivicCulture.discipline, buildCivicCulture.legalEducation].map fun topic =>
                  (topic, scope.and (evidence topic))) =>
            model_phrase educationMeasuresFor :
              (FactStatus → OrgId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                List (ObjectId × FactStatus)) :=
              (fun scope who evidence =>
                let inScope := if who == buildCivicCulture.state then scope else .negated
                [(buildCivicCulture.ideals, buildCivicCulture.idealEducation),
                 (buildCivicCulture.ethics, buildCivicCulture.ethicsEducation),
                 (buildCivicCulture.culture, buildCivicCulture.culturalEducation),
                 (buildCivicCulture.discipline, buildCivicCulture.sharedEducation),
                 (buildCivicCulture.legalEducation, buildCivicCulture.sharedEducation)].map
                   fun (topic, program) => (topic, inScope.and
                     (evidence buildCivicCulture.popularize program topic))) =>
            model_phrase constructionPurpose :
              (ObjectId × ObjectId × ObjectId × ObjectId × ObjectId) :=
              (buildCivicCulture.strengthen, buildCivicCulture.construction,
                buildCivicCulture.spiritualCivilization, buildCivicCulture.socialistCharacter,
                buildCivicCulture.spiritual) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德，在人民中进行爱国主义、集体主义和国际主义、共产主义的教育，进行辩证唯物主义和历史唯物主义的教育，反对资本主义的、封建主义的和其他的腐朽思想。
  | S civicAdvocacy source
      (open civicAdvocacy in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 24 2 0
            return {
              source := source
              methods := [.literal]
              conclusion := "国家提倡公德、开展教育并反对腐朽思想；2018 年在同一句增列核心价值观的倡导。"
              scopeNote := "各项均是国家政策职责，反对某种思想的表述不直接设定个人禁令或制裁。"
            },
         fun edition tree => do
            let state ← (tree.boundWordValueAt ⟨`state, .sentence⟩ "国家" state).join
            let values ← tree.boundWordValueAt ⟨`coreValues, .nominal⟩ "价值观" coreValues
            let opposition ← (tree.boundWordValueAt ⟨`opposition, .predicate⟩ "反对" opposition).join
            let civicVirtue ← (tree.boundWordValueAt ⟨`civicVirtue, .nominal⟩ "公德" civicVirtue).join
            let publicEducation ← (tree.boundWordValueAt ⟨`publicEducation, .predicate⟩ "进行" publicEducation).join
            let materialistEducation ←
              (tree.boundWordValueAt ⟨`materialistEducation, .predicate⟩ "进行" materialistEducation).join
            let corruptThought ← (tree.boundWordValueAt ⟨`corruptThought, .nominal⟩ "思想" corruptThought).join
            let patriotic ← (tree.boundWordValueAt ⟨`patriotism, .coordination⟩ "爱国主义" patriotism).join
            let groups ← (tree.boundWordValueAt ⟨`collectivism, .coordination⟩ "集体主义" collectivism).join
            let international ← (tree.boundWordValueAt ⟨`internationalism, .coordination⟩ "国际主义"
              internationalism).join
            let communist ← (tree.boundWordValueAt ⟨`communism, .coordination⟩ "共产主义" communism).join
            let dialectic ← (tree.boundWordValueAt ⟨`dialectical, .nominal⟩ "唯物主义" dialectical).join
            let history ← (tree.boundWordValueAt ⟨`historical, .nominal⟩ "唯物主义" historical).join
            let advocate ← tree.boundWordValueAt ⟨`advocate, .predicate⟩ "倡导" advocate
            let modern := (editionFamily.recordedFrom articleEditionDefaults.windows .amended2018).contains edition
            guard (values.isSome == modern && advocate.isSome == modern)
            return (state, values, opposition, fun (actor : OrgId) =>
              if actor == state then
                values.toList.map (fun value => (.purpose, value)) ++
                [(.purpose, civicVirtue), (.duty, publicEducation), (.duty, materialistEducation),
                  (opposition, corruptThought)]
              else [], [(publicEducation, [patriotic, groups, international, communist]),
                (materialistEducation, [dialectic, history])])⟩)
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "本句中的倡导、教育与反对等均为国家政策层面的事项。",
            value := .term state }
    -- AI 层级原文：动词短语｜提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德，在人民中进行爱国主义、集体主义和国际主义、共产主义的教育，进行辩证唯物主义和历史唯物主义的教育，反对资本主义的、封建主义的和其他的腐朽思想
    | VERB
      | ([node_version retained_from .enacted1982 through .amended2004 absent,
          node_version retained_from .amended2018 =>
            -- AI 层级原文：动词短语｜倡导社会主义核心价值观，
            (| VERB
              | VERB "倡导" =>
                  model_word advocate : ObjectId := ⟨"cn.constitution.art24.advocateCoreValues"⟩ at_slot ⟨`advocate, .predicate⟩ =>
                    { explanation := "2018 年新加的行为，不替换各版共有的提倡公德。", value := .term advocate }
              -- AI 层级原文：名词短语｜社会主义核心价值观
              | NOUN
                | NOUN "社会主义" =>
                    model_word valuesIdeology : ObjectId := stateNature.ideology =>
                      { explanation := "限定本句所倡导的价值观。", value := .term valuesIdeology }
                | ADJ "核心" =>
                    model_word coreCharacter : ObjectId := ⟨"cn.constitution.art24.coreCharacter"⟩ =>
                      { explanation := "限定价值观的层级，不指代整款其余教育活动。", value := .term coreCharacter }
                | NOUN "价值观" =>
                    model_word coreValues : ObjectId := ⟨"cn.constitution.art24.coreValues"⟩
                      at_slot ⟨`coreValues, .nominal⟩ =>
                        { explanation := "2018 年增加的倡导对象，不是对之前各版的回填。"
                          value := .term coreValues }
                , { formalization := fun node => export_term coreValuesTerm => node }
              | PUNCT "，")])
      -- AI 层级原文：动词短语｜提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德
      | VERB
        | VERB "提倡" =>
            model_word promoteVirtue : ObjectId := ⟨"cn.constitution.art24.promoteCivicVirtue"⟩ =>
              { explanation := "只表示提倡，不施加处罚。", value := .term promoteVirtue }
        -- AI 层级原文：名词短语｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德
        | NOUN
          -- AI 层级原文：动词短语·修饰｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜爱祖国
            | VERB
              | VERB "爱" =>
                  model_word loveCountry : ObjectId := ⟨"cn.constitution.art24.civicCare"⟩ =>
                    { explanation := "本支公德的行为，指向祖国。", value := .term loveCountry }
              | NOUN "祖国" =>
                  model_word homeland : ObjectId := ⟨"cn.constitution.art24.homeland"⟩ =>
                    { explanation := "独立的公德指向。", value := .term homeland }
            | PUNCT "、"
            -- AI 层级原文：动词短语｜爱人民
            | VERB .conj
              | VERB "爱" =>
                  model_word lovePeople : ObjectId := ⟨"cn.constitution.art24.civicCare"⟩ =>
                    { explanation := "相同词仍须记录本处的对象人民。", value := .term lovePeople }
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm =>
                    model_word peopleCareTarget : ObjectId := ⟨"cn.constitution.art24.peopleCareTarget"⟩ =>
                        { explanation := "本支以人民为公德的对象。", value := .term peopleCareTarget }
            | PUNCT "、"
            -- AI 层级原文：动词短语｜爱劳动
            | VERB .conj
              | VERB "爱" =>
                  model_word loveWork : ObjectId := ⟨"cn.constitution.art24.civicCare"⟩ =>
                    { explanation := "作用于本支的劳动。", value := .term loveWork }
              | NOUN "劳动" =>
                  model_word labor : ObjectId := ⟨"cn.constitution.art24.labor"⟩ =>
                    { explanation := "独立于爱科学的对象。", value := .term labor }
            | PUNCT "、"
            -- AI 层级原文：动词短语｜爱科学
            | VERB .conj
              | VERB "爱" =>
                  model_word loveScience : ObjectId := ⟨"cn.constitution.art24.civicCare"⟩ =>
                    { explanation := "作用于本支的科学。", value := .term loveScience }
              | NOUN "科学" =>
                  model_word science : ObjectId := ⟨"cn.constitution.art24.science"⟩ =>
                    { explanation := "本处是提倡爱科学，不是奖励研究成果。", value := .term science }
            | PUNCT "、"
            -- AI 层级原文：动词短语｜爱社会主义
            | VERB .conj
              | VERB "爱" =>
                  model_word loveSocialism : ObjectId := ⟨"cn.constitution.art24.civicCare"⟩ =>
                    { explanation := "作用于本支的社会主义。", value := .term loveSocialism }
              | NOUN "社会主义" =>
                  model_word socialism : ObjectId := stateNature.ideology =>
                    { explanation := "第五项公德的对象。", value := .term socialism }
            | PART "的"
          | NOUN "公德" =>
              model_word civicVirtue : ObjectId := ⟨"cn.constitution.art24.civicVirtue"⟩
                at_slot ⟨`civicVirtue, .nominal⟩ =>
                  { explanation := "此项是国家提倡的公德，不产生个人制裁。", value := .term civicVirtue }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜在人民中进行爱国主义、集体主义和国际主义、共产主义的教育
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜在人民中
        | ADP .adjunction
          | ADP "在"
          | NOUN "人民" =>
              use_term popularSovereignty.peopleTerm => ClauseTree.writtenToken .NOUN spelling
          | ADP "中"
        | VERB "进行" =>
            model_word publicEducation : ObjectId := ⟨"cn.constitution.art24.publicEducation"⟩
              at_slot ⟨`publicEducation, .predicate⟩ =>
                { explanation := "在人民中开展本组教育内容。", value := .term publicEducation }
        -- AI 层级原文：名词短语｜爱国主义、集体主义和国际主义、共产主义的教育
        | NOUN
          -- AI 层级原文：名词短语·修饰｜爱国主义、集体主义和国际主义、共产主义的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜爱国主义、集体主义和国际主义、共产主义
            | NOUN
              | NOUN "爱国主义" =>
                  model_word patriotism : ObjectId := ⟨"cn.constitution.art24.patriotism"⟩
                    at_slot ⟨`patriotism, .coordination⟩ =>
                      { explanation := "本组教育内容之一，不是个人行为禁令。", value := .term patriotism }
              | PUNCT "、"
              -- AI 层级原文：名词短语｜集体主义和国际主义
              | NOUN .conj
                | NOUN "集体主义" =>
                    model_word collectivism : ObjectId := ⟨"cn.constitution.art24.collectivism"⟩
                      at_slot ⟨`collectivism, .coordination⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。", value := .term collectivism }
                | CCONJ "和"
                | NOUN "国际主义" .conj =>
                    model_word internationalism : ObjectId := ⟨"cn.constitution.art24.internationalism"⟩
                      at_slot ⟨`internationalism, .coordination⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。", value := .term internationalism }
              | PUNCT "、"
              | NOUN "共产主义" .conj =>
                  model_word communism : ObjectId := ⟨"cn.constitution.art24.communism"⟩
                    at_slot ⟨`communism, .coordination⟩ =>
                      { explanation := "本组教育内容之一，不是个人行为禁令。", value := .term communism }
            | PART "的"
          | NOUN "教育" =>
              model_word publicProgram : ObjectId := ⟨"cn.constitution.art24.publicEducationProgram"⟩ =>
                { explanation := "与四类教育内容共用。", value := .term publicProgram }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜进行辩证唯物主义和历史唯物主义的教育
      | VERB .conj
        | VERB "进行" =>
            model_word materialistEducation : ObjectId := ⟨"cn.constitution.art24.materialistEducation"⟩
              at_slot ⟨`materialistEducation, .predicate⟩ =>
                { explanation := "另一组教育，不把思想政策当作处罚依据。", value := .term materialistEducation }
        -- AI 层级原文：名词短语｜辩证唯物主义和历史唯物主义的教育
        | NOUN
          -- AI 层级原文：名词短语·修饰｜辩证唯物主义和历史唯物主义的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜辩证唯物主义和历史唯物主义
            | NOUN
              -- AI 层级原文：名词短语｜辩证唯物主义
              | NOUN
                | ADJ "辩证" =>
                    model_word dialecticalAspect : ObjectId := ⟨"cn.constitution.art24.dialecticalAspect"⟩ at_slot ⟨`dialecticalAspect, .nominal⟩ =>
                      { explanation := "限定第一种唯物主义教育内容。", value := .term dialecticalAspect }
                | NOUN "唯物主义" =>
                    model_word dialectical : ObjectId := ⟨"cn.constitution.art24.dialectical"⟩
                      at_slot ⟨`dialectical, .nominal⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。", value := .term dialectical }
              | CCONJ "和"
              -- AI 层级原文：名词短语｜历史唯物主义
              | NOUN .conj
                | NOUN "历史" =>
                    model_word historicalAspect : ObjectId := ⟨"cn.constitution.art24.historicalAspect"⟩ at_slot ⟨`historicalAspect, .nominal⟩ =>
                      { explanation := "限定另一种内容。", value := .term historicalAspect }
                | NOUN "唯物主义" =>
                    model_word historical : ObjectId := ⟨"cn.constitution.art24.historical"⟩
                      at_slot ⟨`historical, .nominal⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。", value := .term historical }
            | PART "的"
          | NOUN "教育" =>
              model_word materialistProgram : ObjectId := ⟨"cn.constitution.art24.materialistProgram"⟩ =>
                { explanation := "与前组的内容分开。", value := .term materialistProgram }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜反对资本主义的、封建主义的和其他的腐朽思想
      | VERB .conj
        | VERB "反对" =>
            model_word opposition : NKind := .purpose at_slot ⟨`opposition, .predicate⟩ =>
              { explanation := "政策性反对不等于具体禁止某个人做某事，也不产生处罚依据。",
                value := .term opposition }
        -- AI 层级原文：名词短语｜资本主义的、封建主义的和其他的腐朽思想
        | NOUN
          -- AI 层级原文：名词短语·修饰｜资本主义的、封建主义的和其他的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜资本主义的
            | NOUN
              | NOUN "资本主义" =>
                  model_word capitalist : ObjectId := ⟨"cn.constitution.art24.capitalistThoughtAspect"⟩ =>
                    { explanation := "限定思想，不直接判定某人的行为。", value := .term capitalist }
              | PART "的"
            | PUNCT "、"
            -- AI 层级原文：名词短语｜封建主义的
            | NOUN .conj
              | NOUN "封建主义" =>
                  model_word feudal : ObjectId := ⟨"cn.constitution.art24.feudalThoughtAspect"⟩ =>
                    { explanation := "另一个政策反对类别，不直接处罚个人。", value := .term feudal }
              | PART "的"
            | CCONJ "和"
            -- AI 层级原文：名词短语｜其他的
            | NOUN .conj
              | ADJ "其他" =>
                  model_word remainingThought : ObjectId := ⟨"cn.constitution.art24.otherThoughtAspect"⟩ =>
                    { explanation := "开放的其他类别，仍受腐朽一词限定。", value := .term remainingThought }
              | PART "的"
          | ADJ "腐朽" =>
              model_word corrupt : ObjectId := ⟨"cn.constitution.art24.corruptCharacter"⟩ =>
                { explanation := "同时限定列举内容，不能按标签自动判定。", value := .term corrupt }
          | NOUN "思想" =>
              model_word corruptThought : ObjectId := ⟨"cn.constitution.art24.corruptThought"⟩
                at_slot ⟨`corruptThought, .nominal⟩ =>
                  { explanation := "反对的对象，不凭思想名称推出对个人的禁令。", value := .term corruptThought }
    | PUNCT "。"

open civicAdvocacy in
/-- Read policy evidence only after the selected edition has established the
exact retained clause. All values and topics below come from that clause's
typed source nodes, not from a second list of policy or prohibition rules. -/
def civicPolicyEvidenceAt (edition : Edition) (actor : OrgId)
    (evidence : ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List (NKind × ObjectId × FactStatus)) :=
  (modelAt edition).map fun value =>
    let (state, values, opposition, _, education) := value.expected
    if actor == state then
      values.toList.map (fun object => (NKind.purpose, object, evidence advocate object coreCharacter)) ++
      [(loveCountry, homeland), (lovePeople, peopleCareTarget), (loveWork, labor),
       (loveScience, science), (loveSocialism, socialism)].map
        (fun (action, object) => (NKind.purpose, object, evidence promoteVirtue object action)) ++
      education.flatMap (fun (action, subjects) =>
        let program := if action == publicEducation then publicProgram else materialistProgram
        subjects.map (fun subject => (NKind.duty, subject, evidence action program subject))) ++
      [capitalist, feudal, remainingThought].map
        (fun subject => (opposition, subject, evidence corruptThought subject corrupt))
    else []

end CnLaw.Semantics.Constitution.CivicEducation

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«024-CivicEducation»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.CivicEducation

private def sentences := article24.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def civic := buildCivicCulture.model.expected
#guard civic.modality == .duty
#guard civic.communityMeasures (.established, .established, .negated, .established) == .established
#guard civic.communityMeasures (.established, .negated, .established, .established) == .established
#guard civic.communityMeasures (.undetermined, .established, .established, .established) == .undetermined

#guard (civicAdvocacy.modelAt .amended2004).any (fun m => m.expected.2.1.isNone && m.expected.2.2.1 == .purpose)
#guard (civicAdvocacy.modelAt .amended2018).any (fun m =>
  m.expected.2.1 == some civicAdvocacy.coreValues && m.expected.2.2.1 == .purpose)

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2].all fun p =>
      let rs := sentences.filter (fun row => row.source.provision.edition == ref.key &&
        row.source.provision.paragraph == toString p)
      (sourceAt? ref 24 p).any fun src =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

#guard (civic.educationFor .established (fun word =>
  if word == buildCivicCulture.discipline then .established else .undetermined)) ==
  [(buildCivicCulture.ideals, .undetermined), (buildCivicCulture.ethics, .undetermined),
   (buildCivicCulture.culture, .undetermined), (buildCivicCulture.discipline, .established),
   (buildCivicCulture.legalEducation, .undetermined)]
#guard (civic.communityFor (fun id => if id == buildCivicCulture.urbanRuralCommunities then .established else .negated)
  (fun a o => if a == buildCivicCulture.enact && o == buildCivicCulture.conventions then .established
    else .undetermined)).filter (fun row => row.2.2 == .established) ==
  [(buildCivicCulture.enact, buildCivicCulture.conventions, .established)]

private def policies (e : Edition) :=
  (civicAdvocacy.modelAt e).map fun m => m.expected.2.2.2.1 civicAdvocacy.state

#guard (policies .amended2004).any (fun rows => !(rows.any (·.2 == civicAdvocacy.coreValues)))
#guard (policies .amended2018).any (fun rows =>
  rows.contains (.purpose, civicAdvocacy.coreValues) &&
  rows.contains (.purpose, civicAdvocacy.corruptThought) &&
  rows.all (fun row => row.1 != .prohibition && row.1 != .penalty))
#guard (civicAdvocacy.modelAt .amended2018).any (fun m => m.expected.2.2.2.2 ==
  [(civicAdvocacy.publicEducation, [civicAdvocacy.patriotism, civicAdvocacy.collectivism,
    civicAdvocacy.internationalism, civicAdvocacy.communism]),
   (civicAdvocacy.materialistEducation, [civicAdvocacy.dialectical, civicAdvocacy.historical])])

#guard !(civicAdvocacy.termOccurrencesAt .amended2004).any (·.spelling == "社会主义核心价值观")
#guard (civicAdvocacy.termOccurrencesAt .amended2018).any (fun e =>
  e.declaresTerm && e.spelling == "社会主义核心价值观")

private def eraseCoreValueModel (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let changed := match label with
      | .terminal cate token =>
        if token.text == "价值观" then .terminal { cate with tokenLayout := .token, anchor := none } token
        else label
      | _ => label
    RoseTree.node changed children
#guard ((civicAdvocacy.retainedSyntax .amended2018).join).any fun tree =>
  let bad := eraseCoreValueModel tree
  (tree.components.map (·.text)) == (bad.components.map (·.text)) &&
  (civicAdvocacy.retainedSource.evaluate .amended2018 bad).isNone

#guard (buildCivicCulture.educationMeasuresFor .established buildCivicCulture.state
    (fun action school subject =>
      if action == buildCivicCulture.popularize && school == buildCivicCulture.sharedEducation &&
        subject == buildCivicCulture.legalEducation then .undetermined else .established)).filter
      (·.2 == .undetermined) == [(buildCivicCulture.legalEducation, .undetermined)]
#guard (buildCivicCulture.communityForContext
    (fun rural diversity bounds group =>
      if rural == buildCivicCulture.urbanRural && diversity == buildCivicCulture.scopeDiversity &&
        bounds == buildCivicCulture.localScope && group == buildCivicCulture.participants
        then .established else .negated)
    (fun action kind =>
      if action == buildCivicCulture.implement && kind == buildCivicCulture.conventions
      then .established else .negated)).filter (·.2.2 == .established)
  == [(buildCivicCulture.implement, buildCivicCulture.conventions, .established)]

private def detailedCivic (edition : Edition) :=
  civicPolicyEvidenceAt edition civicAdvocacy.state (fun action object property =>
      if action == civicAdvocacy.advocate && object == civicAdvocacy.coreValues &&
        property == civicAdvocacy.coreCharacter then .established
      else if action == civicAdvocacy.corruptThought && object == civicAdvocacy.feudal &&
        property == civicAdvocacy.corrupt then .undetermined else .negated)

#guard (detailedCivic .amended2004).any
  (fun all => !(all.any (fun row => row.2.1 == civicAdvocacy.coreValues)))
#guard (detailedCivic .amended2018).any
  (fun all => all.contains (.purpose, civicAdvocacy.coreValues, .established) &&
    all.contains (.purpose, civicAdvocacy.feudal, .undetermined) &&
    all.all (fun row => row.1 != .prohibition && row.1 != .penalty))

private def unbindCivicWord (key : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal category token =>
        if category.anchor.any (·.slot == key) then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else label
      | other => other
    RoseTree.node result children
#guard ((civicAdvocacy.retainedSyntax .amended2018).join).any fun original =>
  let changed := unbindCivicWord `advocate original
  (changed.components.map (·.text)) == (original.components.map (·.text)) &&
    (civicAdvocacy.retainedSource.evaluate .amended2018 changed).isNone
CNLAW-END-TESTS -/
