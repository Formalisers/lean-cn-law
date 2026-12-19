import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-!
# 宪法总纲：科学技术发展、普及与奖励

国家的三项职责分别指向科学事业、知识普及和成果奖励。
本条列出奖励对象类别，并不设立某一奖项、直接确认个人获奖资格或指定颁奖机关。
-/
namespace CnLaw.Semantics.Constitution.ScienceAndTechnology

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article20
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家发展自然科学和社会科学事业，普及科学和技术知识，奖励科学研究成果和技术发明创造。
  | S scienceAndTechnology source 20 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "发展、普及及奖励的共同规范主体；现实中的执行机关须另有法源。",
            value := .term state }
    -- AI 层级原文：动词短语｜发展自然科学和社会科学事业，普及科学和技术知识，奖励科学研究成果和技术发明创造
    | VERB
      -- AI 层级原文：动词短语｜发展自然科学和社会科学事业
      | VERB
        | VERB "发展" =>
            model_word developScience : ObjectId := ⟨"cn.constitution.art20.developScience"⟩ =>
              { explanation := "发展自然科学与社会科学事业。", value := .term developScience }
        -- AI 层级原文：名词短语｜自然科学和社会科学事业
        | NOUN
          -- AI 层级原文：名词短语·修饰｜自然科学和社会科学
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜自然科学
            | NOUN export_term naturalScienceTerm
              | ADJ "自然" =>
                  model_word nature : ObjectId := ⟨"cn.constitution.art20.nature"⟩ =>
                    { explanation := "限定自然科学领域，不包括另一支社会科学。", value := .term nature }
              | NOUN "科学" =>
                  model_word naturalScience : ObjectId := ⟨"cn.constitution.art20.naturalScience"⟩ =>
                    { explanation := "发展对象之一，与社会科学共享中心词「事业」。",
                      value := .term naturalScience }
            | CCONJ "和"
            -- AI 层级原文：名词短语｜社会科学
            | NOUN .conj export_term socialScienceTerm
              | ADJ "社会" =>
                  model_word society : ObjectId := ⟨"cn.constitution.art20.society"⟩ =>
                    { explanation := "限定社会科学领域，事业的中心词与自然科学共享。", value := .term society }
              | NOUN "科学" =>
                  model_word socialScience : ObjectId := ⟨"cn.constitution.art20.socialScience"⟩ =>
                    { explanation := "另一发展领域，不与自然科学等义。", value := .term socialScience }
          | NOUN "事业" =>
              model_word undertaking : ObjectId := ⟨"cn.constitution.art20.undertaking"⟩ =>
                { explanation := "国家发展的是两种科学事业，不是任意成果或知识。", value := .term undertaking }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜普及科学和技术知识
      | VERB .conj
        | VERB "普及" =>
            model_word popularizeKnowledge : ObjectId := ⟨"cn.constitution.art20.popularizeKnowledge"⟩ =>
              { explanation := "普及科学与技术两类知识。", value := .term popularizeKnowledge }
        -- AI 层级原文：名词短语｜科学和技术知识
        | NOUN
          -- AI 层级原文：名词短语·修饰｜科学和技术
          | NOUN .adjunction
            | NOUN "科学" =>
                model_word scienceKnowledge : ObjectId := ⟨"cn.constitution.art20.scienceKnowledge"⟩ =>
                  { explanation := "科学知识是普及对象，不限于前半句的某一个学科。",
                    value := .term scienceKnowledge }
            | CCONJ "和"
            | NOUN "技术" .conj =>
                model_word technicalKnowledge : ObjectId := ⟨"cn.constitution.art20.technicalKnowledge"⟩ =>
                  { explanation := "技术与科学共享中心词「知识」，不把知识当作获奖成果。",
                    value := .term technicalKnowledge }
          | NOUN "知识" =>
              model_word knowledge : ObjectId := ⟨"cn.constitution.art20.knowledge"⟩ =>
                { explanation := "科学和技术皆限定知识，不等同于成果奖励。", value := .term knowledge }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜奖励科学研究成果和技术发明创造
      | VERB .conj
        | VERB "奖励" =>
            model_word awardPolicy :
              (CnLaw.RulePair.Rule FactStatus NKind FactStatus) :=
              { applies := id, blocked := fun _ => .negated, effect := .duty } =>
                { explanation := "本句规定国家奖励职责，不直接决定个案授奖或奖项金额。",
                  value := .term awardPolicy }
        -- AI 层级原文：名词短语｜科学研究成果和技术发明创造
        | NOUN
          -- AI 层级原文：名词短语｜科学研究成果
          | NOUN export_term researchResultTerm
            -- AI 层级原文：名词短语·修饰｜科学研究
            | NOUN .adjunction
              | NOUN "科学" =>
                  model_word science : ObjectId := ⟨"cn.constitution.art20.science"⟩ =>
                    { explanation := "限定研究的科学性质。", value := .term science }
              | NOUN "研究" =>
                  model_word research : ObjectId := ⟨"cn.constitution.art20.research"⟩ =>
                    { explanation := "与成果构成来源关系，不凭有活动就认定有成果。", value := .term research }
            | NOUN "成果" =>
                model_word researchResult : ObjectId := ⟨"cn.constitution.art20.researchResult"⟩ =>
                  { explanation := "奖励对象之一，具体成果须另证。", value := .term researchResult }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜技术发明创造
          | NOUN .conj export_term technicalInventionTerm
            | NOUN "技术" =>
                model_word technicalCharacter : ObjectId := ⟨"cn.constitution.art20.technicalCharacter"⟩ =>
                  { explanation := "限定发明创造的技术方面。", value := .term technicalCharacter }
            -- AI 层级原文：名词短语｜发明创造
            | NOUN
              | NOUN "发明" =>
                  model_word inventiveCharacter : ObjectId := ⟨"cn.constitution.art20.inventiveCharacter"⟩ =>
                    { explanation := "是发明创造短语的一部分，不单设另一奖励项目。", value := .term inventiveCharacter }
              | NOUN "创造" =>
                  model_word invention : ObjectId := ⟨"cn.constitution.art20.invention"⟩ =>
                    { explanation := "第二类奖励对象，不要求同时属于研究成果。", value := .term invention }
          , { description := "两类奖励对象并列：科学研究成果、技术发明创造；未确定属于其中一类时保留未知。" }
      , { description := "发展事业、普及知识和奖励成果分开；一个目标的证据不替代另一个。"
          formalization := fun node =>
            model_phrase root_field policyTargets : (OrgId → List (NKind × ObjectId × ObjectId)) :=
              (fun who => if who == scienceAndTechnology.state then
                [(.duty, scienceAndTechnology.developScience, scienceAndTechnology.naturalScience),
                 (.duty, scienceAndTechnology.developScience, scienceAndTechnology.socialScience),
                 (.duty, scienceAndTechnology.popularizeKnowledge, scienceAndTechnology.scienceKnowledge),
                 (.duty, scienceAndTechnology.popularizeKnowledge, scienceAndTechnology.technicalKnowledge)] else []) =>
            model_phrase root_field awardScope :
              (FactStatus → OrgId → (ObjectId → FactStatus) → FactStatus × NKind) :=
              (fun scope who classify =>
                let award := scienceAndTechnology.awardPolicy
                (award.activeStatus
                  (if who == scienceAndTechnology.state then
                     scope.and ((classify scienceAndTechnology.researchResult).or
                       (classify scienceAndTechnology.invention)) else .negated),
                 award.effect)) =>
            model_phrase detailedPolicy :
              (OrgId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                List (NKind × ObjectId × ObjectId × FactStatus)) :=
              (fun who observe =>
                (policyTargets who).map fun (kind, act, object) =>
                  let facets := if object == scienceAndTechnology.naturalScience then
                    [scienceAndTechnology.undertaking, scienceAndTechnology.nature]
                    else if object == scienceAndTechnology.socialScience then
                      [scienceAndTechnology.undertaking, scienceAndTechnology.society]
                    else [scienceAndTechnology.knowledge]
                  (kind, act, object, facets.foldl
                    (fun evidence facet => evidence.and (observe act object facet)) .established)) =>
            model_phrase awardForObject :
              (FactStatus → OrgId → ObjectId →
                (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus × NKind) :=
              (fun scope who object category ground =>
                let evidence := fun candidate =>
                  if candidate == scienceAndTechnology.researchResult then
                    (category object candidate).and ((ground object candidate scienceAndTechnology.science).and
                      (ground object candidate scienceAndTechnology.research))
                  else if candidate == scienceAndTechnology.invention then
                    (category object candidate).and (ground object candidate scienceAndTechnology.technicalCharacter)
                  else .negated
                awardScope scope who evidence) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ScienceAndTechnology

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«020-ScienceAndTechnology»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Semantics.Constitution CnLaw.Objects
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.ScienceAndTechnology

private def sentences := article20.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

private def model := scienceAndTechnology.model.expected
#guard scienceAndTechnology.naturalScience != scienceAndTechnology.socialScience
#guard scienceAndTechnology.scienceKnowledge != scienceAndTechnology.technicalKnowledge
#guard scienceAndTechnology.awardPolicy.effect == .duty
#guard scienceAndTechnology.awardPolicy.activeStatus .undetermined == .undetermined

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    let rs := sentences.filter (fun row => row.source.provision.edition == ref.key)
    (sourceAt? ref 20 1).any fun src =>
      !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

#guard model.policyTargets scienceAndTechnology.state ==
  [(.duty, scienceAndTechnology.developScience, scienceAndTechnology.naturalScience),
   (.duty, scienceAndTechnology.developScience, scienceAndTechnology.socialScience),
   (.duty, scienceAndTechnology.popularizeKnowledge, scienceAndTechnology.scienceKnowledge),
   (.duty, scienceAndTechnology.popularizeKnowledge, scienceAndTechnology.technicalKnowledge)]

private def awardScope (research invention : FactStatus) :=
  model.awardScope .established scienceAndTechnology.state
    (fun id => if id == scienceAndTechnology.researchResult then research
      else if id == scienceAndTechnology.invention then invention else .negated)

#guard awardScope .established .negated == (.established, .duty)
#guard awardScope .negated .established == (.established, .duty)
#guard awardScope .negated .undetermined == (.undetermined, .duty)
#guard awardScope .negated .negated == (.negated, .duty)
#guard model.awardScope .established scienceAndTechnology.state
  (fun id => if id == scienceAndTechnology.technicalKnowledge then .established else .negated)
  == (.negated, .duty)

#guard ["自然科学", "社会科学", "科学研究成果", "技术发明创造"].all fun spelling =>
  scienceAndTechnology.termEntries.any (fun e => e.declaresTerm && e.spelling == spelling &&
    e.source.provision.edition == "1982-12-04")

#guard (scienceAndTechnology.detailedPolicy scienceAndTechnology.state (fun _ _ property =>
    if property == scienceAndTechnology.knowledge then .undetermined else .established)).map (·.2.2.2)
  == [.established, .established, .undetermined, .undetermined]

private def documentedResult : ObjectId := ⟨"case.research-result"⟩
private def otherResearch : ObjectId := ⟨"case.unrelated-result"⟩
private def resultOn (corroborated : ObjectId) (research : FactStatus) :=
  scienceAndTechnology.awardForObject .established scienceAndTechnology.state documentedResult
    (fun id category => if id == documentedResult && category == scienceAndTechnology.researchResult
      then .established else .negated)
    (fun id category facet =>
      if id != corroborated || category != scienceAndTechnology.researchResult then .negated
      else if facet == scienceAndTechnology.research then research else .established)

#guard resultOn documentedResult .established == (.established, .duty)
#guard resultOn documentedResult .undetermined == (.undetermined, .duty)
#guard resultOn otherResearch .established == (.negated, .duty)
CNLAW-END-TESTS -/
