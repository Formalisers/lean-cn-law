import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«020-ScienceAndTechnology»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«022-CultureAndHeritage»

/-!
# 宪法第二章：科学文化自由与对创造性工作的鼓励和帮助

前句的活动自由不以证明工作有益于人民为前提。后句的「有益于人民」
限定创造性工作，不是对公民本人的附加分类。「鼓励」与「帮助」均
须输出；相关领域及有益性、创造性必须对应同一公民的同一工作。
-/
namespace CnLaw.Semantics.Constitution.CreativeFreedom

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.StateInstitutions
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.Education
open CnLaw.Semantics.Constitution.ScienceAndTechnology
open CnLaw.Semantics.Constitution.CultureAndHeritage

structure CreativeWorkKey where
  citizen : ObjectId
  work : ObjectId
  deriving DecidableEq

formalized_article article47
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民有进行科学研究、文学艺术创作和其他文化活动的自由。
  | S culturalFreedoms source 47 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word root_field citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "复用宪法中的公民身份，不把从事特定工作当作国籍标准。", value := .term citizen }
    -- AI 层级原文：动词短语｜有进行科学研究、文学艺术创作和其他文化活动的自由
    | VERB
      | VERB "有" =>
          model_word has : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
            { explanation := "公民具备本句自由；不另要求取得鼓励帮助。", value := .term has }
      -- AI 层级原文：名词短语｜进行科学研究、文学艺术创作和其他文化活动的自由
      | NOUN
        -- AI 层级原文：动词短语·修饰｜进行科学研究、文学艺术创作和其他文化活动的
        | VERB .adjunction
          | VERB "进行" =>
              model_word undertake : ObjectId := ⟨"cn.constitution.art47.undertake"⟩ =>
                { explanation := "涵盖分别列出的活动，不等同于活动已经发生。", value := .term undertake }
          -- AI 层级原文：名词短语｜科学研究、文学艺术创作和其他文化活动
          | NOUN
            -- AI 层级原文：名词短语｜科学研究
            | NOUN
              | NOUN "科学" =>
                  model_word science : ObjectId := scienceAndTechnology.science =>
                    { explanation := "沿用第二十条的科学领域。", value := .term science }
              | NOUN "研究" =>
                  model_word research : ObjectId := scienceAndTechnology.research =>
                    { explanation := "研究不同于其结果；这里保护进行研究的自由。", value := .term research }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜文学艺术创作
            | NOUN .conj
              | NOUN "文学" =>
                  model_word literature : ObjectId := developCulture.literature =>
                    { explanation := "与艺术共用创作中心语。", value := .term literature }
              | NOUN "艺术" =>
                  model_word art : ObjectId := developCulture.art =>
                    { explanation := "与文学并列。", value := .term art }
              | NOUN "创作" =>
                  model_word creation : ObjectId := ⟨"cn.constitution.art47.creation"⟩ =>
                    { explanation := "文学艺术创作是单列的自由。", value := .term creation }
            | CCONJ "和"
            -- AI 层级原文：名词短语｜其他文化活动
            | NOUN .conj
              | DET "其他"
              | NOUN "文化" =>
                  model_word culture : ObjectId := developCulture.culturalDomain =>
                    { explanation := "限定剩余活动是文化活动。", value := .term culture }
              | NOUN "活动" =>
                  model_word otherCulturalActivity : ObjectId := ⟨"cn.constitution.art47.otherCulturalActivity"⟩ =>
                    { explanation := "需要有关活动属于文化活动的证据；不因开放列举无限扩张。", value := .term otherCulturalActivity }
          | PART "的"
        | NOUN "自由" =>
            model_word freedom : NKind := .right =>
              { explanation := "确认三类活动自由，不附后句的有益性要求。", value := .term freedom }
      , { formalization := fun node =>
          model_phrase root_field freedomRule : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus)) (NKind × List ObjectId) FactStatus) :=
            { applies := fun (scope, status) => culturalFreedoms.has scope (status culturalFreedoms.citizen)
              blocked := fun _ => .negated
              effect := (culturalFreedoms.freedom, [culturalFreedoms.research, culturalFreedoms.creation, culturalFreedoms.otherCulturalActivity]) } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家对于从事教育、科学、技术、文学、艺术和其他文化事业的公民的有益于人民的创造性工作，给以鼓励和帮助。
  | S encourageCreativeWork source 47 "1"
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。", value := .term state }
    -- AI 层级原文：名词短语｜对于从事教育、科学、技术、文学、艺术和其他文化事业的公民的有益于人民的创造性工作
    | NOUN
      | ADP "对于"
      -- AI 层级原文：名词短语·修饰｜从事教育、科学、技术、文学、艺术和其他文化事业的公民的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜从事教育、科学、技术、文学、艺术和其他文化事业的公民
        | NOUN
          -- AI 层级原文：动词短语·修饰｜从事教育、科学、技术、文学、艺术和其他文化事业的
          | VERB .adjunction
            | VERB "从事" =>
                model_word engaged : ObjectId := ⟨"cn.constitution.art47.engaged"⟩ =>
                  { explanation := "须是该公民从事所列或有据的其他文化事业。", value := .term engaged }
            -- AI 层级原文：名词短语｜教育、科学、技术、文学、艺术和其他文化事业
            | NOUN
              | NOUN "教育" =>
                  model_word education : ObjectId := developEducation.educationDomain =>
                    { explanation := "教育作为从事领域，非验证教育资格。", value := .term education }
              | PUNCT "、"
              | NOUN "科学" .conj =>
                  model_word science : ObjectId := scienceAndTechnology.science =>
                    { explanation := "科学作为从事领域。", value := .term science }
              | PUNCT "、"
              | NOUN "技术" .conj =>
                  model_word technology : ObjectId := scienceAndTechnology.technicalCharacter =>
                    { explanation := "技术作为从事领域。", value := .term technology }
              | PUNCT "、"
              | NOUN "文学" .conj =>
                  model_word literature : ObjectId := developCulture.literature =>
                    { explanation := "文学作为从事领域。", value := .term literature }
              | PUNCT "、"
              | NOUN "艺术" .conj =>
                  model_word art : ObjectId := developCulture.art =>
                    { explanation := "艺术作为从事领域。", value := .term art }
              | CCONJ "和"
              -- AI 层级原文：名词短语｜其他文化事业
              | NOUN .conj
                | DET "其他"
                -- AI 层级原文：名词短语｜文化事业
                | NOUN
                  | NOUN "文化" =>
                      model_word culturalDomain : ObjectId := developCulture.culturalDomain =>
                        { explanation := "限定剩余事业范围是文化。", value := .term culturalDomain }
                  | NOUN "事业" =>
                      model_word otherUndertaking : ObjectId := ⟨"cn.constitution.art47.otherUndertaking"⟩ =>
                        { explanation := "其他文化事业须另有适用证据，不限于前列五项。",
                          value := .term otherUndertaking }
                  , { formalization := fun node => use_term publicManagement.culturalAffairs => node }
            | PART "的"
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word holder : ObjectId := protectListedOwnership.citizen =>
                  { explanation := "复用宪法中的公民身份，不把从事特定工作当作国籍标准。", value := .term holder }
        | PART "的"
      -- AI 层级原文：名词短语｜有益于人民的创造性工作
      | NOUN
        -- AI 层级原文：动词短语·修饰｜有益于人民的
        | VERB .adjunction
          | VERB "有益" =>
              model_word benefit : ObjectId := ⟨"cn.constitution.art47.benefit"⟩ =>
                { explanation := "所问的创造性工作有益于人民，不是公民本人的身份。", value := .term benefit }
          | ADP "于"
          | NOUN "人民" =>
              use_term popularSovereignty.peopleTerm =>
                model_word people : ObjectId := popularSovereignty.holder =>
                  { explanation := "有益关系的受益方。", value := .term people }
          | PART "的"
        | ADJ "创造性" =>
            model_word creative : ObjectId := ⟨"cn.constitution.art47.creative"⟩ =>
              { explanation := "须核同一工作的创造性。", value := .term creative }
        | NOUN "工作" =>
            model_word work : ObjectId := ⟨"cn.constitution.art47.work"⟩ =>
              { explanation := "鼓励和帮助的对象是同一工作。", value := .term work }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜给以鼓励和帮助
    | VERB
      | VERB "给以" =>
          model_word support : NKind := .duty =>
            { explanation := "两项国家措施共享对象与条件。", value := .term support }
      -- AI 层级原文：名词短语｜鼓励和帮助
      | NOUN
        | NOUN "鼓励" =>
            model_word encouragement : ObjectId := ⟨"cn.constitution.art47.encouragement"⟩ =>
              { explanation := "给予鼓励，不自动认定某一奖项。", value := .term encouragement }
        | CCONJ "和"
        | NOUN "帮助" .conj =>
            model_word assistance : ObjectId := ⟨"cn.constitution.art47.assistance"⟩ =>
              { explanation := "给予帮助，不推定某一金额或拨付。", value := .term assistance }
      , { formalization := fun node =>
          model_phrase root_field supportRule : (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus) × (ObjectId → FactStatus) × (ObjectId → FactStatus) × (ObjectId → ObjectId → FactStatus)) (NKind × ObjectId × List ObjectId) FactStatus) :=
            { applies := fun (scope, actor, status, engaged, benefit) =>
                let fields := [encourageCreativeWork.education, encourageCreativeWork.science,
                  encourageCreativeWork.technology, encourageCreativeWork.literature,
                  encourageCreativeWork.art, encourageCreativeWork.otherUndertaking]
                let area := fields.foldl (fun value field => value.or (engaged field)) FactStatus.negated
                scope.and ((actor encourageCreativeWork.state).and ((status encourageCreativeWork.holder).and
                  (area.and ((status encourageCreativeWork.creative).and
                    (benefit encourageCreativeWork.benefit encourageCreativeWork.people)))))
              blocked := fun _ => .negated
              effect := (encourageCreativeWork.support, encourageCreativeWork.work,
                [encourageCreativeWork.encouragement, encourageCreativeWork.assistance]) } =>
          model_phrase root_field supportFor :
            (CreativeWorkKey → FactStatus → (OrgId → FactStatus) →
              (CreativeWorkKey → ObjectId → FactStatus) →
              (CreativeWorkKey → ObjectId → FactStatus) →
              (CreativeWorkKey → ObjectId → ObjectId → FactStatus) → FactStatus) :=
            (fun key scope actor status area benefit =>
              supportRule.activeStatus (scope, actor, status key, area key, benefit key)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CreativeFreedom
