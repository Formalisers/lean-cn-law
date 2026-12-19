import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«041-CivicSupervision»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«043-RestAndLeave»

/-!
# 宪法第二章：退休制度和退休人员的生活保障

首句规定国家依法实行特定人员的退休制度；不直接确定退休年龄、
办理结果或待遇数额。第二句确认退休人员生活受国家和社会保障，
不把首句工作单位类型额外设为第二句的适用前提。
-/
namespace CnLaw.Semantics.Constitution.RetirementAndSupport

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.CivicSupervision
open CnLaw.Semantics.Constitution.RestAndLeave

formalized_article article44
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家依照法律规定实行企业事业组织的职工和国家机关工作人员的退休制度。
  | S implementRetirement source 44 "1"
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "实行退休制度的国家职责，不指定由哪一机关办理。", value := .term state }
    -- AI 层级原文：动词短语｜依照法律规定实行企业事业组织的职工和国家机关工作人员的退休制度
    | VERB
      -- AI 层级原文：名词短语｜依照法律规定
      | NOUN .advmod
        | ADP "依照" =>
            model_word accordingTo : ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
              (fun evidence statute basis => evidence statute basis) =>
              { explanation := "把法律及其具体依据接到实行退休制度的条件；存在职责不证明已办妥退休。",
                value := .term accordingTo }
        | NOUN "法律" =>
            model_word law : ObjectId := constitutionalSupremacy.nationalLaw =>
              { explanation := "退休制度的具体条件和程序由法律规定。", value := .term law }
        | VERB "规定" =>
            model_word legalBasis : ObjectId := ⟨"cn.constitution.art44.legalBasis"⟩ =>
              { explanation := "核对本次实行的制度是否有对应法律依据。", value := .term legalBasis }
      | VERB "实行" =>
          model_word implementationModality : NKind := .duty =>
            { explanation := "国家有依法实行制度的职责，不能直接视为已经办妥退休。",
              value := .term implementationModality }
      -- AI 层级原文：名词短语｜企业事业组织的职工和国家机关工作人员的退休制度
      | NOUN
        -- AI 层级原文：名词短语·修饰｜企业事业组织的职工和国家机关工作人员的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜企业事业组织的职工和国家机关工作人员
          | NOUN
            -- AI 层级原文：名词短语｜企业事业组织的职工
            | NOUN
              -- AI 层级原文：名词短语·修饰｜企业事业组织的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜企业事业组织
                | NOUN
                  | NOUN "企业" =>
                      model_word enterprise : ObjectId := ⟨"cn.constitution.art44.enterprise"⟩ =>
                        { explanation := "没有「国有」限定；须核有关职工是否属于企业组织。",
                          value := .term enterprise }
                  | NOUN "事业" .conj =>
                      model_word institution : ObjectId := ⟨"cn.constitution.art44.publicServiceInstitution"⟩ =>
                        { explanation := "事业组织与企业组织并列，不要求同时具有双重任职。",
                          value := .term institution }
                  | NOUN "组织" =>
                      model_word organizationalScope : ObjectId := ⟨"cn.constitution.art44.employingOrganization"⟩ =>
                        { explanation := "企业与事业共用组织中心语。", value := .term organizationalScope }
                | PART "的" []
              | NOUN "职工" =>
                  model_word employees : ObjectId := supportRest.employee =>
                    { explanation := "职工须属于该类组织；与国家机关工作人员分列。",
                      value := .term employees }
            | CCONJ "和" []
            -- AI 层级原文：名词短语｜国家机关工作人员
            | NOUN .conj
              | NOUN "国家机关" =>
                  model_word stateOrgan : ObjectId := oversight.criticizedOrgan =>
                    { explanation := "限定工作人员所在机关。", value := .term stateOrgan }
              | NOUN "工作人员" =>
                  model_word officials : ObjectId := oversight.criticizedOfficial =>
                    { explanation := "核受雇或任职于国家机关，不以职工分支同行为前提。",
                      value := .term officials }
          | PART "的" []
        -- AI 层级原文：名词短语｜退休制度
        | NOUN export_term retirementSystemTerm
          | VERB "退休" =>
              model_word root_field retirement : ObjectId := ⟨"cn.constitution.art44.retirement"⟩ =>
                { explanation := "作为制度调整的退休状态，不带法定退休年龄假设。",
                  value := .term retirement }
          | NOUN "制度" =>
              model_word retirementSystem : ObjectId := ⟨"cn.constitution.art44.retirementSystem"⟩ =>
                { explanation := "两类对象共用退休制度这一中心语；不保证各类具体规定相同。",
                  value := .term retirementSystem }
      , { formalization := fun node =>
            model_phrase root_field implement :
              (CnLaw.RulePair.Rule
                (FactStatus × (OrgId → FactStatus) × (ObjectId → ObjectId → FactStatus) ×
                  (ObjectId → ObjectId → FactStatus))
                (NKind × ObjectId) FactStatus) :=
              { applies := fun (scope, actor, belongsAs, legal) =>
                  let staff := (belongsAs implementRetirement.employees implementRetirement.enterprise).or
                    (belongsAs implementRetirement.employees implementRetirement.institution)
                  let official := belongsAs implementRetirement.officials implementRetirement.stateOrgan
                  scope.and ((actor implementRetirement.state).and
                    ((implementRetirement.accordingTo legal implementRetirement.law implementRetirement.legalBasis).and (staff.or official)))
                blocked := fun _ => .negated
                effect := (implementRetirement.implementationModality, implementRetirement.retirementSystem) } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜退休人员的生活受到国家和社会的保障。
  | S protectRetiredLife source 44 "1"
    -- AI 层级原文：名词短语｜退休人员的生活
    | NOUN
      -- AI 层级原文：名词短语·修饰｜退休人员的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜退休人员
        | NOUN
          | VERB "退休" =>
              model_word actualRetirement : ObjectId := implementRetirement.retirement =>
                { explanation := "须核此人的实际退休身份；不能只据曾属某类单位。",
                  value := .term actualRetirement }
          | NOUN "人员" =>
              model_word retiredPerson : ObjectId := ⟨"cn.constitution.art44.retiredPerson"⟩ =>
                { explanation := "第二句的受保护者。", value := .term retiredPerson }
        | PART "的" []
      | NOUN "生活" =>
          model_word livelihood : ObjectId := ⟨"cn.constitution.art44.livelihood"⟩ =>
            { explanation := "保障标的是退休人员生活，不在本条直接决定待遇数额。",
              value := .term livelihood }
    -- AI 层级原文：动词短语｜受到国家和社会的保障
    | VERB
      | AUX "受到" =>
          model_word receives : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
            PropertyAttribution.mk =>
            { explanation := "退休人员的生活是受保障对象；国家和社会是提供保障的两方。",
              value := .term receives }
      -- AI 层级原文：名词短语·修饰｜国家和社会的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜国家和社会
        | NOUN
          | NOUN "国家" =>
              model_word state : OrgId := implementRetirement.state =>
                { explanation := "保障的国家一方。", value := .term state }
          | CCONJ "和" []
          | NOUN "社会" .conj =>
              model_word society : ObjectId := ⟨"cn.constitution.art44.society"⟩ =>
                { explanation := "社会一方与国家并列；未指定某个组织承担具体款项。",
                  value := .term society }
        | PART "的" []
      | NOUN "保障" =>
          model_word support : ObjectId := ⟨"cn.constitution.art44.supportForRetiredLife"⟩ =>
            { explanation := "保障是针对退休人员生活的行为，不预判任何一方已经履行。",
              value := .term support }
      , { formalization := fun node =>
            model_phrase root_field protectionModality : NKind := .right =>
            model_phrase root_field protectedLife : (PropertyAttribution ObjectId ObjectId) :=
              (protectRetiredLife.receives protectRetiredLife.livelihood protectRetiredLife.support) =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × (ObjectId → ObjectId → FactStatus))
                (NKind × ObjectId × OrgId × ObjectId) FactStatus) :=
              { applies := fun (scope, retired) => scope.and
                  (retired protectRetiredLife.retiredPerson protectRetiredLife.actualRetirement)
                blocked := fun _ => .negated
                effect := (protectionModality, protectedLife.subject,
                  protectRetiredLife.state, protectRetiredLife.society) } =>
            model_phrase measuresFor :
              (ObjectId → (ObjectId → OrgId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus × FactStatus) :=
              (fun retiree stateEvidence societyEvidence =>
                (stateEvidence retiree protectRetiredLife.state protectedLife.subject protectedLife.property,
                 societyEvidence retiree protectRetiredLife.society protectedLife.subject protectedLife.property)) =>
              node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.RetirementAndSupport
