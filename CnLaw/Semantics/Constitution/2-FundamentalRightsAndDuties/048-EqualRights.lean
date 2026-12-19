import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»

/-!
# 宪法第二章：妇女平等、同工同酬及干部培养选拔

第一款的平等覆盖所列生活领域，其他方面须有适用依据。第二款分别
规定保护、同工同酬和干部培养选拔；同工是工酬比较的条件，不是其他
平等权利或措施的条件。个案不从相同岗位名称自动判断同工或同酬。
-/
namespace CnLaw.Semantics.Constitution.EqualRights

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.LaborAndEmployment

/-- One evidentiary pair, at one assessment point; pay and work refer to this same pair. -/
structure EqualPayKey (Time : Type) where
  atTime : Time
  woman : ObjectId
  man : ObjectId
  workComparison : ObjectId
  payComparison : ObjectId
  deriving DecidableEq

formalized_article article48
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国妇女在政治的、经济的、文化的、社会的和家庭的生活等各方面享有同男子平等的权利。
  | S equalLifeRights source 48 "1"
    -- AI 层级原文：名词短语｜中华人民共和国妇女
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
      | NOUN "妇女" export_term womenTerm =>
          model_word root_field women : ObjectId := ⟨"cn.constitution.art48.women"⟩ =>
            { explanation := "本款平等权主体，不能用干部或在职工人范围替代。", value := .term women }
    -- AI 层级原文：名词短语｜在政治的、经济的、文化的、社会的和家庭的生活等各方面
    | NOUN .advmod
      | ADP "在"
      -- AI 层级原文：名词短语｜政治的、经济的、文化的、社会的和家庭的生活
      | NOUN
        -- AI 层级原文：名词短语·修饰｜政治的
        | NOUN .adjunction
          | NOUN "政治" =>
              model_word political : ObjectId := ⟨"cn.constitution.art48.political"⟩ =>
                { explanation := "政治生活为明列领域，不排除有依据的其他方面。", value := .term political }
          | PART "的"
        | PUNCT "、"
        -- AI 层级原文：名词短语·修饰｜经济的
        | NOUN .adjunction
          | NOUN "经济" =>
              model_word economic : ObjectId := ⟨"cn.constitution.art48.economic"⟩ =>
                { explanation := "经济生活为明列领域，不排除有依据的其他方面。", value := .term economic }
          | PART "的"
        | PUNCT "、"
        -- AI 层级原文：名词短语·修饰｜文化的
        | NOUN .adjunction
          | NOUN "文化" =>
              model_word cultural : ObjectId := ⟨"cn.constitution.art48.cultural"⟩ =>
                { explanation := "文化生活为明列领域，不排除有依据的其他方面。", value := .term cultural }
          | PART "的"
        | PUNCT "、"
        -- AI 层级原文：名词短语·修饰｜社会的
        | NOUN .adjunction
          | NOUN "社会" =>
              model_word social : ObjectId := ⟨"cn.constitution.art48.social"⟩ =>
                { explanation := "社会生活为明列领域，不排除有依据的其他方面。", value := .term social }
          | PART "的"
        | CCONJ "和"
        -- AI 层级原文：名词短语·修饰｜家庭的
        | NOUN .adjunction
          | NOUN "家庭" =>
              model_word family : ObjectId := ⟨"cn.constitution.art48.family"⟩ =>
                { explanation := "家庭生活为明列领域，不排除有依据的其他方面。", value := .term family }
          | PART "的"
        | NOUN "生活" =>
            model_word life : ObjectId := ⟨"cn.constitution.art48.life"⟩ =>
              { explanation := "五项定语共用生活中心语。", value := .term life }
      | PART "等" =>
          model_word nonExhaustive : (Bool → FactStatus → FactStatus) := (fun listed evidence => if listed then .established else evidence) =>
            { explanation := "未列举的方面要另核依据。", value := .term nonExhaustive }
      | DET "各"
      | NOUN "方面" =>
          model_word dimensions : ObjectId := ⟨"cn.constitution.art48.dimensions"⟩ =>
            { explanation := "并列领域分别受保障，不限于经济生活。", value := .term dimensions }
    -- AI 层级原文：动词短语｜享有同男子平等的权利
    | VERB
      | VERB "享有" =>
          model_word entitlement : NKind := .right =>
            { explanation := "确认本款权利，不推定具体待遇事实已经平等。", value := .term entitlement }
      -- AI 层级原文：名词短语｜同男子平等的权利
      | NOUN
        -- AI 层级原文：动词短语·修饰｜同男子平等的
        | VERB .adjunction
          | ADP "同"
          | NOUN "男子" =>
              model_word men : ObjectId := ⟨"cn.constitution.art48.men"⟩ =>
                { explanation := "平等比较对象，不以个别男子的实际待遇直接代替法律标准。", value := .term men }
          | ADJ "平等" =>
              model_word equality : ObjectId := ⟨"cn.constitution.art48.equality"⟩ =>
                { explanation := "确定权利的比较关系。", value := .term equality }
          | PART "的"
        | NOUN "权利" =>
            model_word rights : ObjectId := ⟨"cn.constitution.art48.rights"⟩ =>
              { explanation := "该权利涵盖各项列举生活领域。", value := .term rights }
      , { formalization := fun node =>
          model_phrase root_field equalityRule : (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus) × ObjectId × FactStatus) (NKind × ObjectId × ObjectId) FactStatus) :=
            { applies := fun (scope, roleEvidence, domain, additionalCoverage) =>
                let named := [equalLifeRights.political, equalLifeRights.economic, equalLifeRights.cultural,
                  equalLifeRights.social, equalLifeRights.family]
                scope.and ((roleEvidence equalLifeRights.women).and
                  (equalLifeRights.nonExhaustive (named.contains domain) additionalCoverage))
              blocked := fun _ => .negated
              effect := (equalLifeRights.entitlement, equalLifeRights.men, equalLifeRights.equality) } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护妇女的权利和利益，实行男女同工同酬，培养和选拔妇女干部。
  | S stateEqualityMeasures source 48 "2"
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。", value := .term state }
    -- AI 层级原文：动词短语｜保护妇女的权利和利益
    | VERB
      | VERB "保护" =>
          model_word protection : NKind := .duty =>
            { explanation := "保护权利和利益为国家的单列职责。", value := .term protection }
      -- AI 层级原文：名词短语｜妇女的权利和利益
      | NOUN
        -- AI 层级原文：名词短语·修饰｜妇女的
        | NOUN .adjunction
          | NOUN "妇女" =>
              use_term equalLifeRights.womenTerm =>
                model_word protectedWomen : ObjectId := equalLifeRights.women =>
                  { explanation := "保护对象与第一款权利主体相同。", value := .term protectedWomen }
          | PART "的"
        -- AI 层级原文：名词短语｜权利和利益
        | NOUN
          | NOUN "权利" =>
              model_word womenRights : ObjectId := ⟨"cn.constitution.art48.womenRights"⟩ =>
                { explanation := "权利与利益并列。", value := .term womenRights }
          | CCONJ "和"
          | NOUN "利益" .conj =>
              model_word womenInterests : ObjectId := ⟨"cn.constitution.art48.womenInterests"⟩ =>
                { explanation := "利益不能被权利范围吞并。", value := .term womenInterests }
      , { formalization := fun node =>
          model_phrase root_field protectionRule : (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus)) (NKind × ObjectId × List ObjectId) FactStatus) :=
            { applies := fun (scope, actor) => scope.and (actor stateEqualityMeasures.state)
              blocked := fun _ => .negated
              effect := (stateEqualityMeasures.protection, stateEqualityMeasures.protectedWomen,
                [stateEqualityMeasures.womenRights, stateEqualityMeasures.womenInterests]) } => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜实行男女同工同酬
    | VERB .conj
      | VERB "实行" =>
          model_word implementPay : NKind := .duty =>
            { explanation := "国家实行同工同酬。其适用与个案是否真的同酬分别判断。", value := .term implementPay }
      -- AI 层级原文：名词短语｜男女同工同酬
      | NOUN
        -- AI 层级原文：名词短语｜男女
        | NOUN
          | NOUN "男" =>
              model_word maleComparator : ObjectId := equalLifeRights.men =>
                { explanation := "本次对照的男子。", value := .term maleComparator }
          | NOUN "女" =>
              model_word femaleComparator : ObjectId := equalLifeRights.women =>
                { explanation := "本次对照的妇女。", value := .term femaleComparator }
        -- AI 层级原文：动词短语｜同工同酬
        | VERB export_term equalWorkPayTerm
          -- AI 层级原文：动词短语｜同工
          | VERB
            | ADJ "同" =>
                model_word sameWork : ObjectId := ⟨"cn.constitution.art48.sameWork"⟩ =>
                  { explanation := "所比较的实际工作是否相同，不能仅据岗位名称。", value := .term sameWork }
            | NOUN "工" =>
                model_word work : ObjectId := laborRights.labor =>
                  { explanation := "工作证据与同一对照双方对应。", value := .term work }
          -- AI 层级原文：动词短语｜同酬
          | VERB
            | ADJ "同" =>
                model_word samePay : ObjectId := ⟨"cn.constitution.art48.samePay"⟩ =>
                  { explanation := "同酬是应达到的结果；报酬无证不能推出相等。", value := .term samePay }
            | NOUN "酬" =>
                model_word pay : ObjectId := employmentMeasures.remuneration =>
                  { explanation := "报酬与同一对照范围对应。", value := .term pay }
      , { formalization := fun node =>
          model_phrase root_field equalPayRule : (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus) × FactStatus × FactStatus × (ObjectId → ObjectId → FactStatus)) (NKind × ObjectId × ObjectId) FactStatus) :=
            { applies := fun (scope, actor, woman, man, sameWork) =>
                scope.and ((actor stateEqualityMeasures.state).and (woman.and (man.and
                  (sameWork stateEqualityMeasures.sameWork stateEqualityMeasures.work))))
              blocked := fun _ => .negated
              effect := (stateEqualityMeasures.implementPay, stateEqualityMeasures.samePay, stateEqualityMeasures.pay) } =>
          model_phrase assessPay :
            ((Time : Type) → EqualPayKey Time → FactStatus → (OrgId → FactStatus) →
              (EqualPayKey Time → ObjectId → FactStatus) →
              (EqualPayKey Time → ObjectId → ObjectId → FactStatus) →
              (EqualPayKey Time → ObjectId → ObjectId → FactStatus) → (FactStatus × FactStatus)) :=
            (fun _ key scope actor role work paid =>
              let applicable := equalPayRule.activeStatus (scope, actor,
                role key stateEqualityMeasures.femaleComparator, role key stateEqualityMeasures.maleComparator, work key)
              let (_, expected, pay) := equalPayRule.effect
              (applicable, applicable.and (paid key expected pay).not)) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜培养和选拔妇女干部
    | VERB .conj
      -- AI 层级原文：动词短语｜培养和选拔
      | VERB
        | VERB "培养" =>
            model_word training : ObjectId := ⟨"cn.constitution.art48.training"⟩ =>
              { explanation := "培养与选拔分别是国家措施。", value := .term training }
        | CCONJ "和"
        | VERB "选拔" .conj =>
            model_word selection : ObjectId := ⟨"cn.constitution.art48.selection"⟩ =>
              { explanation := "选拔不等于任何特定人自动任职。", value := .term selection }
      -- AI 层级原文：名词短语｜妇女干部
      | NOUN
        | NOUN "妇女" =>
            use_term equalLifeRights.womenTerm =>
              model_word cadreWomen : ObjectId := equalLifeRights.women =>
                { explanation := "与第一款妇女概念相同；这里限定干部。", value := .term cadreWomen }
        | NOUN "干部" =>
            model_word cadres : ObjectId := ⟨"cn.constitution.art48.cadres"⟩ =>
              { explanation := "培养和选拔共享妇女干部对象。", value := .term cadres }
      , { formalization := fun node =>
          model_phrase root_field cadreRule : (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus)) (NKind × ObjectId × ObjectId × List ObjectId) FactStatus) :=
            { applies := fun (scope, actor) => scope.and (actor stateEqualityMeasures.state)
              blocked := fun _ => .negated
              effect := (stateEqualityMeasures.protection, stateEqualityMeasures.cadreWomen, stateEqualityMeasures.cadres,
                [stateEqualityMeasures.training, stateEqualityMeasures.selection]) } => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EqualRights

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«048-EqualRights»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.EqualRights
private def sentences := article48.reviewProjection.sentences
private def national := CnLawNational.N.Constitution.S001.i_111.rules ++ CnLawNational.N.Constitution.S001.i_112.rules
private def equality := equalLifeRights.model.expected.equalityRule
private def protection := stateEqualityMeasures.model.expected.protectionRule
private def pay := stateEqualityMeasures.model.expected.equalPayRule
private def cadre := stateEqualityMeasures.model.expected.cadreRule

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard national.map (·.kind) == [equality.effect.1, protection.effect.1]
#guard pay.effect.1 == protection.effect.1
#guard cadre.effect.1 == protection.effect.1
#guard protection.effect.2.1 == equalLifeRights.women
#guard cadre.effect.2.1 == equalLifeRights.women
#guard cadre.effect.2.2.2.eraseDups.length == 2

private def women (kind : ObjectId) : FactStatus :=
  if kind == equalLifeRights.women then .established else .negated
private def state (id : OrgId) : FactStatus :=
  if id == stateEqualityMeasures.state then .established else .negated
#guard [equalLifeRights.political, equalLifeRights.economic, equalLifeRights.cultural,
    equalLifeRights.social, equalLifeRights.family].all (fun context =>
  equality.activeStatus (.established, women, context, .negated) == .established)
#guard equality.activeStatus (.established, women, ⟨"other"⟩, .undetermined) == .undetermined
#guard equality.activeStatus (.established, women, ⟨"other"⟩, .negated) == .negated
#guard equality.activeStatus (.established, women, ⟨"other"⟩, .established) == .established
#guard protection.activeStatus (.established, state) == .established
#guard cadre.activeStatus (.established, state) == .established

private def pair : EqualPayKey Nat := ⟨0, ⟨"woman"⟩, ⟨"man"⟩, ⟨"work-pair"⟩, ⟨"pay-pair"⟩⟩
private def payAssessment (k : EqualPayKey Nat) (findWork equalPay : FactStatus) :
    (FactStatus × FactStatus) :=
  stateEqualityMeasures.assessPay Nat k .established state
    (fun _ category => if category == equalLifeRights.women || category == equalLifeRights.men
      then .established else .negated)
    (fun _ relation domain =>
      if relation == stateEqualityMeasures.sameWork && domain == stateEqualityMeasures.work
      then findWork else .negated)
    (fun query relation kind =>
      if query == pair && relation == stateEqualityMeasures.samePay && kind == stateEqualityMeasures.pay
      then equalPay else .undetermined)

#guard payAssessment pair .established .negated == (.established, .established)
#guard payAssessment pair .established .established == (.established, .negated)
#guard payAssessment pair .established .undetermined == (.established, .undetermined)
#guard payAssessment pair .negated .negated == (.negated, .negated)
#guard payAssessment pair .undetermined .negated == (.undetermined, .undetermined)
#guard payAssessment {pair with payComparison := ⟨"other-pay"⟩} .established .negated ==
  (.established, .undetermined)
#guard payAssessment {pair with woman := ⟨"other-worker"⟩} .established .negated ==
  (.established, .undetermined)
#guard payAssessment {pair with atTime := 1} .established .negated == (.established, .undetermined)

-- Separate evidence for the two comparator categories. An implementation that
-- queries either category twice cannot pass the asymmetric cases.
private def comparisonRoles (woman man : FactStatus) : FactStatus × FactStatus :=
  stateEqualityMeasures.assessPay Nat pair .established state
    (fun key role =>
      if role == equalLifeRights.women && key.woman == pair.woman then woman
      else if role == equalLifeRights.men && key.man == pair.man then man
      else .negated)
    (fun _ _ _ => .established)
    (fun _ _ _ => .negated)

private def roleStatuses : List FactStatus := [.established, .negated, .undetermined]
#guard roleStatuses.all (fun woman =>
  roleStatuses.all (fun man => comparisonRoles woman man == (woman.and man, woman.and man)))

#guard equalLifeRights.termEntries.any (fun t => t.spelling == "妇女" && t.declaresTerm)
#guard stateEqualityMeasures.termEntries.any (fun t => t.spelling == "同工同酬" && t.declaresTerm)
#print axioms stateEqualityMeasures.assessPay

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  row.tree.constituentSpans.any fun life =>
    spanText row life.span == "政治的、经济的、文化的、社会的和家庭的生活" &&
    ["政治的", "经济的", "文化的", "社会的", "家庭的"].all (fun topic =>
      row.tree.constituentSpans.any (fun scope =>
        spanText row scope.span == topic && scope.parent.isSome &&
        scope.span.1 ≥ life.span.1 && scope.span.2 ≤ life.span.2))
CNLAW-END-TESTS -/
