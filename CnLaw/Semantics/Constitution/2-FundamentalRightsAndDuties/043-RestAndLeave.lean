import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«014-EconomicDevelopment»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»

/-!
# 宪法第二章：休息、休养设施、工作时间和休假制度

劳动者的休息权与国家制定制度的职责分开记录。国家发展劳动者休息
和休养两类设施，也规定职工的工作时间和休假制度。后一句用「职工」
限定制度对象，不把这个限定倒加到第一款的「劳动者」。
-/
namespace CnLaw.Semantics.Constitution.RestAndLeave

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.EconomicDevelopment
open CnLaw.Semantics.Constitution.StateEnterprise

formalized_article article43
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国劳动者有休息的权利。
  | S rightToRest source 43 "1"
    -- AI 层级原文：名词短语｜中华人民共和国劳动者
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
      | NOUN "劳动者" =>
          model_word root_field worker : ObjectId := developProductivity.workers =>
            { explanation := "沿用劳动者概念；本款不要求先证明属于第二款所说职工。",
              value := .term worker }
    -- AI 层级原文：动词短语｜有休息的权利
    | VERB
      | VERB "有" =>
          model_word membership : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
            { explanation := "将休息权系于本款所属劳动者。", value := .term membership }
      -- AI 层级原文：名词短语｜休息的权利
      | NOUN
        -- AI 层级原文：动词短语·修饰｜休息的
        | VERB .adjunction
          | VERB "休息" export_term restTerm =>
              model_word rest : ObjectId := ⟨"cn.constitution.art43.rest"⟩ =>
                { explanation := "休息是权利内容；本款不直接确定工时和休假天数。",
                  value := .term rest }
          | PART "的" []
        | NOUN "权利" =>
            model_word kind : NKind := .right =>
              { explanation := "确认劳动者休息的权利，不意味着已行使权利。",
                value := .term kind }
      , { formalization := fun node =>
            model_phrase root_field entitlement :
              (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus))
                (NKind × ObjectId) FactStatus) :=
              { applies := fun (scope, evidence) =>
                  rightToRest.membership scope (evidence rightToRest.worker)
                blocked := fun _ => .negated
                effect := (rightToRest.kind, rightToRest.rest) } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家发展劳动者休息和休养的设施，规定职工的工作时间和休假制度。
  | S supportRest source 43 "2"
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "两项制度措施的主体，未指定某一执行机关。", value := .term state }
    -- AI 层级原文：动词短语｜发展劳动者休息和休养的设施，规定职工的工作时间和休假制度
    | VERB
      -- AI 层级原文：动词短语｜发展劳动者休息和休养的设施
      | VERB
        | VERB "发展" =>
            model_word development : NKind := .duty =>
              { explanation := "对两种用途的设施承担发展职责。", value := .term development }
        -- AI 层级原文：名词短语｜劳动者休息和休养的设施
        | NOUN
          -- AI 层级原文：从句·修饰｜劳动者休息和休养的
          | S .adjunction
            | NOUN "劳动者" =>
                model_word beneficiary : ObjectId := rightToRest.worker =>
                  { explanation := "设施服务于劳动者；不以职工身份作额外条件。",
                    value := .term beneficiary }
            -- AI 层级原文：动词短语｜休息和休养
            | VERB
              | VERB "休息" =>
                  use_term rightToRest.restTerm =>
                    model_word resting : ObjectId := rightToRest.rest =>
                      { explanation := "设施供休息使用，复用第一款概念。", value := .term resting }
              | CCONJ "和" []
              | VERB "休养" .conj =>
                  model_word recuperation : ObjectId := ⟨"cn.constitution.art43.recuperation"⟩ =>
                    { explanation := "与休息并列的设施用途，不据此确定医疗待遇。",
                      value := .term recuperation }
            | PART "的" []
          | NOUN "设施" =>
              model_word facilities : ObjectId := ⟨"cn.constitution.art43.facilities"⟩ =>
                { explanation := "同一中心语承载休息和休养两项用途，不必是两座不同设施。",
                  value := .term facilities }
        , { formalization := fun node =>
              model_phrase root_field developFacilities :
                (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus))
                  (NKind × ObjectId × ObjectId × List ObjectId) FactStatus) :=
                { applies := fun (scope, actor) => scope.and (actor supportRest.state)
                  blocked := fun _ => .negated
                  effect := (supportRest.development, supportRest.beneficiary,
                    supportRest.facilities, [supportRest.resting, supportRest.recuperation]) } => node }
      | PUNCT "，" []
      -- AI 层级原文：动词短语｜规定职工的工作时间和休假制度
      | VERB .conj
        | VERB "规定" =>
            model_word regulation : NKind := .duty =>
              { explanation := "国家需规定工时和休假制度，不能用发展设施替代。",
                value := .term regulation }
        -- AI 层级原文：名词短语｜职工的工作时间和休假制度
        | NOUN
          -- AI 层级原文：名词短语·修饰｜职工的
          | NOUN .adjunction
            | NOUN "职工" =>
                model_word employee : ObjectId := democraticManagement.workers =>
                  { explanation := "本句制度所指职工，复用第十六条的职工概念，不缩限第一款休息权。",
                    value := .term employee }
            | PART "的" []
          -- AI 层级原文：名词短语｜工作时间和休假制度
          | NOUN
            -- AI 层级原文：名词短语｜工作时间
            | NOUN export_term workingTimeTerm
              | VERB "工作" =>
                  model_word work : ObjectId := ⟨"cn.constitution.art43.work"⟩ =>
                    { explanation := "限定制度中的时间为工作时间，不是休假时段。",
                      value := .term work }
              | NOUN "时间" =>
                  model_word workingTime : ObjectId := ⟨"cn.constitution.art43.workingTime"⟩ =>
                    { explanation := "应规定工作时间，不由本条填入数值。",
                      value := .term workingTime }
            | CCONJ "和" []
            -- AI 层级原文：名词短语｜休假制度
            | NOUN .conj export_term leaveSystemTerm
              | VERB "休假" =>
                  model_word leave : ObjectId := ⟨"cn.constitution.art43.leave"⟩ =>
                    { explanation := "独立制度事项，不等于所有休息方式。", value := .term leave }
              | NOUN "制度" =>
                  model_word leaveSystem : ObjectId := ⟨"cn.constitution.art43.leaveSystem"⟩ =>
                    { explanation := "应规定休假制度，不由本条判断具体假种和天数。",
                      value := .term leaveSystem }
        , { formalization := fun node =>
              model_phrase root_field regulateTimeAndLeave :
                (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus))
                  (NKind × ObjectId × List ObjectId) FactStatus) :=
                { applies := fun (scope, actor) => scope.and (actor supportRest.state)
                  blocked := fun _ => .negated
                  effect := (supportRest.regulation, supportRest.employee,
                    [supportRest.workingTime, supportRest.leaveSystem]) } => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.RestAndLeave

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«043-RestAndLeave»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.RestAndLeave

private def national :=
  CnLawNational.N.Constitution.S001.i_102.rules ++ CnLawNational.N.Constitution.S001.i_103.rules
private def sentences := article43.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def entitlement := rightToRest.model.expected.entitlement
private def facilities := supportRest.model.expected.developFacilities
private def regulation := supportRest.model.expected.regulateTimeAndLeave

#guard national.map (·.kind) == [entitlement.effect.1, facilities.effect.1]
#guard facilities.effect.1 == regulation.effect.1
#guard entitlement.effect.2 == rightToRest.rest
#guard facilities.effect.2.1 == rightToRest.worker
#guard regulation.effect.2.1 == supportRest.employee
#guard rightToRest.worker != supportRest.employee
#guard facilities.effect.2.2.2 == [rightToRest.rest, supportRest.recuperation]
#guard regulation.effect.2.2 == [supportRest.workingTime, supportRest.leaveSystem]
#guard regulation.effect.2.2.eraseDups.length == 2

#guard entitlement.activeStatus (.established, fun key =>
  if key == rightToRest.worker then .established else .negated) == .established
#guard entitlement.activeStatus (.established, fun key =>
  if key == supportRest.employee then .established else .undetermined) == .undetermined
#guard entitlement.activeStatus (.established, fun _ => .negated) == .negated
#guard facilities.activeStatus (.established, fun id =>
  if id == supportRest.state then .established else .negated) == .established
#guard facilities.activeStatus (.established, fun _ => .undetermined) == .undetermined
#guard regulation.activeStatus (.established, fun id =>
  if id == supportRest.state then .established else .negated) == .established
#guard regulation.activeStatus (.established, fun _ => .negated) == .negated

#guard rightToRest.termEntries.any (fun t => t.spelling == "休息" && t.declaresTerm)
#guard supportRest.termEntries.any (fun t => t.spelling == "休息" && !t.declaresTerm)
#guard supportRest.termEntries.any (fun t => t.spelling == "工作时间" && t.declaresTerm)
#guard supportRest.termEntries.any (fun t => t.spelling == "休假制度" && t.declaresTerm)

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  row.tree.constituentSpans.any fun develop =>
    spanText row develop.span == "发展劳动者休息和休养的设施" &&
    row.tree.constituentSpans.any (fun regulate =>
      spanText row regulate.span == "规定职工的工作时间和休假制度" && regulate.parent == develop.parent)
private def scopedMarker (row : SentenceProjection) (phrase marker : String)
    (siblings : List String) (within : Bool) : Bool :=
  row.tree.constituentSpans.any fun owner =>
    let expectedParent := if within then some owner.id else owner.parent
    owner.phrase && owner.parent.isSome && spanText row owner.span == phrase &&
    row.tree.constituentSpans.any (fun leaf =>
      !leaf.phrase && spanText row leaf.span == marker && leaf.parent == some owner.id) &&
    siblings.all (fun text => row.tree.constituentSpans.any (fun child =>
      child.parent == expectedParent && spanText row child.span == text))

#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  scopedMarker row "休息的" "的" ["权利"] false
#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  scopedMarker row "发展劳动者休息和休养的设施，规定职工的工作时间和休假制度" "，"
    ["发展劳动者休息和休养的设施", "规定职工的工作时间和休假制度"] true &&
  scopedMarker row "劳动者休息和休养的" "的" ["设施"] false &&
  scopedMarker row "休息和休养" "和" ["休息", "休养"] true &&
  scopedMarker row "职工的" "的" ["工作时间和休假制度"] false &&
  scopedMarker row "工作时间和休假制度" "和" ["工作时间", "休假制度"] true

#print axioms supportRest.regulateTimeAndLeave
CNLAW-END-TESTS -/
