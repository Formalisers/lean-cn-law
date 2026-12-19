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
