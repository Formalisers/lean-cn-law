import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Syntax.SharedAdjunct

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.LaborAndEmployment
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateEnterprise

private def sentences := article42.reviewProjection.sentences
#guard sentences.length == 42
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 24

private def verifiedText (edition : Edition) (paragraph : Nat) : Bool :=
  ((editionFamily.reference? edition).bind fun ref =>
    CnLaw.Generated.Constitution.RetainedParagraphs.sourceAt? ref 42 paragraph).any fun source =>
      let actual := sentences.filter fun s =>
        s.source.provision.edition == source.provision.edition &&
          s.source.provision.paragraph == toString paragraph
      String.join (actual.map (·.source.quotation)) == source.quotation
#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => [1,2,3,4].all (verifiedText e))

private def firstRule := laborRights.model.expected.rightAndDuty
#guard firstRule.effect.1 == [.right, .duty]
#guard firstRule.activeStatus (.established, .established) == .established
#guard firstRule.activeStatus (.established, .undetermined) == .undetermined

private def base := employmentMeasures.model.expected.unconditionalMeasures
private def qualified := employmentMeasures.model.expected.qualifiedImprovement
private def state (id : OrgId) : FactStatus :=
  if id == employmentMeasures.government then .established else .negated
#guard base.effect.2.length == 3
#guard qualified.effect.2.length == 2
#guard qualified.effect.2.all (fun o => !(base.effect.2.contains o))
#guard base.activeStatus (.established, state) == .established
#guard qualified.activeStatus (.established, state, fun _ => .negated) == .negated
#guard qualified.activeStatus (.established, state, fun _ => .undetermined) == .undetermined
#guard qualified.activeStatus (.established, state, fun id =>
  if id == employmentMeasures.productionBasis then .established else .negated) == .established

private def methodStatus := employmentMeasures.model.expected.measureMethodStatus
private def evidenceStates : List FactStatus := [.established, .negated, .undetermined]
#guard base.effect.2.all (fun target => evidenceStates.all (fun status =>
  methodStatus target (fun object channel =>
    if object == target && channel == employmentMeasures.channels then status else .negated) == status))
#guard base.effect.2.all (fun target => methodStatus target
  (fun _ channel => if channel == employmentMeasures.channels then .negated else .established) == .negated)
#guard (sentences.filter (·.source.provision.paragraph == "2")).all (fun row =>
  row.sharedAdjunctAttachments.length == 3 &&
    row.sharedAdjunctAttachments.all (·.distribution == .distributive))
#guard employmentMeasures.channelScope.subject == employmentMeasures.channels

#guard capableLabor.capacityDuty.activeStatus (.established, .established, fun _ => .negated) == .negated
#guard capableLabor.capacityDuty.activeStatus (.established, .established, fun _ => .undetermined) == .undetermined
#guard capableLabor.capacityDuty.activeStatus (.established, .established, fun _ => .established)
  == .established

private def statuses : List FactStatus := [.established, .negated, .undetermined]

private def employerAt (edition : Edition) (run owned collective : FactStatus) : Bool :=
  let expected := if edition == .enacted1982 || edition == .amended1988 then run else owned
  (conductAtWork.modelAt edition).any fun m =>
    m.expected.activeStatus (.established, .established,
      fun enterprise nature =>
        if enterprise != operateAutonomously.runEnterprise then .negated
        else if nature == operateAutonomously.stateRun then run
        else if nature == operateAutonomously.stateOwned then owned
        else .negated,
      fun id => if id == conductAtWork.collectiveOrganization then collective else .negated)
      == expected.or collective

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => statuses.all fun run => statuses.all fun owned =>
    statuses.all fun collective => employerAt e run owned collective)

#guard promoteVolunteering.encouragementRule.effect.1 == .other
#guard promoteVolunteering.encouragementRule.effect.2 != firstRule.effect.2
#guard promoteAndReward.model.expected.competitionPolicy.activeStatus (.established, state) == .established
#guard promoteAndReward.model.expected.competitionPolicy.effect.1 == .other
#guard promoteAndReward.awards.activeStatus (.established, state, fun k =>
  if k == promoteAndReward.advancedWorker then .established else .negated) == .established
#guard promoteAndReward.awards.activeStatus (.established, state, fun k =>
  if k == promoteAndReward.modelWorker then .established else .negated) == .established
#guard promoteAndReward.awards.activeStatus (.established, state, fun _ => .undetermined) == .undetermined

#guard preEmploymentTraining.trainingRule.activeStatus (.established, state, .established, fun _ => .established)
  == .established
#guard preEmploymentTraining.trainingRule.activeStatus (.established, state, .established, fun k =>
  if k == preEmploymentTraining.beforeEmployment then .negated else .established) == .negated
#guard preEmploymentTraining.trainingRule.activeStatus (.established, state, .established, fun k =>
  if k == preEmploymentTraining.necessary then .undetermined else .established) == .undetermined

private def national1 := CnLawNational.N.Constitution.S001.i_98.rules
private def national2 := CnLawNational.N.Constitution.S001.i_99.rules
private def national3 := CnLawNational.N.Constitution.S001.i_100.rules
private def national4 := CnLawNational.N.Constitution.S001.i_101.rules
private def current := (sentences.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)
-- The published Norm snapshot omits the first sentence of paragraph 3, and
-- records paragraph 1 as a right; the source independently supplies both gaps.
#guard national3.length == 2
#guard national3[0]!.quote == current[3]!
#guard national3[1]!.quote == current[4]! ++ current[5]!
#guard national3.map (·.kind) == [.duty, .other]
#guard [national1[0]!.quote,national2[0]!.quote,national4[0]!.quote] ==
  [current[0]!,current[1]!,current[6]!]

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  row.source.quotation.endsWith "。" &&
  row.tree.constituentSpans.any (fun modifier =>
    spanText row modifier.span == "劳动的" && modifier.parent.isSome &&
    ["权利", "义务"].all (fun term => row.tree.constituentSpans.any fun member =>
      spanText row member.span == term && member.parent == modifier.parent))

#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  row.tree.constituentSpans.any fun foundation =>
    spanText row foundation.span == "在发展生产的基础上" &&
    row.tree.constituentSpans.any (fun increase =>
      spanText row increase.span == "提高劳动报酬和福利待遇" &&
      increase.parent == foundation.parent)

#print axioms conductAtWork.modelAt

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    let workforce := sentences.filter (fun row => row.source.provision.edition == ref.key &&
      row.source.quotation.endsWith "态度对待自己的劳动。")
    let expected := if e == .enacted1982 || e == .amended1988 then "国营企业" else "国有企业"
    workforce.length == 1 && workforce.all (fun row => row.source.quotation.startsWith expected))
#guard laborRights.termEntries.any (fun r => r.spelling == "劳动" && r.declaresTerm)
#guard employmentMeasures.termEntries.any (fun r => r.spelling == "劳动" && !r.declaresTerm)
#guard preEmploymentTraining.termEntries.any (fun r => r.spelling == "就业" && !r.declaresTerm)
