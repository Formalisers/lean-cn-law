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
#print axioms supportRest.regulateTimeAndLeave
