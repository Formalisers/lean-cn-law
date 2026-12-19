import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«045-MaterialAssistance»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.MaterialAssistance

private def sentences := article45.reviewProjection.sentences
private def national := CnLawNational.N.Constitution.S001.i_105.rules ++
  CnLawNational.N.Constitution.S001.i_106.rules ++ CnLawNational.N.Constitution.S001.i_107.rules
private def right := materialAssistance.model.expected.rightToAssistance
private def systems := developAssistanceSystems.model.expected.developmentRule
private def arrangements := disabilitySupport.model.expected.arrangementRule

#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard national.map (·.kind) == [right.effect.1, systems.effect.1, (servicesForMilitaryFamilies.model.expected.serviceProviders).1,
  arrangements.effect.1]
#guard right.effect.2.1 == systems.effect.2.1
#guard systems.effect.2.2.eraseDups.length == 3
#guard materialAssistance.oldAge.key == "cn.constitution.art45.oldAge"
#guard servicesForMilitaryFamilies.martyrFamily.key == "cn.constitution.art45.martyrFamily"

private def one (id : ObjectId) (status : FactStatus := .established) : ObjectId → FactStatus :=
  fun k => if k == id then status else .negated
private def claim (condition : ObjectId) (eligibility citizen : FactStatus) : FactStatus :=
  right.activeStatus (.established, fun k =>
    if k == materialAssistance.citizen then citizen else one condition eligibility k)

#guard [materialAssistance.oldAge, materialAssistance.illness, materialAssistance.lost].all (fun reason =>
  claim reason .established .established == .established &&
  claim reason .negated .established == .negated &&
  claim reason .undetermined .established == .undetermined &&
  claim reason .established .undetermined == .undetermined)
#guard claim materialAssistance.ability .established .established == .negated
#guard systems.activeStatus (.established, fun _ => .established) == .established
#guard systems.activeStatus (.established, fun _ => .undetermined) == .undetermined

private def supports := servicesForMilitaryFamilies.model.expected.applicableServices
#guard (supports .established (one servicesForMilitaryFamilies.disabledServiceMember)).map Prod.snd ==
  [.established, .negated, .negated]
#guard (supports .established (one servicesForMilitaryFamilies.martyrFamily)).map Prod.snd ==
  [.negated, .established, .negated]
#guard (supports .established (one servicesForMilitaryFamilies.serviceFamily .undetermined)).map Prod.snd ==
  [.negated, .negated, .undetermined]

#guard arrangements.effect.2.2.2.eraseDups.length == 3
#guard [disabilitySupport.visualDisability, disabilitySupport.hearingDisability,
    disabilitySupport.speechDisability, disabilitySupport.otherDisability].all (fun reason =>
  arrangements.activeStatus (.established, fun k =>
    if k == disabilitySupport.beneficiary then .established else one reason .established k) == .established)
#guard arrangements.activeStatus (.established, fun k =>
  if k == disabilitySupport.beneficiary then .established else .undetermined) == .undetermined
#guard arrangements.activeStatus (.established, one disabilitySupport.beneficiary) == .negated

#guard materialAssistance.termEntries.any (fun r => r.spelling == "物质帮助" && r.declaresTerm)
#guard developAssistanceSystems.termEntries.any (fun r => r.spelling == "社会保险" && r.declaresTerm)
#guard developAssistanceSystems.termEntries.any (fun r => r.spelling == "社会救济" && r.declaresTerm)
#print axioms materialAssistance.rightToAssistance

#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 6
private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.quotation.startsWith "中华人民共和国公民")).all fun row =>
  row.tree.constituentSpans.any fun condition =>
    spanText row condition.span == "在年老、疾病或者丧失劳动能力的情况下" &&
    row.tree.constituentSpans.any (fun entitlement =>
      spanText row entitlement.span == "有从国家和社会获得物质帮助的权利" &&
        entitlement.parent == condition.parent)
