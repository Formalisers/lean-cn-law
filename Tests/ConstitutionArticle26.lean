import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«026-Environment»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution CnLaw.Objects
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.Environment

private def sentences := article26.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def environment := protectEnvironment.model.expected
#guard environment.protection.effect == .duty
#guard environment.protection.activeStatus (.established, .negated, .established, .established, .negated)
  == .established
#guard environment.protection.activeStatus (.established, .established, .negated, .negated, .established)
  == .established
#guard environment.protection.activeStatus (.established, .established, .negated, .negated, .undetermined)
  == .undetermined
#guard environment.abatement.effect == .duty
#guard environment.abatement.activeStatus (.established, .negated, .established, .negated, .established)
  == .established
#guard environment.abatement.activeStatus (.established, .established, .negated, .negated, .undetermined)
  == .undetermined

private def forestry := forests.model.expected
#guard forestry.planting.effect == .duty
#guard forestry.planting.activeStatus (.established, .negated, .established, .established) == .established
#guard forestry.planting.activeStatus (.established, .established, .negated, .negated) == .negated
#guard forestry.conservation.effect == .duty
#guard forestry.conservation.activeStatus (.established, .established) == .established

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2].all fun p =>
      let rs := sentences.filter (fun row => row.source.provision.edition == ref.key &&
        row.source.provision.paragraph == toString p)
      (sourceAt? ref 26 p).any fun src =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

private def eligibleRows (action target : ObjectId) (status : FactStatus) :=
  let rows := environment.inquiries .established protectEnvironment.state
    (fun id => if id == target then .established else .negated)
    (fun function object => if function == action && object == target then status else .negated)
  rows.filter (fun row => row.2.2.2 != .negated)

#guard [protectEnvironment.protect, protectEnvironment.improve].all fun action =>
  [protectEnvironment.livingEnvironment, protectEnvironment.ecologicalEnvironment].all fun target =>
    eligibleRows action target .established == [(.duty, action, target, .established)]
#guard [protectEnvironment.prevent, protectEnvironment.remedy].all fun action =>
  [protectEnvironment.pollution, protectEnvironment.otherHazard].all fun target =>
    eligibleRows action target .undetermined == [(.duty, action, target, .undetermined)]
#guard (eligibleRows protectEnvironment.remedy protectEnvironment.livingEnvironment .established).isEmpty

#guard (forestry.duties .established forests.state (fun _ => .established) (fun action _ =>
  if action == forests.protectTrees then .established else .negated)) ==
  [(.duty, forests.organizePlanting, forests.plantingTrees, .negated),
   (.duty, forests.encouragePlanting, forests.plantingTrees, .negated),
   (.duty, forests.protectTrees, forests.trees, .established)]
#guard ["生活环境", "生态环境", "污染"].all fun word =>
  protectEnvironment.termEntries.any (fun e => e.declaresTerm && e.spelling == word)

private def testedEnvironment : ObjectId := ⟨"case.environment"⟩
private def inquiryOn (entity : ObjectId) (knownNature : FactStatus) :=
  protectEnvironment.inquiryForObject .established protectEnvironment.state testedEnvironment
    (fun id category => if id == entity && category == protectEnvironment.ecologicalEnvironment
      then .established else .negated)
    (fun id action category => if id == testedEnvironment && action == protectEnvironment.improve &&
      category == protectEnvironment.ecologicalEnvironment then .established else .negated)
    (fun id category facet => if id == entity && category == protectEnvironment.ecologicalEnvironment &&
      facet == protectEnvironment.ecologicalScope then knownNature else .negated)

#guard (inquiryOn testedEnvironment .established).filter (·.2.2.2 == .established)
  == [(.duty, protectEnvironment.improve, protectEnvironment.ecologicalEnvironment, .established)]
#guard (inquiryOn testedEnvironment .undetermined).filter (·.2.2.2 == .undetermined)
  == [(.duty, protectEnvironment.improve, protectEnvironment.ecologicalEnvironment, .undetermined)]
#guard (inquiryOn forests.plantedTree .established).all (·.2.2.2 == .negated)
#guard forests.plantingStages.2.2.2 == forests.plantingTrees
