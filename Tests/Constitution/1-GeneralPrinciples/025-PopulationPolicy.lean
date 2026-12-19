import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«025-PopulationPolicy»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.PopulationPolicy

private def sentences := article25.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

private def model := populationPolicy.model.expected
#guard model.modality == .purpose
#guard populationPolicy.populationGrowth != populationPolicy.developmentPlan
#guard populationPolicy.policy != populationPolicy.developmentPlan
#guard model.alignment (.established, .established, .established) == .established
#guard model.alignment (.established, .established, .undetermined) == .undetermined
#guard model.alignment (.established, .undetermined, .established) == .undetermined
#guard model.alignment (.established, .established, .negated) == .negated

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    let rs := sentences.filter (fun row => row.source.provision.edition == ref.key)
    (sourceAt? ref 25 1).any fun src =>
      !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

private def assess (implementation fit : FactStatus) :=
  assessPopulationPolicy populationPolicy.syntax populationPolicy.state
    (fun key => if key == populationPolicy.populationGrowth || key == populationPolicy.developmentPlan
      then .established else .negated)
    (fun action policy => if action == populationPolicy.promote && policy == populationPolicy.policy
      then implementation else .negated)
    (fun relation growth plan => if relation == populationPolicy.compatibility &&
      growth == populationPolicy.populationGrowth && plan == populationPolicy.developmentPlan
      then fit else .negated)

#guard assess .established .undetermined == some (.established, .undetermined)
#guard assess .established .negated == some (.established, .negated)
#guard assess .undetermined .established == some (.undetermined, .established)

private def reversePurpose (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .phrase category kind =>
        if category.link == some (.purpose, some 2, some 0) then
          .phrase { category with link := some (.purpose, some 0, some 2) } kind else label
      | _ => label
    RoseTree.node result children
#guard
  let wrong := reversePurpose populationPolicy.syntax
  (wrong.components.map (·.text)) == (populationPolicy.syntax.components.map (·.text)) &&
  (assessPopulationPolicy wrong populationPolicy.state (fun _ => .established)
     (fun _ _ => .established) (fun _ _ _ => .established)).isNone
#guard ["计划生育", "经济和社会发展计划"].all fun text =>
  populationPolicy.termEntries.any (fun occ => occ.declaresTerm && occ.spelling == text)

private def typedAlignment (social : FactStatus) :=
  assessAlignmentWithEvidence populationPolicy.syntax populationPolicy.state
    (fun subject target => if subject == populationPolicy.population &&
      target == populationPolicy.populationGrowth then .established else .negated)
    (fun plan development dim =>
      if plan == populationPolicy.developmentPlan && development == populationPolicy.development then
        if dim == populationPolicy.economicScope then .established
        else if dim == populationPolicy.socialScope then social else .negated
      else .negated)
    (fun act policy kind => if act == populationPolicy.promote && policy == populationPolicy.policy &&
      kind == populationPolicy.birthPlanning then .established else .negated)
    (fun rel growth plan => if rel == populationPolicy.compatibility &&
      growth == populationPolicy.populationGrowth && plan == populationPolicy.developmentPlan
      then .established else .negated)
#guard typedAlignment .established == some (.established, .established)
#guard typedAlignment .undetermined == some (.established, .undetermined)
#guard typedAlignment .negated == some (.established, .negated)
