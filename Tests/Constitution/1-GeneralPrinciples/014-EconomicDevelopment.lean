import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«014-EconomicDevelopment»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Semantics.Constitution CnLaw.LegalModel
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.EconomicDevelopment

private def sentences := article14.reviewProjection.sentences
#guard sentences.length == 20
#guard (sentences.filter (·.source.provision.paragraph == "4")).map (·.source.provision.edition)
  == ["2004-03-14", "2018-03-11"]
#guard (sentences.filter (·.legacyDeclarationKey == `developProductivity)).length == 6

private def means := developProductivity.model.expected
#guard means.modality == .purpose
#guard (means.actionTargets.map (·.1)).eraseDups.length == 5
#guard means.actionTargets.length == 7
#guard (means.actionTargets.filterMap fun (action, target) =>
  if action == developProductivity.developWorkers then some target else none)
  == [developProductivity.workerInitiative, developProductivity.skills]
#guard (means.actionTargets.filterMap fun (action, target) =>
  if action == developProductivity.improveManagement then some target else none)
  == [developProductivity.economicManagement, developProductivity.enterpriseManagement]
#guard [means.productivity, means.economicBenefit, developProductivity.productiveForces].eraseDups.length == 3
#guard economize.model.expected.modality == .purpose

private def improvement := improveLiving.model.expected.improvement
#guard improvement (.established, .established, .negated) == (.established, .negated)
#guard improvement (.established, .negated, .established) == (.negated, .established)
#guard improvement (.undetermined, .established, .established) == (.undetermined, .undetermined)

private def security := establishSocialSecurity.model.expected
#guard security.duty.effect == .duty
#guard security.duty.activeStatus .established == .established
#guard security.suitability .established .negated == .negated
#guard security.suitability .established .undetermined == .undetermined

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2, 3, 4].all fun p =>
      let rs := sentences.filter (fun r =>
        r.source.provision.edition == ref.key && r.source.provision.paragraph == toString p)
      match sourceAt? ref 14 p with
      | none => rs.isEmpty
      | some source => !rs.isEmpty && String.join (rs.map (·.source.quotation)) == source.quotation)

private def policyResults (production : FactStatus) :=
  improveLiving.model.expected.policies .established improveLiving.state (fun id =>
    if id == improveLiving.productionBasis then production
    else if id == improveLiving.arrange || id == improveLiving.balance then .established else .negated)
    (fun relation destination => if relation != improveLiving.progressively then .negated else
      if destination == improveLiving.materialLife then .established else .undetermined)

#guard policyResults .undetermined ==
  [(improveLiving.arrange, .established), (improveLiving.balance, .established),
   (improveLiving.materialLife, .undetermined), (improveLiving.culturalLife, .undetermined)]
#guard policyResults .established ==
  [(improveLiving.arrange, .established), (improveLiving.balance, .established),
   (improveLiving.materialLife, .established), (improveLiving.culturalLife, .undetermined)]
#guard policyResults .negated ==
  [(improveLiving.arrange, .established), (improveLiving.balance, .established),
   (improveLiving.materialLife, .negated), (improveLiving.culturalLife, .negated)]

private def securityWithFit (fit : FactStatus) :=
  security.evaluate .established establishSocialSecurity.state
    (fun system => if system == establishSocialSecurity.system then .established else .negated)
    (fun system level => if system == establishSocialSecurity.system &&
       level == establishSocialSecurity.level then fit else .negated)

#guard securityWithFit .undetermined == (.established, .undetermined, .duty)
#guard securityWithFit .negated == (.established, .negated, .duty)
#guard securityWithFit .established == (.established, .established, .duty)
#guard establishSocialSecurity.termEntries.any
  (fun occ => occ.declaresTerm && occ.spelling == "社会保障制度" &&
    occ.source.provision.edition == "2004-03-14" &&
    !(occ.recordedWindows.any (fun w => w.1 == "1999-03-15")))

#guard developProductivity.syntax.matchesSyntaxAttachment `sharedProductivityPurpose
  [] ["国家"] "以不断提高劳动生产率和经济效益"
#guard (productivityPurposeFor none).toOption ==
  some ([developProductivity.productivity, developProductivity.economicBenefit],
        some developProductivity.productiveForces)
#guard (productivityPurposeFor (some `sharedProductivityPurpose)).toOption ==
  some ([developProductivity.productivity, developProductivity.economicBenefit,
         developProductivity.productiveForces], none)
#guard (productivityPurposeFor (some `notAnArticle14Reading)).toOption.isNone

private def movePurposeTarget (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let leaves := label.terminal?.toList.map (fun (_, word) => word.text) ++
      children.flatMap (fun (node : ClauseTree ReviewTypeBinding) => node.components.map (·.text))
    let text := String.join leaves
    let note := label.cat.note.getD { description := "" }
    let newNote :=
      if note.syntaxRef == some `productivityPurposes then some { note with syntaxRef := none }
      else if text == "不断提高劳动生产率和经济效益" then
        some { note with syntaxRef := some `productivityPurposes }
      else label.cat.note
    let result := match label with
      | .phrase cat kind => .phrase { cat with note := newNote } kind
      | other => other
    RoseTree.node result children

#guard
  let input := developProductivity.syntax
  let moved := movePurposeTarget input
  (input.components.map (·.text)) == (moved.components.map (·.text)) &&
  moved.syntaxReferenceProblems.isEmpty &&
  match productivityPurposeForTree moved (some `sharedProductivityPurpose) with
  | .error .invalidCandidateTree => true
  | _ => false

private def measuresWithSkills (skillEvidence : FactStatus) :=
  developProductivity.assessMeasures .established developProductivity.state (fun _ _ => .established)
    (fun action target feature =>
      if action == developProductivity.developWorkers && target == developProductivity.skills &&
        feature == developProductivity.skillDomain then skillEvidence else .established)
#guard (measuresWithSkills .undetermined).filter (fun x => x.2.2 == .undetermined) ==
  [(developProductivity.developWorkers, developProductivity.skills, .undetermined)]
#guard (measuresWithSkills .negated).filter (fun x => x.2.2 == .negated) ==
  [(developProductivity.developWorkers, developProductivity.skills, .negated)]
#guard (measuresWithSkills .established).length == 7
#guard developProductivity.mainPredicate.2.1 == developProductivity.productiveForces
#guard (developProductivity.purposeFacets.map (·.2.1)) ==
  [developProductivity.productivity, developProductivity.economicBenefit]

#guard economize.policyActions .established economize.state
  (fun action target => if action == economize.practiceThrift && target == economize.thrift
    then .established else .undetermined) ==
    [(economize.practiceThrift, .established), (economize.opposeWaste, .undetermined)]

#guard improveLiving.balanceByHolder .established improveLiving.state
  (fun act kind holder => if act == improveLiving.balance && kind == improveLiving.interest
    then if holder == Sum.inr improveLiving.collectiveInterestHolder then .undetermined else .established
    else .negated) ==
  [(Sum.inl improveLiving.nationalInterestHolder, .established),
   (Sum.inr improveLiving.collectiveInterestHolder, .undetermined),
   (Sum.inr improveLiving.personalInterestHolder, .established)]
#guard improveLiving.lifeAspects .established improveLiving.state
  (fun foundation develop production => if foundation == improveLiving.productionBasis &&
    develop == improveLiving.developProduction && production == improveLiving.production then .established else .negated)
  (fun act manner life kind =>
    if act != improveLiving.improve || manner != improveLiving.progressively then .negated
    else if life == improveLiving.materialLife && kind == improveLiving.materialAspect then .established
    else .undetermined) == [(improveLiving.materialLife, .established), (improveLiving.culturalLife, .undetermined)]

#guard establishSocialSecurity.actionsForSystem .established establishSocialSecurity.state
  (fun act sys => if act == establishSocialSecurity.establish && sys == establishSocialSecurity.system
    then .established else .negated)
  (fun _ _ _ => .undetermined) == (.established,
    [(establishSocialSecurity.establish, .established), (establishSocialSecurity.improveSystem, .negated)],
    .undetermined)
