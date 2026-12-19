import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.CollectiveEnterprise
open CnLaw.Semantics.Constitution.Education

private def sentences := article19.reviewProjection.sentences
#guard sentences.length == 30
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard [1, 2, 3, 4, 5].all fun p => (sentences.filter (·.source.provision.paragraph == toString p)).length == 6
#guard developEducation.model.expected.modality == .duty
#guard educationalStages.model.expected.modality == .duty

private def stages := educationalStages.model.expected
#guard (stages.priorities.map (·.2)).eraseDups.length == 6
#guard (stages.priorities.filterMap (fun (action, goal) =>
  if action == educationalStages.universalize then some goal else none))
  == [educationalStages.compulsoryPrimary]

private def participants := widerEducation.participants
#guard participants (.negated, .negated, .established, .negated) == .established
#guard participants (.negated, .negated, .negated, .undetermined) == .undetermined
#guard participants (.negated, .negated, .negated, .negated) == .negated

private def support := encourageSocialEducation.model.expected.support
#guard support.effect == .purpose
#guard support.activeStatus (.established, .negated, .established, .negated, .established) == .established
#guard support.activeStatus (.established, .negated, .negated, .established, .undetermined) == .undetermined
#guard support.activeStatus (.established, .established, .negated, .negated, .negated) == .negated
#guard promotePutonghua.model.expected.promotion == .duty

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2, 3, 4, 5].all fun p =>
      let rs := sentences.filter (fun r =>
        r.source.provision.edition == ref.key && r.source.provision.paragraph == toString p)
      (sourceAt? ref 19 p).any fun source =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == source.quotation)

private def educationFor (eligible : ObjectId) (status : FactStatus) :=
  widerEducation.model.expected.programs .established
    (fun id => if id == eligible then status else .negated)

#guard [widerEducation.workers, widerEducation.farmers,
  widerEducation.stateStaff, widerEducation.otherWorkers].all fun eligible =>
  let results := educationFor eligible .established
  results.1.all (·.2 == .established) && results.2.length == 5 &&
  results.2.all (·.2 == .established)
#guard (educationFor widerEducation.farmers .undetermined).2.all (·.2 == .undetermined)
#guard (educationFor widerEducation.farmers .negated).1.all (·.2 == .established)
#guard (educationFor widerEducation.farmers .negated).2.all (·.2 == .negated)

#guard encourageSocialEducation.model.expected.encourageFor .established
   (fun id => if id == economicAutonomy.organization then .established else .negated)
   (fun id => if id == encourageSocialEducation.schoolLegalBasis then .undetermined else .negated)
  == .undetermined
#guard encourageSocialEducation.model.expected.encourageFor .established
   (fun id => if id == encourageSocialEducation.otherSocial then .established else .negated)
   (fun id => if id == encourageSocialEducation.schoolLegalBasis then .established else .negated)
  == .established
#guard promotePutonghua.termEntries.any (fun e => e.declaresTerm && e.spelling == "普通话")

#guard developEducation.model.expected.duties developEducation.state ==
  [(.duty, developEducation.expansion, developEducation.education),
   (.duty, developEducation.advanceLiteracy, developEducation.literacy)]
#guard promotePutonghua.model.expected.policy promotePutonghua.state ==
  some (.duty, promotePutonghua.promote, promotePutonghua.putonghua)
#guard (promotePutonghua.model.expected.policy ⟨"other"⟩).isNone

#guard (educationalStages.stageEvidence .established educationalStages.state (fun _ _ => .established)
    (fun action target facet =>
      if action == educationalStages.universalize && target == educationalStages.compulsoryPrimary &&
         facet == educationalStages.compulsoryCharacter then .undetermined else .established)).filter
      (fun entry => entry.2.2 == .undetermined) ==
  [(educationalStages.universalize, educationalStages.compulsoryPrimary, .undetermined)]
#guard (developEducation.dutiesWithFacets developEducation.state
    (fun _ _ aspect => if aspect == developEducation.cultureAspect then .undetermined else .established)).map
      (·.2.2) == [.established, .undetermined]
#guard (widerEducation.scopeByObject .established widerEducation.state (fun _ => .negated)
    (fun _ _ _ => .established)).1.all (·.2 == .established)
#guard (widerEducation.scopeByObject .established widerEducation.state (fun _ => .negated)
    (fun _ _ _ => .established)).2.all (·.2 == .negated)

private def schoolOrganizer : ObjectId := ⟨"facts.education-organizer"⟩

private def systemEncouragement (stateBody : ObjectId) (authorization : FactStatus) :=
  encourageSocialEducation.encouragementFor .established encourageSocialEducation.state schoolOrganizer
    (fun _ _ => .negated)
    (fun who body country =>
      if who == schoolOrganizer && body == stateBody && country == encourageSocialEducation.institutionalState
        then .established else .negated)
    (fun who act subject statute provision =>
      if who == schoolOrganizer && act == encourageSocialEducation.operate &&
        subject == encourageSocialEducation.educationalEnterprise && statute == encourageSocialEducation.statute &&
        provision == encourageSocialEducation.schoolLegalBasis then authorization else .negated)

#guard systemEncouragement encourageSocialEducation.institutionBranch .established
  == (.established, .purpose, encourageSocialEducation.encourage)
#guard systemEncouragement encourageSocialEducation.enterpriseBranch .undetermined
  == (.undetermined, .purpose, encourageSocialEducation.encourage)
#guard systemEncouragement encourageSocialEducation.otherSocial .established
  == (.negated, .purpose, encourageSocialEducation.encourage)

#guard promotePutonghua.evidenceForPromotion promotePutonghua.state
  (fun obj verb region => if obj == promotePutonghua.putonghua &&
      verb == promotePutonghua.commonUsage && region == promotePutonghua.countrywide
    then .established else .negated) == some (.duty, .established)

private def childrenFor (tree : Tree) (text : String) (expected : List String) : Bool :=
  tree.subtrees.any (fun phrase =>
    String.join (Tree.tokens phrase) == text &&
    phrase.children.map (fun child => String.join (Tree.tokens child)) == expected)

#guard (sentences.filter (·.legacyDeclarationKey == `encourageSocialEducation)).all (fun row =>
  childrenFor row.tree "国家企业事业组织" ["国家", "企业事业组织"] &&
  childrenFor row.tree "企业事业组织" ["企业事业", "组织"] &&
  childrenFor row.tree "企业事业" ["企业", "事业"])
