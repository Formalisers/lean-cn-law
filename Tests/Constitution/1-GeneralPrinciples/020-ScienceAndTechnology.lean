import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«020-ScienceAndTechnology»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Semantics.Constitution CnLaw.Objects
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.ScienceAndTechnology

private def sentences := article20.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

private def model := scienceAndTechnology.model.expected
#guard scienceAndTechnology.naturalScience != scienceAndTechnology.socialScience
#guard scienceAndTechnology.scienceKnowledge != scienceAndTechnology.technicalKnowledge
#guard scienceAndTechnology.awardPolicy.effect == .duty
#guard scienceAndTechnology.awardPolicy.activeStatus .undetermined == .undetermined

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    let rs := sentences.filter (fun row => row.source.provision.edition == ref.key)
    (sourceAt? ref 20 1).any fun src =>
      !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

#guard model.policyTargets scienceAndTechnology.state ==
  [(.duty, scienceAndTechnology.developScience, scienceAndTechnology.naturalScience),
   (.duty, scienceAndTechnology.developScience, scienceAndTechnology.socialScience),
   (.duty, scienceAndTechnology.popularizeKnowledge, scienceAndTechnology.scienceKnowledge),
   (.duty, scienceAndTechnology.popularizeKnowledge, scienceAndTechnology.technicalKnowledge)]

private def awardScope (research invention : FactStatus) :=
  model.awardScope .established scienceAndTechnology.state
    (fun id => if id == scienceAndTechnology.researchResult then research
      else if id == scienceAndTechnology.invention then invention else .negated)

#guard awardScope .established .negated == (.established, .duty)
#guard awardScope .negated .established == (.established, .duty)
#guard awardScope .negated .undetermined == (.undetermined, .duty)
#guard awardScope .negated .negated == (.negated, .duty)
#guard model.awardScope .established scienceAndTechnology.state
  (fun id => if id == scienceAndTechnology.technicalKnowledge then .established else .negated)
  == (.negated, .duty)

#guard ["自然科学", "社会科学", "科学研究成果", "技术发明创造"].all fun spelling =>
  scienceAndTechnology.termEntries.any (fun e => e.declaresTerm && e.spelling == spelling &&
    e.source.provision.edition == "1982-12-04")

#guard (scienceAndTechnology.detailedPolicy scienceAndTechnology.state (fun _ _ property =>
    if property == scienceAndTechnology.knowledge then .undetermined else .established)).map (·.2.2.2)
  == [.established, .established, .undetermined, .undetermined]

private def documentedResult : ObjectId := ⟨"case.research-result"⟩
private def otherResearch : ObjectId := ⟨"case.unrelated-result"⟩
private def resultOn (corroborated : ObjectId) (research : FactStatus) :=
  scienceAndTechnology.awardForObject .established scienceAndTechnology.state documentedResult
    (fun id category => if id == documentedResult && category == scienceAndTechnology.researchResult
      then .established else .negated)
    (fun id category facet =>
      if id != corroborated || category != scienceAndTechnology.researchResult then .negated
      else if facet == scienceAndTechnology.research then research else .established)

#guard resultOn documentedResult .established == (.established, .duty)
#guard resultOn documentedResult .undetermined == (.undetermined, .duty)
#guard resultOn otherResearch .established == (.negated, .duty)
