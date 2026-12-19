import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«022-CultureAndHeritage»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.CultureAndHeritage

private def sentences := article22.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def culture := developCulture.model.expected
#guard culture.modality == .duty
#guard culture.serviceGoals .established .established == .established
#guard culture.serviceGoals .established .undetermined == .undetermined
#guard [developCulture.library, developCulture.museum, developCulture.culturalCenter].eraseDups.length == 3

private def heritage := protectHeritage.model.expected.protection
#guard heritage.effect == .duty
#guard heritage.activeStatus (.established, .established, .negated, .negated) == .established
#guard heritage.activeStatus (.established, .negated, .established, .negated) == .established
#guard heritage.activeStatus (.established, .negated, .negated, .established) == .established
#guard heritage.activeStatus (.established, .negated, .negated, .undetermined) == .undetermined
#guard heritage.activeStatus (.established, .negated, .negated, .negated) == .negated

private def culturalList :=
  "文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业"

private def spansOf (row : SentenceProjection) (text : String) :=
  row.tree.constituentSpans.filter fun part =>
    ((row.source.quotation.drop part.span.1).take (part.span.2 - part.span.1)).toString == text

#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  (spansOf row "为人民服务、为社会主义服务的").any (fun modifier =>
    modifier.parent.isSome && (spansOf row culturalList).any (·.parent == modifier.parent)) &&
  row.tree.subtrees.any fun part =>
    part.value.cat.review.any fun review =>
      review.scope.any fun entry => entry.1 == "句法候选（非默认）"

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2].all fun p =>
      let rs := sentences.filter (fun r =>
        r.source.provision.edition == ref.key && r.source.provision.paragraph == toString p)
      (sourceAt? ref 22 p).any fun source =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == source.quotation)

private def goalsFor (choice : Option Lean.Name) (which : ObjectId) : Option (Option FactStatus) :=
  (culturalGoalsFor choice (fun _ goal =>
    if goal == developCulture.peopleService then .established else .undetermined)).toOption.bind
    (fun rows => (rows.find? (·.1 == which)).map Prod.snd)

#guard goalsFor none developCulture.museum == some (some .undetermined)
#guard goalsFor (some `onlyLiterature) developCulture.museum == some none
#guard goalsFor (some `onlyLiterature) developCulture.literatureArts == some (some .undetermined)
#guard goalsFor none developCulture.publicCulture == none
#guard goalsFor (some `unknown) developCulture.museum == none

private def duty (site artifact precious other important : FactStatus) :=
  protectHeritage.model.expected.dutyFor .established protectHeritage.state (fun field =>
    if field == protectHeritage.historicSites then site
    else if field == protectHeritage.relic then artifact
    else if field == protectHeritage.precious then precious
    else if field == protectHeritage.heritage then other
    else if field == protectHeritage.important then important else .negated)

#guard duty .negated .established .undetermined .negated .established == .undetermined
#guard duty .negated .established .negated .established .negated == .negated
#guard duty .negated .negated .established .established .established == .established
#guard duty .established .negated .negated .negated .negated == .established

private def misattach (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let value := String.join (children.flatMap fun (child : ClauseTree ReviewTypeBinding) =>
      child.components.map (·.text))
    let note := label.cat.note.getD { description := "" }
    let shifted := if note.syntaxRef == some `literatureOnly then some { note with syntaxRef := none }
      else if value == "出版发行事业" then some { note with syntaxRef := some `literatureOnly }
      else label.cat.note
    let result := match label with
      | .phrase category relation => .phrase { category with note := shifted } relation
      | _ => label
    RoseTree.node result children
#guard
  let original := developCulture.syntax
  let wrong := misattach original
  (original.components.map (·.text)) == (wrong.components.map (·.text)) &&
  wrong.syntaxReferenceProblems.isEmpty &&
  match selectCulturalScope wrong (some `onlyLiterature) with
  | .error .invalidCandidateTree => true
  | _ => false

#guard (culture.duties developCulture.state).filterMap (fun (kind, action, target) =>
  if kind == .duty && action == developCulture.conductCulture then some target else none)
  == [developCulture.publicCulture]
#guard (protectHeritage.termEntries.any fun e => e.declaresTerm && e.spelling == "历史文化遗产")

#guard (developCulture.dutyCoverage developCulture.state
  (fun action obj feature =>
    if action == developCulture.conductCulture && obj == developCulture.publicCulture &&
      feature == developCulture.massScope then .undetermined else .established)).filter
  (fun entry => entry.2.2.2 == .undetermined) ==
  [(.duty, developCulture.conductCulture, developCulture.publicCulture, .undetermined)]

private def testedRelic : ObjectId := ⟨"case.relic"⟩
private def relicDuty (matching : Bool) (value : FactStatus) :=
  protectHeritage.dutyForObject .established protectHeritage.state testedRelic
    (fun id kind => if id == testedRelic && kind == protectHeritage.relic then .established else .negated)
    (fun id kind facet =>
      if matching && id == testedRelic && kind == protectHeritage.relic &&
        facet == protectHeritage.precious then value else .negated)

#guard relicDuty true .established == .established
#guard relicDuty true .undetermined == .undetermined
#guard relicDuty false .established == .negated
