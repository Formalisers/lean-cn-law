import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«024-CivicEducation»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.CivicEducation

private def sentences := article24.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def civic := buildCivicCulture.model.expected
#guard civic.modality == .duty
#guard civic.communityMeasures (.established, .established, .negated, .established) == .established
#guard civic.communityMeasures (.established, .negated, .established, .established) == .established
#guard civic.communityMeasures (.undetermined, .established, .established, .established) == .undetermined

#guard (civicAdvocacy.modelAt .amended2004).any (fun m => m.expected.2.1.isNone && m.expected.2.2.1 == .purpose)
#guard (civicAdvocacy.modelAt .amended2018).any (fun m =>
  m.expected.2.1 == some civicAdvocacy.coreValues && m.expected.2.2.1 == .purpose)

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2].all fun p =>
      let rs := sentences.filter (fun row => row.source.provision.edition == ref.key &&
        row.source.provision.paragraph == toString p)
      (sourceAt? ref 24 p).any fun src =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

#guard (civic.educationFor .established (fun word =>
  if word == buildCivicCulture.discipline then .established else .undetermined)) ==
  [(buildCivicCulture.ideals, .undetermined), (buildCivicCulture.ethics, .undetermined),
   (buildCivicCulture.culture, .undetermined), (buildCivicCulture.discipline, .established),
   (buildCivicCulture.legalEducation, .undetermined)]
#guard (civic.communityFor (fun id => if id == buildCivicCulture.urbanRuralCommunities then .established else .negated)
  (fun a o => if a == buildCivicCulture.enact && o == buildCivicCulture.conventions then .established
    else .undetermined)).filter (fun row => row.2.2 == .established) ==
  [(buildCivicCulture.enact, buildCivicCulture.conventions, .established)]

private def policies (e : Edition) :=
  (civicAdvocacy.modelAt e).map fun m => m.expected.2.2.2.1 civicAdvocacy.state

#guard (policies .amended2004).any (fun rows => !(rows.any (·.2 == civicAdvocacy.coreValues)))
#guard (policies .amended2018).any (fun rows =>
  rows.contains (.purpose, civicAdvocacy.coreValues) &&
  rows.contains (.purpose, civicAdvocacy.corruptThought) &&
  rows.all (fun row => row.1 != .prohibition && row.1 != .penalty))
#guard (civicAdvocacy.modelAt .amended2018).any (fun m => m.expected.2.2.2.2 ==
  [(civicAdvocacy.publicEducation, [civicAdvocacy.patriotism, civicAdvocacy.collectivism,
    civicAdvocacy.internationalism, civicAdvocacy.communism]),
   (civicAdvocacy.materialistEducation, [civicAdvocacy.dialectical, civicAdvocacy.historical])])

#guard !(civicAdvocacy.termOccurrencesAt .amended2004).any (·.spelling == "社会主义核心价值观")
#guard (civicAdvocacy.termOccurrencesAt .amended2018).any (fun e =>
  e.declaresTerm && e.spelling == "社会主义核心价值观")

private def eraseCoreValueModel (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let changed := match label with
      | .terminal cate token =>
        if token.text == "价值观" then .terminal { cate with tokenLayout := .token, anchor := none } token
        else label
      | _ => label
    RoseTree.node changed children
#guard ((civicAdvocacy.retainedSyntax .amended2018).join).any fun tree =>
  let bad := eraseCoreValueModel tree
  (tree.components.map (·.text)) == (bad.components.map (·.text)) &&
  (civicAdvocacy.retainedSource.evaluate .amended2018 bad).isNone

#guard (buildCivicCulture.educationMeasuresFor .established buildCivicCulture.state
    (fun action school subject =>
      if action == buildCivicCulture.popularize && school == buildCivicCulture.sharedEducation &&
        subject == buildCivicCulture.legalEducation then .undetermined else .established)).filter
      (·.2 == .undetermined) == [(buildCivicCulture.legalEducation, .undetermined)]
#guard (buildCivicCulture.communityForContext
    (fun rural diversity bounds group =>
      if rural == buildCivicCulture.urbanRural && diversity == buildCivicCulture.scopeDiversity &&
        bounds == buildCivicCulture.localScope && group == buildCivicCulture.participants
        then .established else .negated)
    (fun action kind =>
      if action == buildCivicCulture.implement && kind == buildCivicCulture.conventions
      then .established else .negated)).filter (·.2.2 == .established)
  == [(buildCivicCulture.implement, buildCivicCulture.conventions, .established)]

private def detailedCivic (edition : Edition) :=
  civicPolicyEvidenceAt edition civicAdvocacy.state (fun action object property =>
      if action == civicAdvocacy.advocate && object == civicAdvocacy.coreValues &&
        property == civicAdvocacy.coreCharacter then .established
      else if action == civicAdvocacy.corruptThought && object == civicAdvocacy.feudal &&
        property == civicAdvocacy.corrupt then .undetermined else .negated)

#guard (detailedCivic .amended2004).any
  (fun all => !(all.any (fun row => row.2.1 == civicAdvocacy.coreValues)))
#guard (detailedCivic .amended2018).any
  (fun all => all.contains (.purpose, civicAdvocacy.coreValues, .established) &&
    all.contains (.purpose, civicAdvocacy.feudal, .undetermined) &&
    all.all (fun row => row.1 != .prohibition && row.1 != .penalty))

private def unbindCivicWord (key : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal category token =>
        if category.anchor.any (·.slot == key) then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else label
      | other => other
    RoseTree.node result children
#guard ((civicAdvocacy.retainedSyntax .amended2018).join).any fun original =>
  let changed := unbindCivicWord `advocate original
  (changed.components.map (·.text)) == (original.components.map (·.text)) &&
    (civicAdvocacy.retainedSource.evaluate .amended2018 changed).isNone
