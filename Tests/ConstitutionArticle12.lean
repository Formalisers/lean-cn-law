import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«012-PublicProperty»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.PublicProperty

private def sentences := article12.reviewProjection.sentences
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12

#guard inviolability.model.expected.principle == .purpose
#guard inviolability.termEntries.any (fun occ =>
  occ.declaresTerm && occ.spelling == "社会主义的公共财产" && occ.source.provision.edition == "1982-12-04")
#guard protectProperty.model.expected.dutyFor .established protectProperty.state
    (fun id => if id == inviolability.property then .undetermined else .negated)
  == (.undetermined, .duty, protectProperty.protection)
#guard protectProperty.model.expected.rule.effect == .duty
#guard protectProperty.model.expected.rule.activeStatus (.established, .undetermined) == .undetermined

private def rule := prohibitPropertyHarm.model.expected.rule
#guard rule.effect == .prohibition
-- Either kind of property suffices, and so does either prohibited act.
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .established, .negated)
  == .established
#guard rule.activeStatus (.established, .negated, .established, .negated, .established, .negated, .established)
  == .established
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .negated, .undetermined)
  == .undetermined
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .negated, .negated)
  == .negated
#guard rule.activeStatus (.undetermined, .negated, .established, .established, .negated, .established, .negated)
  == .undetermined


#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2].all fun p =>
      let rs := sentences.filter (fun row =>
        row.source.provision.edition == ref.key && row.source.provision.paragraph == toString p)
      (sourceAt? ref 12 p).any fun original =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == original.quotation)

private def decision := prohibitPropertyHarm.model.expected.decision

private def exact (expected : ObjectId) (strength : FactStatus) (actual : ObjectId) :=
  if actual == expected then strength else .negated

-- Nothing in the “any means” phrase narrows the combinations of actors,
-- conducts or ownership classes. Every 2 × 2 × 2 case is live in this query.
#guard [prohibitPropertyHarm.organization, prohibitPropertyHarm.person].all fun who =>
  [prohibitPropertyHarm.encroach, prohibitPropertyHarm.destroy].all fun act =>
    [prohibitPropertyHarm.stateAssets, prohibitPropertyHarm.collectiveAssets].all fun owns =>
      decision .established (exact who .established) (exact act .established) (exact owns .established)
        == some (.established, .prohibition) &&
      decision .established (exact who .established) (exact act .established) (exact owns .undetermined)
        == some (.undetermined, .prohibition)

#guard decision .established (exact prohibitPropertyHarm.organization .established)
    (exact prohibitPropertyHarm.encroach .established) (exact inviolability.property .established)
  == some (.negated, .prohibition)
#guard decision .established (exact prohibitPropertyHarm.person .established)
    (fun _ => .negated) (exact prohibitPropertyHarm.collectiveAssets .established)
  == some (.negated, .prohibition)

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  row.tree.subtrees.any (fun node => String.join (Tree.tokens node) == whole &&
    parts.all (fun part => node.children.any (fun child => String.join (Tree.tokens child) == part)))

#guard (sentences.filter (·.legacyDeclarationKey == `prohibitPropertyHarm)).all fun row =>
  childrenHave row "用任何手段侵占或者破坏国家的和集体的财产"
    ["用任何手段", "侵占或者破坏", "国家的和集体的财产"] &&
  childrenHave row "国家的和集体的财产" ["国家的和集体的", "财产"]

private def attachmentText (tree : Tree) (path : List Nat) : Option String :=
  (tree.atPath? path).map (String.join ∘ Tree.tokens)

#guard (sentences.filter (·.legacyDeclarationKey == `prohibitPropertyHarm)).all fun row =>
  row.sharedAdjunctAttachments.map (fun edge =>
    (attachmentText row.tree edge.source, attachmentText row.tree edge.target, edge.distribution)) ==
  [(some "用任何手段", some "侵占", .distributive), (some "用任何手段", some "破坏", .distributive)]

#guard inviolability.publicPropertyClassification.subject == inviolability.property
#guard inviolability.publicPropertyClassification.property.1 == inviolability.propertyDomain
#guard inviolability.inviolableObject.property.2 != prohibitPropertyHarm.encroach
#guard prohibitPropertyHarm.ownershipObject.subject == inviolability.propertyDomain
private def house : ObjectId := ⟨"fact.example.house"⟩
private def otherAsset : ObjectId := ⟨"fact.example.otherAsset"⟩

private def titleOn (expected : ObjectId) (actual domain owner : ObjectId) : FactStatus :=
  if actual == expected && domain == inviolability.propertyDomain &&
    owner == prohibitPropertyHarm.collectiveAssets then .established else .negated

private def damageOn (actual : ObjectId) : ObjectId → FactStatus :=
  if actual == house then exact prohibitPropertyHarm.destroy .established else fun _ => .negated

#guard prohibitPropertyHarm.decisionOnAsset .established
    (exact prohibitPropertyHarm.person .established) (some house) damageOn (titleOn house)
  == some (.established, .prohibition)
-- Ownership evidence for a different asset cannot be combined with this damage.
#guard prohibitPropertyHarm.decisionOnAsset .established
    (exact prohibitPropertyHarm.person .established) (some house) damageOn (titleOn otherAsset)
  == some (.negated, .prohibition)
#guard prohibitPropertyHarm.decisionOnAsset .established
    (exact prohibitPropertyHarm.person .established) none damageOn (titleOn house)
  == some (.undetermined, .prohibition)
