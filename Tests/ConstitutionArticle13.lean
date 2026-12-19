import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.PrivateProperty

private def sentences := article13.reviewProjection.sentences
#guard sentences.length == 14
#guard (sentences.filter (·.source.provision.paragraph == "3")).map (·.source.provision.edition)
  == ["2004-03-14", "2018-03-11"]
#guard (sentences.filter (·.legacyDeclarationKey == `protectInheritance)).length == 6

private def old := protectListedOwnership.model.expected.protection
#guard old.effect == .duty
#guard old.activeStatus (.established, .established, .established, .negated, .negated, .established, .negated)
  == .established
#guard old.activeStatus (.established, .established, .undetermined, .established, .negated, .negated, .negated)
  == .undetermined

private def inviolable := privatePropertyRight.model.expected.protection
#guard inviolable.effect == .right
#guard inviolable.activeStatus (.established, .established, .established, .negated) == .negated

#guard (protectInheritance.modelAt .amended1999).any (fun m =>
  m.expected.1 (.established, .established, .established, .established, .established, .established)
    == (.negated, .established))
#guard (protectInheritance.modelAt .amended2004).any (fun m =>
  m.expected.1 (.established, .established, .established, .established, .established, .negated)
    == (.established, .negated))
#guard (protectInheritance.modelAt .amended2018).any (fun m =>
  m.expected.1 (.established, .established, .established, .established, .undetermined, .established)
    == (.undetermined, .established))

-- Compare exactly the same facts in both editions. The property branch also
-- protects ownership after the change; the inheritance branch is unchanged.
example (facts : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :
    (protectInheritance.modelAt .amended1999).map (fun m => (m.expected.1 facts).2) =
      (protectInheritance.modelAt .amended2004).map (fun m => (m.expected.1 facts).2) := rfl

private def acquisition := acquirePrivateProperty.model.expected.acquisition
#guard acquirePrivateProperty.property == privatePropertyRight.model.expected.property
#guard acquisition
  (.established, .established, .established, .established, .established, .established, .negated, .established)
    == (.established, .established)
#guard acquisition
  (.established, .established, .established, .established, .established, .negated, .established, .established)
    == (.established, .established)
#guard acquisition
  (.established, .established, .established, .established, .established, .negated, .established, .negated)
    == (.established, .negated)
#guard acquisition
  (.established, .established, .established, .established, .undetermined, .negated, .established, .established)
    == (.undetermined, .undetermined)

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2, 3].all fun p =>
      let rs := sentences.filter (fun row =>
        row.source.provision.edition == ref.key && row.source.provision.paragraph == toString p)
      match sourceAt? ref 13 p with
      | none => rs.isEmpty
      | some src => !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

#guard protectListedOwnership.termEntries.any (fun e =>
  e.declaresTerm && e.spelling == "公民" && e.source.provision.edition == "1982-12-04")

#guard protectInheritance.historicalInheritance == protectInheritance.currentInheritance

private def protectionClaims (e : Edition) (property inherited : FactStatus) :=
  (protectInheritance.modelAt e).map fun m =>
    m.expected.2 .established protectInheritance.state
      (fun id => if id == protectListedOwnership.citizen || id == privatePropertyRight.property
        then .established else .negated)
      (fun key => if key == protectInheritance.law then .established else .negated)
      (fun key => if key == protectInheritance.propertyRights then property
        else if key == protectInheritance.historicalInheritance then inherited else .negated)

#guard protectionClaims .amended1999 .established .established == some (.negated, .established)
#guard protectionClaims .amended2004 .established .negated == some (.established, .negated)
#guard protectionClaims .amended2018 .undetermined .established == some (.undetermined, .established)

private def removeRightsMarker (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let updated := match tag with
      | .terminal category token =>
        if token.text == "权" then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else tag
      | _ => tag
    RoseTree.node updated children

#guard ([.amended1999, .amended2004] : List Edition).all fun e =>
  ((protectInheritance.retainedSyntax e).join).any fun tree =>
    let bad := removeRightsMarker tree
    (bad.components.map (·.text)) == (tree.components.map (·.text)) &&
    (protectInheritance.retainedSource.evaluate e bad).isNone

private def acquisitions (authorized exercised : ObjectId → FactStatus) :=
  acquirePrivateProperty.model.expected.acquisitionFor .established acquirePrivateProperty.state
    (fun key => if key == protectListedOwnership.citizen || key == privatePropertyRight.property
      then .established else .negated)
    (fun key => if key == acquirePrivateProperty.need || key == acquirePrivateProperty.basis
      then .established else .negated)
    authorized exercised

private def only (target : ObjectId) (key : ObjectId) : FactStatus :=
  if key == target then .established else .negated

#guard acquisitions (only acquirePrivateProperty.taking) (only acquirePrivateProperty.taking)
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .established))
#guard acquisitions (only acquirePrivateProperty.requisition) (only acquirePrivateProperty.requisition)
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .established))
-- An established exercise of the other, unproven action is not evidence that
-- this action was ever exercised. It cannot trigger its compensation duty.
#guard acquisitions (only acquirePrivateProperty.taking) (only acquirePrivateProperty.requisition)
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .negated))
#guard acquisitions (only acquirePrivateProperty.requisition) (fun _ => .undetermined)
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .undetermined))

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  row.tree.subtrees.any (fun node => String.join (Tree.tokens node) == whole &&
    parts.all (fun part => node.children.any (fun child => String.join (Tree.tokens child) == part)))

#guard (sentences.filter (·.legacyDeclarationKey == `protectInheritance)).all fun row =>
  if row.source.quotation.endsWith "私有财产权和继承权。" then
    childrenHave row "私有财产权和继承权" ["私有财产权", "和", "继承权"]
  else
    childrenHave row "私有财产的继承权" ["私有财产的", "继承权"]

#guard (sentences.filter (·.legacyDeclarationKey == `acquirePrivateProperty)).all fun row =>
  childrenHave row "实行征收或者征用并给予补偿" ["实行", "征收或者征用", "并", "给予补偿"]

#guard privatePropertyRight.termEntries.any (fun e =>
  !e.declaresTerm && e.spelling == "公民" &&
  e.recordedWindows.any (fun w => w.1 == "2018-03-11"))

private def olderOwner : ObjectId := ⟨"facts.citizen"⟩
private def olderHome : ObjectId := ⟨"facts.home"⟩
private def otherHome : ObjectId := ⟨"facts.otherHome"⟩

private def listedProtection (owned : ObjectId) (evidence : FactStatus) :=
  protectListedOwnership.protectionForAsset .established protectListedOwnership.state olderOwner olderHome
    (fun id cls => if id == olderOwner && cls == protectListedOwnership.citizen then .established else .negated)
    (fun obj cls => if obj == olderHome &&
      (cls == protectListedOwnership.house || cls == protectListedOwnership.lawfulAsset)
      then .established else .negated)
    (fun id asset right => if id == olderOwner && asset == owned &&
      right == protectListedOwnership.ownership then evidence else .negated)

#guard listedProtection olderHome .established == (.established, .duty, protectListedOwnership.ownership)
#guard listedProtection olderHome .undetermined == (.undetermined, .duty, protectListedOwnership.ownership)
#guard listedProtection otherHome .established == (.negated, .duty, protectListedOwnership.ownership)

private def modernProtection (owned : ObjectId) (valid : FactStatus) :=
  privatePropertyRight.protectionInContext .established olderOwner olderHome
    (fun who cls => if who == olderOwner && cls == protectListedOwnership.citizen
      then .established else .negated)
    (fun who asset cls => if who == olderOwner && asset == owned && cls == privatePropertyRight.privateCharacter
      then .established else .negated)
    (fun asset law => if asset == olderHome && law == privatePropertyRight.lawfulness then valid else .negated)

#guard modernProtection olderHome .established == (.established, .right)
#guard modernProtection olderHome .undetermined == (.undetermined, .right)
#guard modernProtection otherHome .established == (.negated, .right)

open acquirePrivateProperty in
private def modernAcquisition (lawfulAction exercisedAction exercisedAsset : ObjectId) :=
  acquisitionForAsset .established state olderOwner olderHome
    (fun owner id => if owner == olderOwner && id == citizenScope then .established else .negated)
    (fun owner asset cls => if owner == olderOwner && asset == olderHome && cls == privateCharacter
      then .established else .negated)
    (fun asset reason qual needId => if asset == olderHome && reason == interest && qual == publicPurpose &&
      needId == need then .established else .negated)
    (fun asset act law rule => if asset == olderHome && act == lawfulAction && law == statute && rule == basis
      then .established else .negated)
    (fun _ _ _ => .established)
    (fun asset scope act => if asset == exercisedAsset && scope == implementation && act == exercisedAction
      then .established else .negated)

#guard modernAcquisition acquirePrivateProperty.taking acquirePrivateProperty.taking olderHome
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .established))
#guard modernAcquisition acquirePrivateProperty.taking acquirePrivateProperty.requisition olderHome
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .negated))
#guard modernAcquisition acquirePrivateProperty.taking acquirePrivateProperty.taking otherHome
  == ((.power, .established), (.duty, acquirePrivateProperty.compensation, .negated))
