import CnLaw.Semantics.Constitution.GeneralPrinciples.PrivateProperty

open CnLaw CnLaw.Organization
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
  m.expected (.established, .established, .established, .established, .established, .established)
    == (.negated, .established))
#guard (protectInheritance.modelAt .amended2004).any (fun m =>
  m.expected (.established, .established, .established, .established, .established, .negated)
    == (.established, .negated))
#guard (protectInheritance.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .established, .established, .undetermined, .established)
    == (.undetermined, .established))

-- Compare exactly the same facts in both editions. The property branch also
-- protects ownership after the change; the inheritance branch is unchanged.
example (facts : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :
    (protectInheritance.modelAt .amended1999).map (fun m => (m.expected facts).2) =
      (protectInheritance.modelAt .amended2004).map (fun m => (m.expected facts).2) := rfl

private def acquisition := acquirePrivateProperty.model.expected.acquisition
#guard acquirePrivateProperty.model.expected.property == privatePropertyRight.model.expected.property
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
