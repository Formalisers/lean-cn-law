import CnLaw.Semantics.Constitution.GeneralPrinciples.CollectiveEnterprise

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.CollectiveEnterprise

private def sentences := article17.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

#guard (economicAutonomy.modelAt .enacted1982).any (fun m =>
  m.expected.2.effect == .right &&
  m.expected.2.activeStatus (.established, .established, .established, .negated) == .negated)
#guard (economicAutonomy.modelAt .amended1993).any (fun m =>
  m.expected.2.activeStatus (.established, .established, .established, .negated) == .established)
#guard (economicAutonomy.modelAt .amended2018).any (fun m =>
  m.expected.2.activeStatus (.established, .established, .undetermined, .established) == .undetermined)

#guard (democraticGovernance.modelAt .amended1988).any (fun m =>
  m.expected.2.2 (.established, .established, .undetermined, .established, .established, .negated, .negated)
    == (.undetermined, .negated, .negated))
#guard (democraticGovernance.modelAt .amended1993).any (fun m =>
  m.expected.2.2 (.established, .established, .undetermined, .established, .negated, .established, .established)
    == (.negated, .established, .established))
#guard (democraticGovernance.modelAt .amended2018).any (fun m =>
  m.expected.2.1.effect == .duty &&
  m.expected.2.1.activeStatus (.established, .established, .undetermined) == .established &&
  m.expected.2.2 (.established, .established, .established, .undetermined, .established, .negated, .established)
    == (.undetermined, .negated, .undetermined))
