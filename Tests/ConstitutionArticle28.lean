import CnLaw.Semantics.Constitution.GeneralPrinciples.PublicOrder

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.PublicOrder

private def sentences := article28.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

#guard (maintainPublicOrder.modelAt .amended1993).any (fun m =>
  m.expected.2.1 (.established, .negated, .established, .negated, .negated) == .established)
#guard (maintainPublicOrder.modelAt .amended1999).any (fun m =>
  m.expected.2.1 (.established, .negated, .established, .negated, .established) == .negated)
#guard (maintainPublicOrder.modelAt .amended2018).any (fun m =>
  m.expected.2.1 (.established, .negated, .negated, .established, .undetermined) == .undetermined)
#guard (maintainPublicOrder.modelAt .amended2018).any (fun m =>
  m.expected.2.1 (.established, .negated, .negated, .established, .established) == .established)
#guard (maintainPublicOrder.modelAt .amended2018).any (fun m =>
  m.expected.2.2.1 (.established, .established, .negated, .negated, .undetermined) == .undetermined &&
  m.expected.2.2.2 (.established, .undetermined) == .undetermined)
