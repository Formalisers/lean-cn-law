import CnLaw.Semantics.Constitution.GeneralPrinciples.StateEnterprise

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.StateEnterprise

private def sentences := article16.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard operateAutonomously.stateRun != operateAutonomously.stateOwned

#guard (operateAutonomously.modelAt .enacted1982).any (fun m =>
  m.expected.2.effect == .right &&
  m.expected.2.activeStatus (.established, .established, .established, .established, .negated) == .negated)
#guard (operateAutonomously.modelAt .amended1988).any (fun m =>
  m.expected.2.activeStatus (.established, .established, .established, .undetermined, .established)
    == .undetermined)
#guard (operateAutonomously.modelAt .amended1993).any (fun m =>
  m.expected.2.activeStatus (.established, .established, .established, .undetermined, .negated) == .established)
#guard (operateAutonomously.modelAt .amended2018).any (fun m =>
  m.expected.2.activeStatus (.established, .established, .undetermined, .established, .established)
    == .undetermined)

#guard (democraticManagement.modelAt .enacted1982).any (fun m => m.expected.1 == operateAutonomously.stateRun)
#guard (democraticManagement.modelAt .amended2018).any (fun m =>
  m.expected.1 == operateAutonomously.stateOwned && m.expected.2.1.effect == .duty &&
  m.expected.2.1.activeStatus (.established, .established) == .established &&
  m.expected.2.2 (.established, .negated, .established) == .established &&
  m.expected.2.2 (.established, .negated, .undetermined) == .undetermined &&
  m.expected.2.2 (.negated, .established, .negated) == .negated)
