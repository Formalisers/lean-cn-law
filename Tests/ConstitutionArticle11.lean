import CnLaw.Semantics.Constitution.GeneralPrinciples.NonPublicEconomy

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.NonPublicEconomy

private def sentences := article11.reviewProjection.sentences
#guard sentences.length == 24
private def rights := sentences.filter (·.legacyDeclarationKey == `protectRights)
#guard rights.length == 6
#guard rights.map (·.source.provision.paragraph) == ["1", "1", "1", "2", "2", "2"]

#guard individualSupplement.model.expected.supplement (.established, .established, .undetermined)
  == .undetermined
#guard marketComponent.model.expected.component (.established, .negated, .negated, .established, .established)
  == .established
#guard marketComponent.model.expected.component (.established, .established, .negated, .negated, .negated)
  == .negated
#guard marketComponent.model.expected.component (.established, .negated, .negated, .undetermined, .established)
  == .undetermined

#guard (protectRights.modelAt .enacted1982).any (fun m =>
  m.expected.activeStatus (.established, .negated, .established, .negated, .established) == .negated)
#guard (protectRights.modelAt .amended1999).any (fun m =>
  m.expected.activeStatus (.established, .negated, .established, .negated, .established) == .established)
#guard (protectRights.modelAt .amended1999).any (fun m =>
  m.expected.activeStatus (.established, .negated, .negated, .established, .established) == .negated)
#guard (protectRights.modelAt .amended2004).any (fun m =>
  m.expected.activeStatus (.established, .negated, .negated, .established, .established) == .established)
#guard (protectRights.modelAt .amended2018).any (fun m =>
  m.expected.activeStatus (.established, .established, .negated, .negated, .undetermined) == .undetermined)

#guard permitPrivateEconomy.model.expected.permission.effect == .permission
#guard permitPrivateEconomy.model.expected.permission.activeStatus
  (.established, .established, .established, .negated, .established) == .established
#guard permitPrivateEconomy.model.expected.permission.activeStatus
  (.established, .established, .undetermined, .established, .negated) == .undetermined
#guard protectAndAdministerPrivate.model.expected.protection.activeStatus
  (.established, .established, .negated) == .negated
#guard protectAndAdministerPrivate.model.expected.administration .established .established == .established

#guard promoteAndSupervise.model.expected.promotion.effect == .duty
#guard promoteAndSupervise.model.expected.supervision.effect == .duty
#guard promoteAndSupervise.model.expected.promotion.activeStatus (.established, .established) == .established
#guard promoteAndSupervise.model.expected.supervision.activeStatus (.established, .established, .negated) == .negated
#guard promoteAndSupervise.model.expected.supervision.activeStatus (.established, .established, .undetermined)
  == .undetermined
