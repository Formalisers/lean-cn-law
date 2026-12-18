import CnLaw.Semantics.Constitution.GeneralPrinciples.PublicService

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.PublicService

private def sentences := article27.reviewProjection.sentences
#guard sentences.length == 13
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).map (·.source.provision.edition) == ["2018-03-11"]

#guard accountableAdministration.model.expected.governance.effect == .duty
#guard accountableAdministration.model.expected.opposition == .purpose
#guard serveAndAnswer.model.expected.service.activeStatus (.established, .established, .negated) == .established
#guard serveAndAnswer.model.expected.service.activeStatus (.established, .negated, .established) == .established

private def appointment := constitutionalOath.model.expected
#guard appointment.oath.effect == .duty
#guard appointment.oath.activeStatus (.negated, .established, .established) == .negated
#guard appointment.oath.activeStatus (.established, .established, .established) == .established
#guard appointment.oath.activeStatus (.established, .established, .negated) == .negated

-- These are evidence-interface checks, not a registry for the separate oath decisions.
-- The 2015 decision took effect on 2016-01-01, the constitutional paragraph
-- on 2018-03-11, and the revised decision on 2018-03-12.
-- The revised procedure is unavailable under that decision on March 11;
-- this says nothing about duties under the original decision.
#guard appointment.procedureEvidence (.negated, .established) == .negated
#guard appointment.procedureEvidence (.undetermined, .established) == .undetermined
#guard appointment.procedureEvidence (.established, .undetermined) == .undetermined
#guard appointment.procedureEvidence (.established, .established) == .established
