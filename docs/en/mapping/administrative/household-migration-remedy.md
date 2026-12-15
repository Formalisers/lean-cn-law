---

## Household Registration Regulations of the PRC, Arts. 10, 11 and 13: migration certificates and move-in registration

[Household Registration Regulations of the PRC](https://flk.npc.gov.cn/) (`cn_04_001`), effective on 9 January 1958; checked on 15 December 2026.
This topic tracks legal review claim [#444](https://github.com/lean-cn-law/lean-cn-law/issues/444) and clue `e422be1afdcd`.
Module `CnLaw.Semantics.Administrative.HouseholdRegistration.MigrationCertificate`, namespace `CnLaw.Semantics.HouseholdRegistration`.

| Provision | Verified scenario and conclusion | Public theorems |
| --- | --- | --- |
| Art. 10 | Before moving out, declare move-out registration, obtain a migration certificate and cancel household registration; moving from rural to urban areas requires one of an employment, school admission or move-in approval proof; moving to a border area requires approval by the county/city/district public security organ. | `moveOutChain_iff`, `ruralToUrbanRequirement_iff`, `borderRequirement_iff` |
| Art. 11 | A citizen conscripted for active service declares move-out registration and cancels household registration using the enlistment notice; this article issues no migration certificate. | `militaryMoveOut_iff` |
| Art. 13(1) | After arrival, declare move-in within 3 days in urban areas and 10 days in rural areas; a holder of a migration certificate surrenders it; missing dates remain undetermined. | `migrationWindow_iff`, `migrationWindow_boundary`, `migrationWindow_unknown`, `surrenderChain_iff` |
| Art. 13(2) | Persons without a migration certificate are limited to three listed documentary bases: demobilized/transferred/retired soldiers, returned overseas Chinese or students, and released persons. An ordinary migrant who lost the certificate and is outside those classes has no documentary basis for declaration under the literal text; an external-reissue reading and the literal reading are paired as unverified candidates. | `documentRouteLiteral_iff`, `documentRouteWithReissue_iff`, `missingDocument_blocks_literal`, `literal_text_no_route`, `reissue_readings_disagree`, `readingCandidates_pending` |

Synthetic regression: with arrival on day 50, day 53 is still within 3 days in an urban area while day 54 is late; day 60 is still within 10 days in a rural area while day 61 is late; missing arrival or declaration dates remain undetermined. In the lost-certificate sample, when there is no certificate, no listed class, and no other listed document, the literal result is no documentary basis under the Regulations; if external reissue rules and a reissued certificate are supplied as additional facts, the supplementary reading permits declaration, producing a different result on the synthetic sample.

The 3-day/10-day periods are modeled as differences in natural-day ordinals between arrival and declaration; statutory counting, holiday extension and the identity of the applicant or household head require separate verification. This module proves only the express conditions and the contrast among candidate readings; it does not decide whether any supplementary reissue rule exists outside the Regulations, does not enter the current rule set, and does not classify a `legislativeDefect`, `interpretiveGap`, or `constructiveLeave`. Review is requested on the replacement path after loss or damage of a migration certificate and on whether Art. 13(2) is a closed list. Independent Norm comparison and legal review have not yet been completed.
