---

## PRC Soil and Water Conservation Law: monitoring/reporting duty and liability linkage

[PRC Soil and Water Conservation Law](https://flk.npc.gov.cn/) (revised 2010-12-25, effective 2011-03-01; national skeleton `law_id` `cn_07_009`; checked 2026-12-15).
Module `CnLaw.Semantics.Ecology.SoilWaterConservation.ReportLiability`, theorem prefix `CnLaw.Semantics.SoilWaterConservation`. Claimed in [legal-review Issue #447](https://github.com/lean-cn-law/lean-cn-law/issues/447).

| Provision | Scenario checked and result | Public theorems |
| --- | --- | --- |
| Art. 41(1) | A large/medium production-construction project likely to cause serious soil erosion triggers monitoring and periodic reporting duties; satisfying either self-monitoring or entrustment to a qualified institution plus periodic reporting avoids breach, while failure in either branch constitutes breach. | `art41Breach_iff`, `art41_duty_boundaries`, `art41_gap_without_harm`, `monitoringExamples` |
| Art. 41(2) | Anyone engaged in soil-conservation monitoring must follow national technical standards, norms and procedures and ensure monitoring quality. | `art41Quality_iff` |
| Art. 43 | County-or-higher water administration departments are responsible for supervision/inspection; this states subject scope only and implies no penalty by itself. | `supervisionAuthority_iff` |
| Art. 45(2) | An inspected unit or individual must cooperate, report truthfully and provide documents; negating any duty while inspected establishes breach. | `inspectionCooperation_iff` |
| Art. 47 | Discipline applies to responsible staff of competent departments who fail to perform duties; the subject is limited to agency personnel. | `staffDiscipline_iff` |
| Art. 56 | Causing soil erosion without treatment triggers a corrective order; continued failure after the deadline permits substitute treatment at the violator's cost. | `art56_order_iff`, `art56_substitute_iff`, `harm_triggers_art56` |
| Art. 58 | Causing soil-erosion harm in violation of this Law entails civil liability; public-security or criminal liability applies separately as constituted. | `art58_civil_iff` |

Synthetic regressions hold other facts fixed while varying project conditions, monitoring route, reporting, technical standards, inspection cooperation, agency-staff status and erosion harm: with only non-monitoring/non-reporting, no harm and no agency staff, the Art. 41 breach is established while Art. 47 discipline, Art. 56 corrective order and Art. 58 civil liability are not triggered, so `art41AdministrativeGap` is established; fulfilling either monitoring route plus periodic reporting removes the monitoring breach; causing untreated soil erosion triggers Art. 56.

All elements use three-valued `FactStatus`; "likely to cause serious soil erosion", "large/medium production-construction project" and "harm" are external facts with no self-set thresholds. In the supplied statutory text, Arts. 48–55 and 57 and the items of Art. 53 are not fully listed, so this module does not infer a concrete penalty list from unlisted provisions; it also does not decide whether other laws, administrative regulations, local regulations or rules provide penalties for monitoring/reporting failures. Both candidates (no direct sanction within the modelled liability provisions vs. companion-norm supplementation) are `unverified` and outside the current rule set. The clue that the Art. 41 monitoring/reporting duty lacks a direct administrative penalty within the modelled liability provisions (`7857013425d7`) **awaits legal review** and is not classified as `legislativeDefect`/`interpretiveGap`/`constructiveLeave`.
