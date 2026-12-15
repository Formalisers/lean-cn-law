---

## Anti-Telecom and Online Fraud Law, Article 25: subject gap in payment-settlement monitoring duties (pending legal review)

[PRC Anti-Telecom and Online Fraud Law](https://flk.npc.gov.cn/) (adopted 2 September 2022, effective 1 December 2022, `cn_08_004`; verified 15 December 2026).
Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.PaymentMonitoring`. Linked to [legal review claim #448](https://github.com/lean-cn-law/lean-cn-law/issues/448).

| Provision | Check and result | Public theorems |
| --- | --- | --- |
| Art. 6(6) | Telecom operators, banking financial institutions, non-bank payment institutions and internet service providers bear risk-prevention duties in parallel. | `riskControlSubject_iff` |
| Art. 15(1) | Payment settlement services are provided by banking financial institutions and non-bank payment institutions. | `paymentSettlementProvider_iff` |
| Art. 18(1) | Monitoring duties for abnormal accounts and suspicious transactions attach to banking financial institutions and non-bank payment institutions, covering bank accounts, payment accounts and payment settlement services. | `art18MonitoringDuty_iff` |
| Art. 25(1) | No unit or individual may provide the listed support or assistance for telecom fraud; the item list is absent from the supplied text, so listed scope is an external fact. | `art25p1Prohibited_iff` |
| Art. 25(2) | The monitoring, identification and handling duty names only telecom operators and internet service providers. For an actor that is only a bank/non-bank payment institution handling payment settlement business, the Art. 18 monitoring duty can hold while the Art. 25(2) duty is negated for lack of subject; Art. 18 does not fill that subject gap. | `art25p2MonitoringDuty_iff`, `art25p2DutySubject_iff`, `art18_does_not_fill_art25p2`, `paymentSubjectExamples` |
| Art. 43 | Corporate fine bands for violating Art. 25(2): 50,000–500,000 yuan for lesser circumstances and 500,000–5,000,000 yuan for serious circumstances, both endpoints inclusive; unknown severity stays undetermined. | `art43FineEligible_iff`, `art43BoundaryExamples` |
| Candidate readings of Art. 25(2) | Strict literal reading (subjects limited to the two listed categories) and systematic-purposive candidate (actual payment-settlement providers included) are stated side by side. They diverge only when the business is within the listed scope, a bank/non-bank payment provider holds, and neither telecom nor internet provider status is established. Both candidates are `unverified` and outside the current rule set. | `monitoring_candidates_disagree_iff`, `monitoringCandidateExamples` |

**Synthetic controls.** For a bank-only payment provider handling payment settlement, Art. 15 subject status, Art. 18 monitoring duty and Art. 6(6) risk-prevention subject status hold, while the Art. 25(2) subject and duty are both negated; the extended candidate finds the duty. The telecom-operator positive case holds; unknown business scope remains undetermined. Fine endpoints of 50,000, 500,000 and 5,000,000 yuan pass; 49,999.99 yuan, 500,000.01 yuan and 5,000,000.01 yuan fall outside.

**Pending legal review.** The supplied extract of Article 25 omits the item lists under both paragraphs; the wording of item (4) of paragraph 2 asserting payment settlement in clue `9ad71f0b593d` must be confirmed against the official full text. Whether payment-settlement providers fall within Art. 25(2) and whether the subject gap is a legislative defect, interpretive gap or constructive leave await legal review; the model does not enter it as a defect. No independent Norm comparison has been performed.
