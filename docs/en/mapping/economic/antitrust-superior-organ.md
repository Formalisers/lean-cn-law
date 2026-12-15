---

## Anti-Monopoly Law, Article 61: superior-authority correction for administrative monopoly (pending legal review)

[PRC Anti-Monopoly Law](https://flk.npc.gov.cn/) (amended 24 June 2022, effective 1 August 2022, `cn_05_041`; verified 15 December 2026).
Module `CnLaw.Semantics.Economic.MarketRegulation.AdministrativeMonopolySuperior`. Linked to [legal review claim #445](https://github.com/lean-cn-law/lean-cn-law/issues/445).

| Provision | Check and result | Public theorems |
| --- | --- | --- |
| Art. 39 (and subject premise of Art. 61) | The prohibited administrative-monopoly subjects are administrative organs and organizations authorized by law or administrative regulation to manage public affairs; the text does not exclude the State Council. Violation under Art. 39 additionally requires abuse of administrative power and the limiting conduct. | `monopolySubject_iff`, `art39Violation_iff` |
| Art. 61(1) | Written reporting, correction orders and discipline all require a "superior authority"; recommendations also require a "relevant superior authority". A special statutory provision displaces the default path. | `reportAvailable_iff`, `correctionAvailable_iff`, `recommendationAvailable_iff`, `special_displaces_default` |
| Art. 61(2) | Where a law or administrative regulation otherwise provides, that provision prevails; hence the default-mechanism gap arises only absent such a special provision. | `defaultMechanismGap_iff`, `special_displaces_default` |
| Hierarchy boundary of Art. 61 | Abstract hierarchy level 0 is the apex and has no administrative superior. At the apex without a special provision, reporting, correction and recommendation paths fail and the default-mechanism gap holds. | `hierarchy_iff`, `top_level_gap_examples` |
| Interpretation of "superior authority" in Art. 61 | Two candidate readings are stated side by side: strict literal (only administrative hierarchical superiors) and extended (other competent supervisory bodies may provide a correction path). They diverge only when subject and violation hold, no special provision applies, the hierarchical superior is absent and another supervisory body is not negated. Both candidates are `unverified` and outside the current rule set. | `superior_candidates_disagree_iff`, `superiorCandidateExamples` |

**Synthetic controls.** At hierarchy level 0 with no superior and no special provision, reporting, correction and recommendation are negated and the default-mechanism gap is established; a special provision negates the gap; at level 1 a superior exists and the gap fails. In the candidate example, with no hierarchical superior but another supervisory body existing, the strict reading finds a gap while the extended reading finds it filled.

**Pending legal review.** Whether "superior authority" may extend to other supervisory bodies, what special procedure applies when the State Council is the administrative-monopoly subject, and whether the gap is a legislative defect, interpretive gap or constructive leave all await legal review. The model does not enter clue `10b73ace02eb` as a defect and does not assess the specific conduct types in Articles 40–45. No independent Norm comparison has been performed.
