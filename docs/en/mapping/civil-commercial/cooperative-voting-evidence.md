## When additional-vote eligibility fails, and when a members' meeting vote fails or stays open

[Official text in Chinese](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dcc36bd37f5d461d9a6b92618059b212.html) · version effective 2018-07-01 · `cn_03_021` · Arts. 22 and 30

Module and namespace are both `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence`.

The [existing model](../../../../CnLaw/Semantics/CivilCommercial/Cooperative/MemberVoting.lean) characterises only eligibility being established and a vote passing. If every open case were rewritten as a failure, all its theorems would still hold, and callers could no longer tell "needs more evidence" from "settled as failing". These theorems pin down the failing and open outcomes.

| Article and proof | Test and boundary | Theorem |
| --- | --- | --- |
| [Art. 22(2)](../../../../CnLaw/Semantics/CivilCommercial/Cooperative/MemberVotingEvidence.lean#L16) | Eligibility fails exactly when the charter does not authorise it, or both the contribution test and the trade test are disproved. One disproved test with the other unknown does not settle eligibility. | `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence.eligible_negated_iff` |
| [Art. 22(2)](../../../../CnLaw/Semantics/CivilCommercial/Cooperative/MemberVotingEvidence.lean#L22) | Eligibility stays open exactly when the charter is not disproved, at least one test is not disproved, and either the charter is unresolved or neither test is established. | `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence.eligible_undetermined_iff` |
| [Arts. 30 and 22](../../../../CnLaw/Semantics/CivilCommercial/Cooperative/MemberVotingEvidence.lean#L30) | The full shape of the output: `none` for inconsistent data or excess additional votes; `some false` for valid data that misses a statutory threshold; otherwise the charter minimum decides. | `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence.thresholds_shape` |
| [Art. 30(2)](../../../../CnLaw/Semantics/CivilCommercial/Cooperative/MemberVotingEvidence.lean#L50) | The output is `none` exactly for inconsistent data, excess additional votes, or met statutory thresholds with an unknown charter minimum. | `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence.thresholds_none_iff` |
| [Art. 30(1)–(2)](../../../../CnLaw/Semantics/CivilCommercial/Cooperative/MemberVotingEvidence.lean#L72) | With valid data, the vote fails exactly on short attendance, too few votes for the statutory share, or fewer votes than a known charter minimum. A missed statutory threshold fails the vote even when the charter minimum is unknown. | `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence.thresholds_false_iff` |

The scope of the existing model applies: one agenda item at a members' meeting, all allocated additional votes usable on that item, and the charter requirement converted to an integer minimum. Disclosure, proxy voting, delegates' meetings and validity of resolutions need separate review.
