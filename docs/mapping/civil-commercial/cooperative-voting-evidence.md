## 合作社附加票资格何时被否定，成员大会表决何时未通过、何时待核

[《中华人民共和国农民专业合作社法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dcc36bd37f5d461d9a6b92618059b212.html)（2018-07-01 起施行的版本，`cn_03_021`）第22、30条

模块与命名空间均为 `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence`。

附加票资格的出资与交易两项标准都未查明时，能否直接认定没有资格？表决数据合规但章程最低票数未查明时，哪些情形仍可确定未通过？

[原模型](../../../CnLaw/Semantics/CivilCommercial/Cooperative/MemberVoting.lean)只刻画了资格成立和表决通过两种结果。若把待核情形一律改为否定，原有定理仍全部成立，调用方就无法区分“需补证”与“已确定不成立”。以下定理补齐否定与待核两侧。

| 法条与证明 | 情形 | 判断依据 | 定理 |
| --- | --- | --- | --- |
| [第22条第2款](../../../CnLaw/Semantics/CivilCommercial/Cooperative/MemberVotingEvidence.lean#L16) | 附加票资格被否定 | 章程未授权，或出资额与交易量（额）两项均明确不大。仅一项被否、另一项未查明时不能否定资格。 | `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence.eligible_negated_iff` |
| [第22条第2款](../../../CnLaw/Semantics/CivilCommercial/Cooperative/MemberVotingEvidence.lean#L22) | 附加票资格待核 | 章程授权未被否定，两项标准至少一项未被否定，且章程授权未定或两项均未成立。 | `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence.eligible_undetermined_iff` |
| [第30条结合第22条](../../../CnLaw/Semantics/CivilCommercial/Cooperative/MemberVotingEvidence.lean#L30) | 三种输出的完整形状 | 数据矛盾或附加票超限输出 `none`；数据合规而法定门槛未达输出 `some false`；法定门槛已达时按章程最低票数判断。 | `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence.thresholds_shape` |
| [第30条第2款](../../../CnLaw/Semantics/CivilCommercial/Cooperative/MemberVotingEvidence.lean#L50) | 暂停或待核 | 输出 `none` 恰在数据矛盾、附加票超限，或法定门槛均已达到而章程最低票数未查明时。 | `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence.thresholds_none_iff` |
| [第30条第1、2款](../../../CnLaw/Semantics/CivilCommercial/Cooperative/MemberVotingEvidence.lean#L72) | 未通过 | 数据合规时，出席不足三分之二、赞成票未达法定比例，或少于已查明的章程最低票数。法定门槛落空时不论章程最低票数是否查明均未通过。 | `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVotingEvidence.thresholds_false_iff` |

沿用原模型的口径：一次仅看成员大会一项议题，所有获配附加票均可用于该议题，章程最低票数已折算为整数。告知程序、代理投票、成员代表大会和决议效力另核。
