# 按版次复核一条法律

顺序复核宪法第 1 至 48 条时，每条按下列步骤留证。记录到条、款、句和原文片段，注明哪些是人工判断、哪些有可运行的检查。下列清单不会由 CI 自动完成。

## 先核结构

1. 运行 `python3 corpus/constitution-history/reconstruct.py --article 1`，把各版的句界、顺序和标点与 `article1.reviewProjection.sentences` 逐一对齐。1982、1988、1993、1999、2004 年各三句，2018 年第二款在禁令前新增一句。不得将旧版末句按新版句序硬配。
2. 逐层画出中心与直接子项，标出连接词、标点、共享修饰语、条件、例外、否定、数量和指代的范围。第一款「工人阶级领导的、以工农联盟为基础的」在当前读法中共同限定「人民民主专政」。另有直接限定「国家」的候选，保留原节点的理由和适用边界。区分读法与法定结论。
3. 第二款末句「禁止」支配整个行为从句，「任何」覆盖「组织或者个人」两支，「社会主义制度」回指款首。2018 年「最」限定本质程度，不据此推定唯一。逐版查同词是否改义，尤其不要把新增的党的「领导」直接当成第一款的工人阶级领导。

## 复用与词义

先按[术语查询](SKILL.md#术语先查再复用或导出)查同版前文、定义和解释。用 `python3 scripts/query_terminology.py --law cn_01_001 --edition 2018-03-11 --before-article 1 工农联盟` 只能查更早条文。同句还要回查「工人阶级」的身份节点。逐版核对整词所指、成分关系与解释扩展。

[第一条](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/001-StateNature.lean)中，「以……为基础」的宾语是整个联盟。「工」「农」并列限定同一中心词，分别复用工人身份和农民身份。检查 `allianceComposition` 两个字段及其主体是否进入句模型和基础关系。不能从简称推出具体成员、全员参加或排斥其他参与者。仅在上下文、法源或判别用例支持时细分有实质作用的成分。

## 核对依赖和反例

- 分开记法源明示转引与代码引用。运行 `lake env lean --deps <文件>` 查直接导入，再查 Lean 环境的 `header.moduleNames`、`getModuleIdxFor?` 和相关声明值的 `getUsedConstants`。核对实际 `export_term` 与 `use_term`，用[作者预检](semantics-architecture-ref.md#作者预检参数)检查索引和导入环。第 11 条用的 `marketEconomyTerm` 在第 15 条导出，第 28 条用的 `nationalSecurityTerm` 在第 40 条导出。保留旧全名不会改变导出位置。不要据此补反向导入。遇到无法安全拆开的依赖，记录路径和理由，保留待核。
- 先构建生产模块，再提取并运行条末测试。在隔离副本中每次只改一处生产声明，保留原文和测试。第一条把 `foundationRef` 中的 `shape.regime.id` 换成 `shape.ideology`，或把 `allianceComposition` 第二个身份换成工人身份。两次生产模块均可编译，前者应在修饰对象断言失败，后者应在联盟成分断言失败。导入失败和语法错误均不算抓住变异。

```sh
lake build 'CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»'
python3 scripts/verification/embedded_article_tests.py CnLaw/Semantics/Constitution/1-GeneralPrinciples/001-StateNature.lean | lake env lean --stdin
```

最后逐条追踪主体、条件、证据和时点如何改变模型输出，分别检查成立、否定、缺证。列明每版尚无绑定或未经比较的关系。同版独立 Norm 对照分别记 `agrees`、`differs`、`unavailable`。缺比较器或缺记录时保留原句和原因，不能从句法一致、样例标志或局部测试推定全条通过。

## 条文沿革

`retained_from … through …` 选出登记版次，含首尾。条文上的范围是句子的默认值，句子另写范围时按句子的声明选版，句内分支用 `node_version`。没有 `through` 时只沿有窗口证据的连续版次选择。范围本身不证明某个解释适用于全部版次。

`article_lineage` 是读取已生成树的独立命令，不能嵌在上述范围里，也不能用来生成缺失的版次。看下方测试的 `boundary`。合成的第 7 条沿用至 1993 版，第 8 条从 1999 版沿用至 2004 版，两段分别生成树，再用 `.retained` 标出 1993 版到 1999 版的对应。删掉关系或去掉新版投影都不能通过。比较的是节点原文和结构，模型值的复用仍在树内明写。

先独立核两版档案，再取两端的完整 `reviewProjection`。明确沿用同一条文时，条号变化不另造对象。原文未变时，`locate_sources` 可用 `RetainedArchive` 明写原条号、目标版键和目标条号，逐版查唯一原文。仅有同文、同号或同一法律的版次范围都不能证明延续。改义另附来源和适用范围，用相应版次的读法验证。合并、拆分本身不传递解释或证明。

跨条回归放在 [ConstitutionSourceRelocation.lean](../../../Tests/Constitution/ConstitutionSourceRelocation.lean) 这类已登记的测试中。两端各给 `LineageSide`，包括版次、独立核对的原文列表和投影。按投影顺序给原文，不能拿被测树填预期。仅当核实该版无此条时用 `some []`，缺档用 `none`，检查应失败。标记用各端的条号、句键和从零起算的子节点路径，空路径选整句，不能只凭此前的序号套到新版。

- 改号且句树沿用选 `.retained`，有实质修改选 `.revised`。新增用 `.inserted`，删除用 `.removed`，整条增删要覆盖每句。合并用 `.merged`，拆分用 `.split`，超过两个的其余端点放末尾列表。
- 同一句部分合并、部分拆分时，在一组里分别写两条关系。以下是上述合成测试中的片段，`oldNode` 和 `newNode` 分别定位两端，`unchangedBranches` 对齐其余分支。它只演示标法。

```lean
article_lineage mixed from earlierSide to laterSide where
  [.merged (oldNode [0]) (oldNode [1]) (newNode [0]),
   .split (oldNode [2]) (newNode [1]) (newNode [2])] ++ unchangedBranches
```

运行 `lake build CnLaw.Syntax.Continuity` 及测试所导入的条文模块，再运行 `lake env lean Tests/Constitution/ConstitutionSourceRelocation.lean`。在副本中删去上面的拆分关系，保留其余标记，`mixed.complete` 应失败。另试重复标父子、错版、路径越界和缺档。该宏在声明处检查两侧原文覆盖，不判断拆分的法律含义。仍需用独立的版次清单核对是否少交整组，以及是否漏掉受影响的条文。第一条的五次相邻版次检查在条末，不能据此推定其他条已核。

## 查术语的各版出处

用 `python3 scripts/query_terminology.py --index .lake/terminology-catalogue.sqlite --require-full-at <索引提交> 法律` 查看每个声明的 `definitionHistory`。同名分列，引用另见 `occurrences`。需要指定底本时加 `--edition 2018-03-11`，按案件日期查则加 `--at 1999-03-15`，两者只选一个。日期只在生效窗口唯一且没有未知窗口时自动选版。例中 1999 年 3 月 14 日对应第五条第二款，次日对应第三款。

先核 `selectionStatus`，再读 `selectedDefinition`。版次唯一也可能只有沿用窗口，`locationStatus` 为 `unrecorded` 时回查该版档案，不把首版条号当作本版出处。声明沿用不证明解释当然适用。跨声明的拆分、合并须另查树上的沿革标记，不能按同名归并。
