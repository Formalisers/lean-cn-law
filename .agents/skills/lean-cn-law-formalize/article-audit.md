# 按版次复核一条法律

顺序复核宪法第 1 至 48 条时，每条按下列步骤留证。记录到条、款、句和原文片段，注明哪些是人工判断、哪些有可运行的检查。下列清单不会由 CI 自动完成。

每个正式句在所属版次和法定款内都有一基句号。第一款第二句记作 `1[2]`，原有 `1` 仍指第一款。由正式树绑定的法源和该款的句节点顺序生成地址，再用独立档案校对全部地址及原文。构建条文后运行 `python scripts/verification/check_sentence_sources.py`。检查按版次拒绝重复、缺句、错位和额外款；同一句跨版换款或换序，分别核对各自的地址。

对于含编号项的条文，在实际统领各项的短语用 `collect_selected` 读取分版后的子树，词值异构时在集合名后注明一次 Lean 类型。动作、职务、机关和条件仍写在各自的原文节点。以[第六十二条](../../../CnLaw/Semantics/Constitution/3-StateInstitutions/062-CongressPowers.lean)第（五）、（六）项为例，提名要跟随所支配的决定人选分句。同一项的军委主席选举沿用自己的作用域。保留原文，把两种提名人串错，或把后一分句条件挂到选举分句，覆盖证明应当失败。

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

`retained_from … through …` 选出登记版次，含首尾。条文上的范围是句子的默认值，句子另写范围时按句子的声明选版，词和标点的起止版紧跟节点。没有 `through` 时只沿有窗口证据的连续版次选择。范围本身不证明某个解释适用于全部版次。

句内新增只标在发生变化的节点。[第四条第一款第二句](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/004-EthnicRelations.lean) 的两个顿号各写 `| PUNCT "、" through .amended2004`，新增性质写 `| ADJ "和谐" .conj retained_from .amended2018 =>` 后接原有词模。未写的一端取句子的版次边界。范围颠倒、端点超出句子或窗口缺证均不能当作节点缺席。在对应的 S 节点用 `source 4 "1"` 登记条款位置。需要句级解释或组合时，把解释写在地址之后。条级已有 `source` 时，句子可只写款位；内核按登记版次取所属条号和当版节点。缺锚点或冲突先核原有地址。缺文、错版或重文检查档案，禁止手传索引、猜条号或按年份重写模型。把同类型并列词放在 `collect_selected qualities` 下，由内核依树序收集该版实际存在的词。用 `bind_selected` 组合本短语内的词、子短语结果及同节点先前的绑定。跨支组合放到共同父节点或句首。把 `groups` 从“各民族……关系”移到“合法的权利和利益”下，内核会拒绝读取另一支的 `community`。句首只组合语义结果，不手写查版、逐词读取、可选名单或年份判断。不能把缺少法源解释为词项缺席。

回归要检查早期三项、2018 年四项，互换两版的树必须失败。再把权利和利益的持有人从少数民族错接到各民族，字面不变也应被拒绝。正文未变而款位顺移时，在同一节点声明各版的 `source` 窗口。

[第七条](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/007-StateOwnershipEconomy.lean)两句都改过，不能借用固定句锚点。先核对完整条文是否已由归档生成器纳入逐句索引。仍用 `source`，内核用当版句树的精确原文在登记档案中定位。各版各句必须唯一指向同一条；缺失、重号、同文多址或跨条改号时不能直接套用。改号须另核沿革和法源。

在分版短语根写 `through .amended1988 collect_selected operated` 或 `retained_from .amended1993 collect_selected owned`。整支不生效时集合为空；当版生效的集合不得为空。按语义核成员顺序、数量及配对，例如每版只能有一个经济主体和对应中心词。用重叠、漏版、错主体及颠倒“巩固和发展”的反例验证。

整支分版且各词类型不同，像[第八条](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/008-CollectiveEconomy.lean)的「农村中的」，在短语根用 `retained_from .amended1993 bind_selected ruralRange := (qualifyRange (withinArea ruralContext))`。生效版须读全本短语内各词，结果为 `some`，旧版整支缺席才返回 `none`。这里仅支持直接绑定词，不嵌套另一组选择。独立检查 1993 年同时限定责任制和合作经济，1999 年起只限定后者。删掉或重复「中」「的」任一绑定，或把「其他」挂到前一组，均应使回归失败。

新增整句在句首写 `| S partyLeadership source 1 "2" inserted_from .amended2018`。它沿用 `retained_from` 的版次选择规则，但只在首版标记新增。仅从某版开始建模不表示该版新增。例中改回 `retained_from` 后原文仍可拼合，第一条的 `ClauseLineage.complete` 应拒绝漏标。作者不用在宏外再写句名或条号。

先独立核两端档案，再取完整的 `reviewProjection`。明确沿用同一条文时，保留节点身份。原文不变、款位顺移时，在同一个句节点并排写 `source`，用 `retained_from` 与 `through` 写当版地址的窗口。第六条的公有制原则在 1982 至 1993 版属第 2 款，1999 版起属第 1 款。

```lean
  | S publicOwnershipPrinciples source 6 "2" retained_from .enacted1982 through .amended1993
      source 6 "1" retained_from .amended1999
```

句树与模型仍只写一次。窗口必须唯一覆盖句子生效的版次，外部原文核对逐版检查地址、句序及原文。若款位固定，直接写一个字面款号，如第三十三条的 `source 33 "3" retained_from .amended2004`。 条节点上的 `source 62` 让下层句子只声明相对款号 `source "1"`。跨版条号变化，在条节点并排声明两个 `source` 窗口，句树仍沿用同一身份，见条号与款位同时变化的回归。项节点写完整的句内坐标，如 `source 62 "1[1].5"`；项内分号继续留在该项。地址可继续向下，如 `1[1].5.2.3`；每个后缀都是直接父节点下的一级，不能跳过中间地址。外部核对同时检查项地址与该版的原文清单。仅有同文或同号不足以证明延续。改义另附来源与适用范围，拆分或合并也要分别核对两端的读法。

跨条回归放在 [ConstitutionSourceRelocation.lean](../../../CnLaw/Semantics/Constitution/Tests/Sources/ConstitutionSourceRelocation.lean) 这样的已登记测试中。测试用的 `LineageSide` 含版次、独立原文与实际树的投影。核实该版无此条才填 `some []`，缺档用 `none`，核验应失败。测试在投影上直接调用内部校验器。正式句树无需填事件名或路径表。

混合回归用旧第七条的「甲」参与合并、「乙」拆到两条、句号沿用。校验一对一沿用和修订、多对一合并、一对多拆分、新增及删除。漏掉拆分端点、重复路径、父子覆盖重叠、对端版次或类型错误、缺档都应失败。可用 `scripts/verification/run_registered_audits.py --tag source-lineage` 执行。是否漏交整组跨条回归仍需独立核查。

## 查术语的各版出处

用 `python3 scripts/query_terminology.py --index .lake/terminology-catalogue.sqlite --require-full-at <索引提交> 法律` 查看每个声明的 `definitionHistory`。同名分列，引用另见 `occurrences`。需要指定底本时加 `--edition 2018-03-11`，按案件日期查则加 `--at 1999-03-15`，两者只选一个。日期只在生效窗口唯一且没有未知窗口时自动选版。例中 1999 年 3 月 14 日对应第五条第二款，次日对应第三款。

先核 `selectionStatus`，再读 `selectedDefinition`。版次唯一也可能只有沿用窗口，`locationStatus` 为 `unrecorded` 时回查该版档案，不把首版条号当作本版出处。声明沿用不证明解释当然适用。跨声明的拆分、合并须另查两版正式树和独立回归，不能按同名归并。


## 作者入口盘点

按 [条文语法](../../../CnLaw/Syntax/Article.lean)、[版别登记](../../../CnLaw/Syntax/EditionRegistry.lean) 和[旧句入口](../../../CnLaw/Syntax/Sentence.lean) 核对。词和短语已经共用一个窗口语法及选版入口。两者都可以只写 `through`，省略的起点取所属句的首版。句级或条级的出现范围由其上层约束，法源地址由 `source` 独立登记。

| 入口 | 作者提供的事实及核对边界 |
|---|---|
| `formalized_article`、`S`、缩进树、词性、依存及修饰标记 | 条文结构、节点身份及挂接由作者写在树上。内核用 Linglib 的词性、依存和树表示。审查可由结构唯一推导的标记时，用原文相同、挂接不同的正反例。 |
| `retained_from`、`through` | 对词和短语采用相同的闭区间选择。句和条还确定下一级可用的已登记版别。已有词值和短语模型继续随所属节点选版。 |
| `source` | 声明条、句、项或更深层的法源位置。改号或调位时可为同一节点登记多个版次地址。地址重复、缺失和窗口冲突须分别核验。 |
| `model_word`、`model_phrase`、`root_field`、`root_time_field`、`exposes`、`as_value` | 作者在归属节点提供实际类型、值、句级角色或确需发布的字段。值已给出完整类型时，直接写 `model_phrase organs := exercise.channels`，无需再写 `List OrgRef`。依靠期望类型解析的匿名构造器或 `.purpose` 保留类型注解。句内取值与整句字段分别声明。第一条的 `root_time_field feature` 接收时点类型和时钟，普通字段可保留函数本身。`as_value` 只改写 `=>` 后的局部名。发布词自己的同名 `root_field` 时，在值后写 `exposes`，内核按节点取得投影。第一条的 `classificationRef` 核对同版法源与节点锚点，同文的另一处「制度」不能代替原节点。 |
| `[]`、具名关系引用、短语关系及绑定注记 | 关系归于实际层级。父层关系唯一时从直接父节点取得。多关系、并列连接和跨句引用各有归属，保留同文错挂的反例。 |
| `collect_selected`、`bind_selected` | 前者给出该版实际成员及树序，编号集合还保留项的位置。后者对所属短语内的有类型输入求值，拒绝借用旁支。同一类型能从用法唯一推出时，再核对能否省略类型声明。 |
| `condition_input`、句头解释与局部复核注记、`node_competition%` | 作者提供事实来源、法律解释和必要的区分证书。句法及类型可提供字段归属和投影，证据是否可用与解释是否成立须分别核验。 |
| `export_term`、`use_term`、分段词形、`models` | 术语定义与复用分别发生在归属节点。分段保留共享中心词及各自原文位置，模型关联和同版出处可由树导出的部分只生成一次。 |
| `edition_family`、`edition_keys` | 法源登记提供版别身份、日期及有依据的历史别名。仅在登记层维护。 |
| `inserted_from`、`at .retained`、`history_suffixes`、`with_windows`、`node_version`、`at_slot`、括号树、`register_term_models`、`reviewed_clause` | 分别检查在用条文、隔离夹具和旧入口。第一条用句级 `inserted_from` 登记首次新增。已有句子开始覆盖更晚版次时用 `retained_from`；沿用同一句而位置发生变化时登记 `source` 地址窗口。正式树没有手写 `at_slot` 调用；它只供内核生成锚点，作者门禁保留定位报错。其余旧入口按各自的迁移边界核对。 |
| 生成与审计入口 | `term_declaration_id%`、`formalized_node_id%`、`owned_organization_word%`、`index_shared_organization%`、`selected_scope%` 由生成路径或技术夹具使用。词典、复核投影和覆盖清单由导出命令生成；作者从正式树及已有查询取值。内核的法模型属性、`clause_field` 及机关名称登记另属兼容、证据或查询接口。 |

每组迁移先写明作者少写了什么，再用同一输入比较各版原文、树、法源地址、术语、实际查询及导出。只合并解析或选版实现时，作者继续使用原有写法。
