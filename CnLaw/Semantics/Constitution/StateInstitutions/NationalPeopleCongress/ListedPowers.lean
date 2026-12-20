import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 全国人大其他明列及开放职权（第62条第10—16项）

2018年文本：计划预算、改变或撤销不适当决定、区划及特别行政区、战争和平与其他职权。
开放职权的实际依据须外部核对，不由条文兜底自动产生权限。

## 明列职权和剩余事项
第62条第10、11项审查及批准计划、预算和执行报告；第12项改变或者撤销常委会不适当决定；
第13、14项批准省级单位建置及决定特别行政区设立制度，第15项决定战争和平问题。
行为与事项的对应关系为封闭明列，不把“其他职权”混入上述集合。
第16项的额外权力属于应由最高国家权力机关行使的其他职权，具体事项仍须有相应依据；空证据返回待定而非授权。
实际计划预算内容、决定不适当的认定、特别行政区制度及决议是否生效不由本模型作出。
-/

namespace CnLaw.Semantics.Constitution.ListedPowers

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第62条第10—15项：明列职权及行为对象 -/

/-- 第10至15项明列职权。第12项要求对象确为常委会的决定，其是否不适当另行认定。
对 actor、action、subject 联合匹配；仅对常委会决定这个对象行使改变或撤销权时才使用不适当事实，其它明列事项按各自行为判断。 -/
@[legal_model] def listed (actor : OrgId) (action : Action) (subject : Subject)
    (impropriety : FactStatus) : FactStatus :=
  CongressPowers.current.expected.2.2.2.2.2.2.2.2 actor action subject impropriety


@[legal_model] def listedFunctionsModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 62 "1.10" "（十）审查和批准国民经济和社会发展计划和计划执行情况的报告；"), methods := [.literal]
      conclusion := "计划预算审查批准、常委会不适当决定的改变撤销、行政区建置及特别行政区制度、战争和平决定分列。"
      scopeNote := "各项行为与对象分别核对；不适当为外部认定。"
      supporting := [⟨(constitutionFamily.source .amended2018 62 "1.11" "（十一）审查和批准国家的预算和预算执行情况的报告；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.12" "（十二）改变或者撤销全国人民代表大会常务委员会不适当的决定；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.13" "（十三）批准省、自治区和直辖市的建置；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.14" "（十四）决定特别行政区的设立及其制度；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.15" "（十五）决定战争和和平的问题；"),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((listed))

/-! ## 正式条文树的各项职权对照 -/
@[legal_auxiliary "穷尽表示动作的有限输入集合，并非每项职权"]
def actionUniverse : List Action := [.examine,.approve,.change,.revoke,.decide]

@[legal_auxiliary "有限表示的完备性证明，不是法定结论"]
theorem actionUniverse_complete (a : Action) : a ∈ actionUniverse := by cases a <;> decide

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def listedPairsItem10Entries : List (String × List (Action × Subject)) :=
  [("审查和批准国民经济和社会发展计划和计划执行情况的报告",[(.examine,.developmentPlan),(.approve,.developmentPlan),(.examine,.planExecutionReport),(.approve,.planExecutionReport)])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def listedPairsItem11Entries : List (String × List (Action × Subject)) :=
  [("审查和批准国家的预算和预算执行情况的报告",[(.examine,.stateBudget),(.approve,.stateBudget),(.examine,.budgetExecutionReport),(.approve,.budgetExecutionReport)])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def listedPairsItem12Entries : List (String × List (Action × Subject)) :=
  [("改变或者撤销全国人民代表大会常务委员会不适当的决定",[(.change,.standingCommitteeDecision),(.revoke,.standingCommitteeDecision)])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def listedPairsItem13Entries : List (String × List (Action × Subject)) :=
  [("批准省、自治区和直辖市的建置",[(.approve,.provinceEstablishment),(.approve,.autonomousRegionEstablishment),(.approve,.municipalityEstablishment)])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def listedPairsItem14Entries : List (String × List (Action × Subject)) :=
  [("决定特别行政区的设立及其制度",[(.decide,.sarEstablishment),(.decide,.sarSystem)])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def listedPairsItem15Entries : List (String × List (Action × Subject)) :=
  [("决定战争和和平的问题",[(.decide,.warAndPeace)])]

@[legal_auxiliary "保留同一印刷项下全部独立的权能记录"]
private def listedPairsItemIndependentRows : List (List (Action × Subject)) :=
  [listedPairsItem10Entries, listedPairsItem11Entries, listedPairsItem12Entries, listedPairsItem13Entries, listedPairsItem14Entries, listedPairsItem15Entries].map (·.flatMap Prod.snd)

@[legal_auxiliary "从正式条文树读取按印刷项分组的权能"]
private def listedPairsItemRoutes : List (List (Action × Subject)) :=
  CongressPowers.current.expected.2.2.2.2.2.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
@[legal_auxiliary "一次核对所有编号项的短语配对与正式句树"]
private theorem listedPairsItemRowsMatch : listedPairsItemIndependentRows = listedPairsItemRoutes := by
  decide +kernel

@[legal_auxiliary "将该编号项的现有阅读与树中同位的结果配对"]
private def listedPairsItemModel (reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText)
    (rows : List (List (Action × Subject))) (index : Nat) : CnLaw.LegalModel (List (Action × Subject)) :=
  CnLaw.LegalModel.mk reading ((rows[index]?).getD [])

@[legal_auxiliary "以同一份分项等式保留旧短语映射的完整性证明"]
private def listedPairsItemMappingAt (reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText)
    (rows : List (List (Action × Subject))) (index : Nat) (entries : List (String × List (Action × Subject)))
    (verified : listedPairsItemIndependentRows = rows)
    (same : entries.flatMap Prod.snd = (listedPairsItemIndependentRows[index]?).getD [])
    (present : entries.all (fun e => !(e.1 == "") && !e.2.isEmpty) = true := by decide)
    (distinctTerms : (entries.map Prod.fst).Nodup := by decide)
    (distinctValues : (entries.flatMap Prod.snd).Nodup := by decide) :
    CnLaw.LegalModel.EnumerationMapping (listedPairsItemModel reading rows index) :=
  let select := fun items : List (List (Action × Subject)) => items[index]?.getD []
  have matched : select listedPairsItemIndependentRows = select rows := congrArg select verified
  { entries := entries, termsPresent := present, distinctTerms := distinctTerms, distinctValues := distinctValues
    complete := List.Perm.of_eq (same.trans matched) }

@[legal_auxiliary "保留本印刷项的法源和解释"]
private def listedPairsItem10Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := listedFunctionsModelBinding.reading.source
  methods := [.literal]
  conclusion := "第10项行为和对象的法定配对。"
  scopeNote := "仅明列范围；本项外部事实仍应单独核验。"

@[legal_model] def listedPairsItem10 : CnLaw.LegalModel (List (Action × Subject)) :=
  listedPairsItemModel listedPairsItem10Reading listedPairsItemRoutes 0

@[legal_auxiliary "保留本印刷项的法源和解释"]
private def listedPairsItem11Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 62 "1.11" "（十一）审查和批准国家的预算和预算执行情况的报告；")
  methods := [.literal]
  conclusion := "第11项行为和对象的法定配对。"
  scopeNote := "仅明列范围；本项外部事实仍应单独核验。"

@[legal_model] def listedPairsItem11 : CnLaw.LegalModel (List (Action × Subject)) :=
  listedPairsItemModel listedPairsItem11Reading listedPairsItemRoutes 1

@[legal_auxiliary "保留本印刷项的法源和解释"]
private def listedPairsItem12Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 62 "1.12" "（十二）改变或者撤销全国人民代表大会常务委员会不适当的决定；")
  methods := [.literal]
  conclusion := "第12项行为和对象的法定配对。"
  scopeNote := "仅明列范围；本项外部事实仍应单独核验。"

@[legal_model] def listedPairsItem12 : CnLaw.LegalModel (List (Action × Subject)) :=
  listedPairsItemModel listedPairsItem12Reading listedPairsItemRoutes 2

@[legal_auxiliary "保留本印刷项的法源和解释"]
private def listedPairsItem13Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 62 "1.13" "（十三）批准省、自治区和直辖市的建置；")
  methods := [.literal]
  conclusion := "第13项行为和对象的法定配对。"
  scopeNote := "仅明列范围；本项外部事实仍应单独核验。"

@[legal_model] def listedPairsItem13 : CnLaw.LegalModel (List (Action × Subject)) :=
  listedPairsItemModel listedPairsItem13Reading listedPairsItemRoutes 3

@[legal_auxiliary "保留本印刷项的法源和解释"]
private def listedPairsItem14Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 62 "1.14" "（十四）决定特别行政区的设立及其制度；")
  methods := [.literal]
  conclusion := "第14项行为和对象的法定配对。"
  scopeNote := "仅明列范围；本项外部事实仍应单独核验。"

@[legal_model] def listedPairsItem14 : CnLaw.LegalModel (List (Action × Subject)) :=
  listedPairsItemModel listedPairsItem14Reading listedPairsItemRoutes 4

@[legal_auxiliary "保留本印刷项的法源和解释"]
private def listedPairsItem15Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 62 "1.15" "（十五）决定战争和和平的问题；")
  methods := [.literal]
  conclusion := "第15项行为和对象的法定配对。"
  scopeNote := "仅明列范围；本项外部事实仍应单独核验。"

@[legal_model] def listedPairsItem15 : CnLaw.LegalModel (List (Action × Subject)) :=
  listedPairsItemModel listedPairsItem15Reading listedPairsItemRoutes 5

/-! ## 第62条第16项：其他职权的依据 -/

/-- 第16项要求有权主体就该具体事项是否应由最高国家权力机关行使作出认定；缺少认定时职权依据待定。
basis 是针对具体 matter 的外部依据评估；即使机关为人大，缺少依据仍不会从第16项自动产生具体权力。 -/
@[legal_model] def otherPower {Matter : Type} (actor : OrgId) (matter : Matter)
    (basis : Option (Matter → FactStatus)) : FactStatus :=
  let other : ComparisonConditions.Residual Matter :=
    .explicit (fun m => (basis.map (fun assess => assess m)).getD .undetermined)
  (FactStatus.ofBool (actor == CongressPowers.current.expected.1)).and (other.assess .negated matter)


@[legal_model] def residualPowerModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 62 "1.16" "（十六）应当由最高国家权力机关行使的其他职权。"), methods := [.literal]
      conclusion := "全国人大行使应当由最高国家权力机关行使的其他职权。"
      scopeNote := "其他事项是否应属最高国家权力机关须有依据，缺证待定。" }
    (((fun actor matter basis => otherPower (Matter := _root_.Unit) actor matter basis)))

@[legal_model] def allowedPairs (subjects : List Subject) : List (Action × Subject) :=
  subjects.flatMap (fun s => (actionUniverse.filter (fun a => listed npcOrgId a s .established == .established)).map (fun a => (a,s)))


/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def listedActionConcepts : CnLaw.LegalModel (Action → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk listedFunctionsModelBinding.reading
    (fun
      | .examine => [.examine]
      | .approve => [.approve]
      | .change => [.change]
      | .revoke => [.revoke]
      | .decide => [.decide])


/-! ## 第62条第10—15项的原子动作术语
复用法域无关的动作概念；具体词项仅在本条解释内有效。逐字核验词项及对象，
不将一个动词的出现视为对任意事项拥有该动作权限。 -/

@[legal_model] def listedVerbTerms : CnLaw.LegalModel (List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk listedFunctionsModelBinding.reading
    (actionUniverse.flatMap listedActionConcepts.expected)

@[legal_model] def listedVerbMapping : CnLaw.LegalModel.EnumerationMapping listedVerbTerms :=
  { entries := [("审查",[.examine]), ("批准",[.approve]), ("改变",[.change]), ("撤销",[.revoke]), ("决定",[.decide])] }

@[legal_model] def listedSubjectTerms : CnLaw.LegalModel (List Subject) :=
  CnLaw.LegalModel.mk listedFunctionsModelBinding.reading
    [.developmentPlan,.planExecutionReport,.stateBudget,.budgetExecutionReport,.standingCommitteeDecision,
     .provinceEstablishment,.autonomousRegionEstablishment,.municipalityEstablishment,.sarEstablishment,.sarSystem,.warAndPeace]

@[legal_model] def listedSubjectMapping : CnLaw.LegalModel.EnumerationMapping listedSubjectTerms :=
  { entries := [("国民经济和社会发展计划和计划执行情况的报告",[.developmentPlan,.planExecutionReport]),
      ("国家的预算和预算执行情况的报告",[.stateBudget,.budgetExecutionReport]),
      ("全国人民代表大会常务委员会不适当的决定",[.standingCommitteeDecision]),
      ("省、自治区和直辖市的建置",[.provinceEstablishment,.autonomousRegionEstablishment,.municipalityEstablishment]),
      ("特别行政区的设立及其制度",[.sarEstablishment,.sarSystem]), ("战争和和平的问题",[.warAndPeace])] }

/-- 本条明确核对的动作组合。分词通用，许可范围仍由 listed 决定。 -/
@[legal_model] def listedSentencePairs (text : String) : Option (List (Action × Subject)) := do
  let (words, rest) ← CnLaw.Semantics.Shared.ActionVocabulary.leadingWords
    [("审查和批准",["审查","批准"]), ("改变或者撤销",["改变","撤销"]),
     ("审查",["审查"]), ("批准",["批准"]), ("改变",["改变"]), ("撤销",["撤销"]), ("决定",["决定"])] text
  let atoms ← words.mapM listedVerbMapping.decode
  let actions ← atoms.flatten.mapM (fun verb => actionUniverse.find? (fun a => listedActionConcepts.expected a == [verb]))
  let subjects ← listedSubjectMapping.decode rest
  return subjects.flatMap (fun subject => actions.map (fun action => (action,subject)))

@[norm_projection] def listedItem10Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem10 :=
  { relation := .authority, actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs
    variants := [(fun s => s.replace "国民经济和社会发展计划和计划执行情况的报告" "国家的预算和预算执行情况的报告", some false)] }

@[norm_projection] def listedItem11Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem11 :=
  { relation := .authority, actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs }

@[norm_projection] def listedItem12Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem12 :=
  { relation := .authority, actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs }

@[norm_projection] def listedItem13Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem13 :=
  { relation := .authority, actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs }

@[norm_projection] def listedItem14Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem14 :=
  { relation := .authority, actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs
    variants := [(fun s => s.replace "决定" "批准", some false)] }

@[norm_projection] def listedItem15Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem15 :=
  { relation := .authority, actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs }

@[legal_model] def residualPowerScope : CnLaw.LegalModel (List ResidualPowerBasis) :=
  ⟨residualPowerModelBinding.reading,[CongressPowers.current.expected.2.2.2.2.2.2.2.1]⟩

@[legal_model] def residualPowerScopeMapping : CnLaw.LegalModel.EnumerationMapping residualPowerScope :=
  { entries := [("应当由最高国家权力机关行使的其他职权",[.highestStatePowerOrganMatter])] }

@[norm_projection] def residualPowerScopeProjection : CnLaw.LegalModel.EnumerationProjection residualPowerScope :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := []
    decode := residualPowerScopeMapping.decode }

@[legal_model] def listedPairsItem10Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem10 :=
  listedPairsItemMappingAt listedPairsItem10Reading listedPairsItemRoutes 0 listedPairsItem10Entries listedPairsItemRowsMatch (by decide)
    (present := by simp [listedPairsItem10Entries])

@[legal_model] def listedPairsItem11Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem11 :=
  listedPairsItemMappingAt listedPairsItem11Reading listedPairsItemRoutes 1 listedPairsItem11Entries listedPairsItemRowsMatch (by decide)
    (present := by simp [listedPairsItem11Entries])

@[legal_model] def listedPairsItem12Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem12 :=
  listedPairsItemMappingAt listedPairsItem12Reading listedPairsItemRoutes 2 listedPairsItem12Entries listedPairsItemRowsMatch (by decide)
    (present := by simp [listedPairsItem12Entries])

@[legal_model] def listedPairsItem13Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem13 :=
  listedPairsItemMappingAt listedPairsItem13Reading listedPairsItemRoutes 3 listedPairsItem13Entries listedPairsItemRowsMatch (by decide)
    (present := by simp [listedPairsItem13Entries])

@[legal_model] def listedPairsItem14Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem14 :=
  listedPairsItemMappingAt listedPairsItem14Reading listedPairsItemRoutes 4 listedPairsItem14Entries listedPairsItemRowsMatch (by decide)
    (present := by simp [listedPairsItem14Entries])

@[legal_model] def listedPairsItem15Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem15 :=
  listedPairsItemMappingAt listedPairsItem15Reading listedPairsItemRoutes 5 listedPairsItem15Entries listedPairsItemRowsMatch (by decide)
    (present := by simp [listedPairsItem15Entries])

/-! ## 既有解码查询入口 -/

@[legal_model] def listedSentenceModel :=
  CnLaw.LegalModel.mk listedFunctionsModelBinding.reading listedSentencePairs

end CnLaw.Semantics.Constitution.ListedPowers
