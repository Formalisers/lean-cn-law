import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-!
# 全国人大的人事选举、决定人选与罢免（第62条第4—9项、第63条第1—6项）

2018年修正文本以职务、行为、必要提名依据分别建模；个案资格、投票与程序不在本模块内。

## 职务列举与提名证据
第62条既包括选举主席、副主席、军委主席以及监察、法院、检察机关负责人，也包括按特定提名者决定国务院或军委有关人选。
“选举”与“决定人选”不是同一动作；模型中提名依据由职务路线确定，缺证不得等同于提名条件满足。
第63条罢免列举与第62条人选路线共用职务类型，但本条并未明示与选择路线相同的提名条件。
具体资格、投票有效性、提名提请是否真实及实际任免程序由其他法源与事实核对。
-/

namespace CnLaw.Semantics.Constitution.Personnel

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第62条第4—9项：选举与决定人选 -/

/-- 有限表示类型的全部构造子，用于穷尽输入而非法定范围假设。 -/
@[legal_auxiliary "穷尽表示类型供选任与罢免模型计算，不作为任何版本的法定职务名单"]
def officeUniverse : List Office :=
  [.president,.vicePresident,.premier,.vicePremier,.stateCouncillor,.minister,
   .commissionDirector,.auditorGeneral,.secretaryGeneral,.militaryChair,.militaryMember,
   .supervisionDirector,.courtPresident,.procuratorGeneral]

@[legal_auxiliary "有限类型全集的覆盖证明，不是法律职权判断"]
theorem officeUniverse_complete (office : Office) : office ∈ officeUniverse := by
  cases office <;> decide

@[legal_auxiliary "从正式条文树读取按印刷项分组的权能"]
def selectionItemRoutes : List (List Power) :=
  CongressPowers.current.expected.2.2.2.2.2.1

@[legal_auxiliary "查询第六十二条 2018 年版的选择路线"]
private def selectionRoutes : List Power := selectionItemRoutes.flatten

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
@[legal_auxiliary "以正式句树证明既有全域查询覆盖 2018 年职务"]
private theorem selectionHasOffice :
    officeUniverse.all (fun office => (selectionRoutes.find? (·.office == office)).isSome) = true := by
  decide +kernel

@[legal_auxiliary "对已证明覆盖职务全集的路线执行全域查询"]
private def coveredOfficeRoute (routes : List Power)
    (covers : officeUniverse.all (fun office => (routes.find? (·.office == office)).isSome) = true)
    (office : Office) : Power :=
  (routes.find? (·.office == office)).get
    ((List.all_eq_true (l := officeUniverse)
      (p := fun candidate => (routes.find? (·.office == candidate)).isSome)).mp
        covers office (officeUniverse_complete office))

/-- 既有全域入口读取第六十二条 2018 年版的树模型。 -/
@[legal_model] def selection : Office → Power :=
  coveredOfficeRoute selectionRoutes selectionHasOffice

/-- 外部认定须对应指定提名人及本次人选。此处核验提名条件，任命最终效力另行判断。
有提名者时核对相应外部认定，没有本条明列提名条件时不增造该事实要求；不判断其他任职手续。 -/
@[legal_model] def Power.nominationEvidence (power : Power) (assessment : Nominator → FactStatus) : FactStatus :=
  power.nomination.elim .established assessment


private def selectionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
    { source := (constitutionFamily.source .amended2018 62 "1.4" "（四）选举中华人民共和国主席、副主席；"), methods := [.literal]
      conclusion := "全国人大按所列职务分别选举或根据特定提名人决定人选。"
      scopeNote := "提名须针对该次人选；决定人选不等同于任命生效。"
      supporting := [⟨(constitutionFamily.source .amended2018 62 "1.5" "（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.6" "（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.7" "（七）选举国家监察委员会主任；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.8" "（八）选举最高人民法院院长；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.9" "（九）选举最高人民检察院检察长；"),.relatedProvision,"同一判断所涉独立条文。"⟩] }

@[legal_model] def selectionRouteModelBinding :=
  CnLaw.LegalModel.mk selectionReading (selection, Power.nominationEvidence)

/-! ## 第63条第1—6项：罢免职务 -/

/-- 第63条按所列 Office 给出全国人大罢免动作。本条未明定提名路线，不套用第62条决定人选的提名条件。 -/
@[legal_model] def removal (office : Office) : Power := ⟨npcOrgId, .remove, office, none⟩


@[legal_model] def removalRouteModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 63 "1.1" "（一）中华人民共和国主席、副主席；"), methods := [.literal]
      conclusion := "全国人大有权罢免各项所列职务。"
      scopeNote := "本条未列提名条件，其他程序法源另查。"
      supporting := [⟨(constitutionFamily.source .amended2018 63 "1.2" "（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 63 "1.3" "（三）中央军事委员会主席和中央军事委员会其他组成人员；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 63 "1.4" "（四）国家监察委员会主任；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 63 "1.5" "（五）最高人民法院院长；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 63 "1.6" "（六）最高人民检察院检察长。"),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((removal))


/-- 第63条总句的罢免行为与各项对象共同作为解释依据，不把提名路线移入罢免。 -/
@[legal_model] def removalPowers : CnLaw.LegalModel (List Power) :=
  ⟨{ removalRouteModelBinding.reading with
      source := (constitutionFamily.source .amended2018 63 "1" "全国人民代表大会有权罢免下列人员：")
      supporting := ⟨removalRouteModelBinding.reading.source,.relatedProvision,"首项明列职务。"⟩ :: removalRouteModelBinding.reading.supporting },
   officeUniverse.map removal⟩

@[legal_model] def removalPowerMapping : CnLaw.LegalModel.EnumerationMapping removalPowers :=
  { entries := [("中华人民共和国主席、副主席",[⟨npcOrgId,.remove,.president,none⟩,⟨npcOrgId,.remove,.vicePresident,none⟩]),
      ("国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长",[⟨npcOrgId,.remove,.premier,none⟩,⟨npcOrgId,.remove,.vicePremier,none⟩,⟨npcOrgId,.remove,.stateCouncillor,none⟩,⟨npcOrgId,.remove,.minister,none⟩,⟨npcOrgId,.remove,.commissionDirector,none⟩,⟨npcOrgId,.remove,.auditorGeneral,none⟩,⟨npcOrgId,.remove,.secretaryGeneral,none⟩]),
      ("中央军事委员会主席和中央军事委员会其他组成人员",[⟨npcOrgId,.remove,.militaryChair,none⟩,⟨npcOrgId,.remove,.militaryMember,none⟩]),
      ("国家监察委员会主任",[⟨npcOrgId,.remove,.supervisionDirector,none⟩]),
      ("最高人民法院院长",[⟨npcOrgId,.remove,.courtPresident,none⟩]),
      ("最高人民检察院检察长",[⟨npcOrgId,.remove,.procuratorGeneral,none⟩])] }

/-! ## 第62条第4—9项及第63条：逐项真实规范记录
既有 selection 与 removal 是权能模型，逐项绑定保证实际条项的完整职位、
选举／决定人选和提名主体均能独立对照；不将名单的总句冒充每个子项的证据。 -/
open CnLaw.LegalModel

/-- 罢免动作由实际记录提供；候选人名单的提名条件不会迁入罢免。 -/
@[legal_model] def decodeRemovalRecord (text : String) : Option (List Power) := do
  let offices ← text.dropPrefix? "罢免"
  removalPowerMapping.decode offices.toString


@[legal_model] def removalItem1 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 63 "1.1" "（一）中华人民共和国主席、副主席；"
     methods := [.literal],conclusion := "本项明列全国人大有权罢免的职务。"
     scopeNote := "本条未规定提名条件；个案程序另依法核验。"
     supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩] },([.president,.vicePresident] : List Office).map removal⟩

@[legal_model] def removalItem1Mapping : EnumerationMapping removalItem1 :=
  { entries := [("中华人民共和国主席、副主席",[⟨npcOrgId,.remove,.president,none⟩,⟨npcOrgId,.remove,.vicePresident,none⟩])] }

@[norm_projection] def removalItem1Projection : EnumerationProjection removalItem1 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


@[legal_model] def removalItem2 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 63 "1.2" "（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；"
     methods := [.literal],conclusion := "本项明列全国人大有权罢免的职务。"
     scopeNote := "本条未规定提名条件；个案程序另依法核验。"
     supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩] },([.premier,.vicePremier,.stateCouncillor,.minister,.commissionDirector,.auditorGeneral,.secretaryGeneral] : List Office).map removal⟩

@[legal_model] def removalItem2Mapping : EnumerationMapping removalItem2 :=
  { entries := [("国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长",[⟨npcOrgId,.remove,.premier,none⟩,⟨npcOrgId,.remove,.vicePremier,none⟩,⟨npcOrgId,.remove,.stateCouncillor,none⟩,⟨npcOrgId,.remove,.minister,none⟩,⟨npcOrgId,.remove,.commissionDirector,none⟩,⟨npcOrgId,.remove,.auditorGeneral,none⟩,⟨npcOrgId,.remove,.secretaryGeneral,none⟩])] }

@[norm_projection] def removalItem2Projection : EnumerationProjection removalItem2 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


@[legal_model] def removalItem3 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 63 "1.3" "（三）中央军事委员会主席和中央军事委员会其他组成人员；"
     methods := [.literal],conclusion := "本项明列全国人大有权罢免的职务。"
     scopeNote := "本条未规定提名条件；个案程序另依法核验。"
     supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩] },([.militaryChair,.militaryMember] : List Office).map removal⟩

@[legal_model] def removalItem3Mapping : EnumerationMapping removalItem3 :=
  { entries := [("中央军事委员会主席和中央军事委员会其他组成人员",[⟨npcOrgId,.remove,.militaryChair,none⟩,⟨npcOrgId,.remove,.militaryMember,none⟩])] }

@[norm_projection] def removalItem3Projection : EnumerationProjection removalItem3 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


@[legal_model] def removalItem4 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 63 "1.4" "（四）国家监察委员会主任；"
     methods := [.literal],conclusion := "本项明列全国人大有权罢免的职务。"
     scopeNote := "本条未规定提名条件；个案程序另依法核验。"
     supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩] },([.supervisionDirector] : List Office).map removal⟩

@[legal_model] def removalItem4Mapping : EnumerationMapping removalItem4 :=
  { entries := [("国家监察委员会主任",[⟨npcOrgId,.remove,.supervisionDirector,none⟩])] }

@[norm_projection] def removalItem4Projection : EnumerationProjection removalItem4 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


@[legal_model] def removalItem5 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 63 "1.5" "（五）最高人民法院院长；"
     methods := [.literal],conclusion := "本项明列全国人大有权罢免的职务。"
     scopeNote := "本条未规定提名条件；个案程序另依法核验。"
     supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩] },([.courtPresident] : List Office).map removal⟩

@[legal_model] def removalItem5Mapping : EnumerationMapping removalItem5 :=
  { entries := [("最高人民法院院长",[⟨npcOrgId,.remove,.courtPresident,none⟩])] }

@[norm_projection] def removalItem5Projection : EnumerationProjection removalItem5 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


@[legal_model] def removalItem6 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 63 "1.6" "（六）最高人民检察院检察长。"
     methods := [.literal],conclusion := "本项明列全国人大有权罢免的职务。"
     scopeNote := "本条未规定提名条件；个案程序另依法核验。"
     supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩] },([.procuratorGeneral] : List Office).map removal⟩

@[legal_model] def removalItem6Mapping : EnumerationMapping removalItem6 :=
  { entries := [("最高人民检察院检察长",[⟨npcOrgId,.remove,.procuratorGeneral,none⟩])] }

@[norm_projection] def removalItem6Projection : EnumerationProjection removalItem6 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


/-- 第63条统领句只确认共同的罢免机关及行为，子项对象各自核验。 -/
@[legal_model] def removalIntroduction : CnLaw.LegalModel (List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨removalPowers.reading,[.remove]⟩

@[legal_model] def removalIntroductionMapping : EnumerationMapping removalIntroduction :=
  { entries := [("全国人民代表大会有权罢免下列人员",[.remove])] }

@[norm_projection] def removalIntroductionProjection : EnumerationProjection removalIntroduction :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],
    decode := fun text => removalIntroductionMapping.decode ("全国人民代表大会" ++ text) }

/-! ## 既有解码查询入口 -/

@[legal_model] def removalDecoderBinding :=
  CnLaw.LegalModel.mk removalRouteModelBinding.reading decodeRemovalRecord

end CnLaw.Semantics.Constitution.Personnel
