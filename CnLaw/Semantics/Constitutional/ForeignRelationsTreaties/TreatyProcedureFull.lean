import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国缔结条约程序法》全法未登记条款形式化建模（第1至4、6、10、11、13至21条）

对应全国目录 `cn_02_020`（1990年12月28日第七届全国人民代表大会常务委员会第十七次会议通过、
同日公布并自公布之日起施行）。全部引文逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/缔结条约程序法`。

既有仓库模块已覆盖本法第5、7、8、9、12条（其中第7条第4款与第8条第2款在
`CnLaw.Semantics.Constitutional.TreatyProcedure.Instruments`，第5、9、12条的结构缺口在
`CnLaw.Findings.NationalAudit.Constitutional`）。本模块在不修改任何既有文件的前提下，完整建模其余全部
16 条未覆盖条款（第1、2、3、4、6、10、11、13、14、15、16、17、18、19、20、21条），使《缔结条约程序法》
达到 21/21 条 100% 全覆盖。

## 核心规则与显性边界/冲突证明
1. **第3条四机关宪法分工**：国务院缔约、全国人大常委会决定批准和废除、国家主席根据常委会决定予以批准和废除、
   外交部在国务院领导下管理具体事务；国家主席无常委会决定不得单方批准或废除。
2. **第6条第2款第4项谈判与签署不对称边界**：派往国际会议或国际组织的代表仅在“参加条约、协定谈判”时免具全权证书，
   不同于第1至3项同时豁免谈判与签署，若签署条约则不适用第4项豁免。
3. **第11条多边加入双轨决定与统一签署规则**：依是否属于第7条第2款范围在全国人大常委会与国务院之间分流决定权
   （未核定时保持 `.undetermined`），但两轨加入书均由外交部长签署（区别于第7条第4款主席签署+外长副署）。
4. **第14条保存机关缺口**：明列国家/政府名义双边正本与多边核证副本归外交部、部门名义双边正本归本部门，
   但字面未覆盖第2条所列“其他具有条约、协定性质的文件”。
5. **第19条比照缔结程序的传导不对称**：对于第7条第2款重要多边条约，若经第12条国务院接受方式缔结，
   依第19条比照程序其修改、废除或退出同样落入国务院决定轨道，而与第7条批准或第11条第2款第1项加入的常委会轨道分歧。
6. **第21条施行日期精确公历边界**：采用 `CnLaw.Kernel.TimePeriod.Ymd`（`1990-12-28`），非法公历日期返回 `.undetermined`。
-/

namespace CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.TreatyProcedureFull

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation CnLaw.TimePeriod

@[legal_auxiliary "三值逻辑合取否定充要条件，不涉及具体法律判断"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑列表全合取否定充要条件，不涉及具体法律判断"]
private theorem fs_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_eq_negated_iff, List.mem_cons, exists_eq_or_imp,
      fs_all_eq_negated_iff]

/-! ## 第1条：宪法依据 -/

/-- 第1条制定依据核对输入。 -/
@[legal_model] structure Art1BasisFacts where
  constitutionalBasis : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1BasisValid (f : Art1BasisFacts) : FactStatus :=
  f.constitutionalBasis

@[legal_model] def art1BasisModel : LegalModel (Art1BasisFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 1, "1"⟩,
     "根据中华人民共和国宪法，制定本法。"⟩
    "第1条确立本法以中华人民共和国宪法为制定依据。"
    "仅表达宪法授权依据，具体宪法条约条款另见宪法第67、81、89条。"
    art1BasisValid
    (externalFacts := ["待核程序或规范是否具备中华人民共和国宪法依据。"])

theorem art1_basis_iff (f : Art1BasisFacts) :
    art1BasisValid f = f.constitutionalBasis :=
  rfl

/-! ## 第2条：适用范围（双边/多边 × 三类文书） -/

/-- 第2条明列的缔约方结构：双边与多边。 -/
@[legal_model, legal_non_action] inductive TreatyPartyKind where
  | bilateral
  | multilateral
  deriving DecidableEq, Repr

@[legal_model] def art2PartyKinds : LegalModel (List TreatyPartyKind) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 2, "1"⟩,
       "本法适用于中华人民共和国同外国缔结的双边和多边条约、协定和其他具有条约、协定性质的文件。"⟩
      "第2条明列双边与多边两类缔约方结构。"
      "同国际组织缔结条约和协定另由第18条衔接适用本法及有关国际组织章程。")
    [("双边", .bilateral), ("多边", .multilateral)]

@[legal_model] def art2PartyKindMapping : LegalModel.EnumerationMapping art2PartyKinds :=
  art2PartyKinds.mapAtoms [("双边", .bilateral), ("多边", .multilateral)]

/-- 第2条明列的三类受调整国际文书。 -/
@[legal_model, legal_non_action] inductive TreatyDocCategory where
  | treaty
  | agreement
  | otherTreatyNatureDoc
  deriving DecidableEq, Repr

@[legal_model] def art2DocCategories : LegalModel (List TreatyDocCategory) :=
  LegalModel.ofAtoms
    (Reading.literal
      art2PartyKinds.reading.source
      "第2条明列条约、协定和其他具有条约、协定性质的文件三类文书。"
      "与后文第5、6、9、14条仅提及条约、协定或协定的范围差异在相关条款如实保留。")
    [("条约", .treaty),
     ("协定", .agreement),
     ("其他具有条约、协定性质的文件", .otherTreatyNatureDoc)]

@[legal_model] def art2DocCategoryMapping : LegalModel.EnumerationMapping art2DocCategories :=
  art2DocCategories.mapAtoms
    [("条约", .treaty),
     ("协定", .agreement),
     ("其他具有条约、协定性质的文件", .otherTreatyNatureDoc)]

/-- 第2条适用范围输入事实。 -/
@[legal_model] structure Art2ScopeFacts where
  partyKind : TreatyPartyKind
  docCategory : TreatyDocCategory
  concludedByPRCWithForeignState : FactStatus
  deriving DecidableEq, Repr

/-- 第2条：中华人民共和国同外国缔结的双边/多边条约、协定及其他具有条约、协定性质的文件均适用本法。 -/
@[legal_model] def art2InScope (f : Art2ScopeFacts) : FactStatus :=
  let _ := (f.partyKind, f.docCategory)
  f.concludedByPRCWithForeignState

@[legal_model] def art2ScopeModel : LegalModel (Art2ScopeFacts → FactStatus) :=
  art2PartyKinds.withExpected art2InScope
    "第2条涵盖所有双边与多边的条约、协定及其他具有条约、协定性质的文件，只要系中华人民共和国同外国缔结即适用本法。"
    "同国际组织缔结的条约和协定适用第18条。"

theorem art2_all_three_categories_in_scope (p : TreatyPartyKind) (d : TreatyDocCategory)
    (c : FactStatus) :
    art2InScope ⟨p, d, c⟩ = c :=
  rfl

/-! ## 第3条：四机关缔约与批准废除权限分工 -/

/-- 第3条明列的四类缔约与批准废除机关。 -/
@[legal_model, legal_non_action] inductive Art3TreatyOrgan where
  | stateCouncil
  | npcStandingCommittee
  | presidentOfPRC
  | ministryOfForeignAffairs
  | otherOrgan
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第3条四款未明列的其他机关，用于验证缔约与批准废除越权边界"]
  Art3TreatyOrgan.otherOrgan

@[legal_model] def art3TreatyOrgans : LegalModel (List Art3TreatyOrgan) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 3, "1"⟩,
       "中华人民共和国国务院，即中央人民政府，同外国缔结条约和协定。"⟩
      "第3条四款分别配置国务院、全国人民代表大会常务委员会、中华人民共和国主席与中华人民共和国外交部四类机关的缔约职权。"
      "注意全国人民代表大会未在第3条明列；其与《对外关系法》第10条第1款的文本张力见跨法对照模块。"
      (supporting :=
        [.related ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 3, "2"⟩,
          "中华人民共和国全国人民代表大会常务委员会决定同外国缔结的条约和重要协定的批准和废除。"⟩
          "第3条第2款规定全国人大常委会决定批准和废除。",
         .related ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 3, "3"⟩,
          "中华人民共和国主席根据全国人民代表大会常务委员会的决定，批准和废除同外国缔结的条约和重要协定。"⟩
          "第3条第3款规定国家主席根据常委会决定批准和废除。",
         .related ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 3, "4"⟩,
          "中华人民共和国外交部在国务院领导下管理同外国缔结条约和协定的具体事务。"⟩
          "第3条第4款规定外交部在国务院领导下管理具体事务。"]))
    [("中华人民共和国国务院", .stateCouncil),
     ("中华人民共和国全国人民代表大会常务委员会", .npcStandingCommittee),
     ("中华人民共和国主席", .presidentOfPRC),
     ("中华人民共和国外交部", .ministryOfForeignAffairs)]

@[legal_model] def art3TreatyOrganMapping : LegalModel.EnumerationMapping art3TreatyOrgans :=
  art3TreatyOrgans.mapAtoms
    [("中华人民共和国国务院", .stateCouncil),
     ("中华人民共和国全国人民代表大会常务委员会", .npcStandingCommittee),
     ("中华人民共和国主席", .presidentOfPRC),
     ("中华人民共和国外交部", .ministryOfForeignAffairs)]

/-- 第3条复用宪法已登记的国务院与中华人民共和国主席机关身份。 -/
@[legal_model, legal_organization_use] def art3TreatyOrganRefs :
    Organization.OrganizationReferences art3TreatyOrganMapping :=
  art3TreatyOrganMapping.orgRefs fun
    | .stateCouncil => some (.organization CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId)
    | .presidentOfPRC => some (.organization CnLaw.Semantics.OrganizationAuthority.presidencyOrgId)
    | _ => none

/-- 第3条四款明列的四项法定缔约职能动作。 -/
@[legal_model, legal_action] inductive Art3TreatyRole where
  | concludeTreaties
  | decideRatificationOrAbrogation
  | ratifyOrAbrogatePursuantToDecision
  | manageSpecificAffairs
  deriving DecidableEq, Repr

@[legal_model] def art3TreatyRoles : LegalModel (List Art3TreatyRole) :=
  LegalModel.ofAtoms
    (Reading.literal
      art3TreatyOrgans.reading.source
      "第3条四款明列同外国缔结条约和协定、决定批准和废除、根据常委会决定批准和废除、管理具体事务四项职权动作。"
      "决定批准和废除（常委会）与予以批准和废除（国家主席）构成严格二步制。"
      (supporting := art3TreatyOrgans.reading.supporting))
    [("同外国缔结条约和协定", .concludeTreaties),
     ("决定同外国缔结的条约和重要协定的批准和废除", .decideRatificationOrAbrogation),
     ("批准和废除同外国缔结的条约和重要协定", .ratifyOrAbrogatePursuantToDecision),
     ("管理同外国缔结条约和协定的具体事务", .manageSpecificAffairs)]

@[legal_model] def art3TreatyRoleMapping : LegalModel.EnumerationMapping art3TreatyRoles :=
  art3TreatyRoles.mapAtoms
    [("同外国缔结条约和协定", .concludeTreaties),
     ("决定同外国缔结的条约和重要协定的批准和废除", .decideRatificationOrAbrogation),
     ("批准和废除同外国缔结的条约和重要协定", .ratifyOrAbrogatePursuantToDecision),
     ("管理同外国缔结条约和协定的具体事务", .manageSpecificAffairs)]

@[legal_model] def art3TreatyRoleConcepts :
    LegalModel (Art3TreatyRole → List Shared.ActionVocabulary.Action) :=
  art3TreatyRoles.withExpected
    (fun
      | .concludeTreaties => [.conclude]
      | .decideRatificationOrAbrogation => [.decide, .approve, .abrogate]
      | .ratifyOrAbrogatePursuantToDecision => [.approve, .abrogate]
      | .manageSpecificAffairs => [.manage])
    "将第3条四项缔约职权映射至共享动作词汇。"
    "主体专属归属与前置决定条件由 art3RoleAuthorized 严格判定。"

/-- 第3条职权行使审查输入。 -/
@[legal_model] structure Art3RoleCase where
  organ : Art3TreatyOrgan
  role : Art3TreatyRole
  npcscDecisionMade : FactStatus
  underStateCouncilLeadership : FactStatus
  deriving DecidableEq, Repr

/-- 第3条职权归属及前置条件规则：
- 国务院：缔结条约和协定；
- 全国人大常委会：决定条约和重要协定的批准和废除；
- 国家主席：必须以全国人大常委会作出决定（`npcscDecisionMade`）为前提，方得批准和废除；
- 外交部：必须在国务院领导下（`underStateCouncilLeadership`）管理具体事务。 -/
@[legal_model] def art3RoleAuthorized (c : Art3RoleCase) : FactStatus :=
  match c.organ, c.role with
  | .stateCouncil, .concludeTreaties => .established
  | .npcStandingCommittee, .decideRatificationOrAbrogation => .established
  | .presidentOfPRC, .ratifyOrAbrogatePursuantToDecision => c.npcscDecisionMade
  | .ministryOfForeignAffairs, .manageSpecificAffairs => c.underStateCouncilLeadership
  | _, _ => .negated

@[legal_model] def art3RoleModel : LegalModel (Art3RoleCase → FactStatus) :=
  art3TreatyRoles.withExpected art3RoleAuthorized
    "第3条严格区分四类机关职权：国家主席批准或废除须有全国人大常委会前置决定，外交部管理具体事务须在国务院领导下。"
    "不替代第5至12条关于核准、加入、接受及备案登记的分流规则。"

/-- 第3条全矩阵三态刻画：覆盖国务院缔约、全国人大常委会决定批准和废除、国家主席依常委会决定批准和废除、
外交部在国务院领导下管理具体事务全部四项职权及越权排除边界，并锁定未决事实不塌缩。 -/
theorem art3_role_full_characterization (c : Art3RoleCase) :
    (art3RoleAuthorized c = .established ↔
      (c.organ = .stateCouncil ∧ c.role = .concludeTreaties) ∨
      (c.organ = .npcStandingCommittee ∧ c.role = .decideRatificationOrAbrogation) ∨
      (c.organ = .presidentOfPRC ∧ c.role = .ratifyOrAbrogatePursuantToDecision ∧ c.npcscDecisionMade = .established) ∨
      (c.organ = .ministryOfForeignAffairs ∧ c.role = .manageSpecificAffairs ∧ c.underStateCouncilLeadership = .established)) ∧
    (art3RoleAuthorized c = .negated ↔
      ¬ ((c.organ = .stateCouncil ∧ c.role = .concludeTreaties) ∨
         (c.organ = .npcStandingCommittee ∧ c.role = .decideRatificationOrAbrogation) ∨
         (c.organ = .presidentOfPRC ∧ c.role = .ratifyOrAbrogatePursuantToDecision ∧ c.npcscDecisionMade ≠ .negated) ∨
         (c.organ = .ministryOfForeignAffairs ∧ c.role = .manageSpecificAffairs ∧ c.underStateCouncilLeadership ≠ .negated))) := by
  cases c with
  | mk organ role dec lead =>
    cases organ <;> cases role <;> cases dec <;> cases lead <;> decide

theorem art3_president_requires_npcsc_decision (c : Art3RoleCase) :
    (art3RoleAuthorized { c with role := .ratifyOrAbrogatePursuantToDecision } = .established ↔
      c.organ = .presidentOfPRC ∧ c.npcscDecisionMade = .established) ∧
    (art3RoleAuthorized { c with role := .ratifyOrAbrogatePursuantToDecision } = .negated ↔
      c.organ ≠ .presidentOfPRC ∨ c.npcscDecisionMade = .negated) ∧
    (art3RoleAuthorized ⟨.presidentOfPRC, .ratifyOrAbrogatePursuantToDecision, c.npcscDecisionMade, c.underStateCouncilLeadership⟩ =
      c.npcscDecisionMade) ∧
    (art3RoleAuthorized ⟨.ministryOfForeignAffairs, .manageSpecificAffairs, c.npcscDecisionMade, c.underStateCouncilLeadership⟩ =
      c.underStateCouncilLeadership) := by
  cases c with
  | mk organ _ dec lead =>
    refine ⟨?_, ?_, rfl, rfl⟩
    · cases organ <;> cases dec <;> simp [art3RoleAuthorized]
    · cases organ <;> cases dec <;> simp [art3RoleAuthorized]

theorem art3_npcsc_decides_not_ratifies_directly (dec lead : FactStatus) :
    art3RoleAuthorized ⟨.npcStandingCommittee, .decideRatificationOrAbrogation, dec, lead⟩ = .established ∧
    art3RoleAuthorized ⟨.npcStandingCommittee, .ratifyOrAbrogatePursuantToDecision, dec, lead⟩ = .negated := by
  cases dec <;> cases lead <;> decide

/-! ## 第4条：缔约的三种法定名义 -/

/-- 第4条明列的三种缔约名义。 -/
@[legal_model, legal_non_action] inductive ConcludingName where
  | prc
  | prcGovernment
  | prcGovernmentDepartment
  | otherName
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第4条未明列的其他缔约名义（如地方政府或非政府机构名义），用于检验法定名义边界"]
  ConcludingName.otherName

@[legal_model] def art4ConcludingNames : LegalModel (List ConcludingName) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 4, "1"⟩,
       "中华人民共和国以下列名义同外国缔结条约和协定：（一）中华人民共和国；（二）中华人民共和国政府；（三）中华人民共和国政府部门。"⟩
      "第4条排他列举中华人民共和国、中华人民共和国政府与中华人民共和国政府部门三种缔约名义。"
      "名义层级直接决定第5、6、9、14条的决定程序、代表委派、登记备案与正本保存规则。")
    [("中华人民共和国", .prc),
     ("中华人民共和国政府", .prcGovernment),
     ("中华人民共和国政府部门", .prcGovernmentDepartment)]

@[legal_model] def art4ConcludingNameMapping :
    LegalModel.EnumerationMapping art4ConcludingNames :=
  art4ConcludingNames.mapAtoms
    [("中华人民共和国", .prc),
     ("中华人民共和国政府", .prcGovernment),
     ("中华人民共和国政府部门", .prcGovernmentDepartment)]

@[legal_model] def art4NamePermitted : ConcludingName → FactStatus
  | .prc | .prcGovernment | .prcGovernmentDepartment => .established
  | .otherName => .negated

@[legal_model] def art4NameModel : LegalModel (ConcludingName → FactStatus) :=
  art4ConcludingNames.withExpected art4NamePermitted
    "仅第4条明列的三类名义属于法定同外国缔结条约和协定的名义。"
    "香港、澳门特别行政区依基本法以“中国香港”“中国澳门”名义对外缔结协定另受基本法规范。"

theorem art4_name_permitted_iff (n : ConcludingName) :
    (art4NamePermitted n = .established ↔ n ≠ .otherName) ∧
    (art4NamePermitted n = .negated ↔ n = .otherName) := by
  cases n <;> decide

/-! ## 第6条：代表委派、全权证书/授权证书签署与四类免具全权证书边界 -/

/-- 第6条第1款明列的证书类别。 -/
@[legal_model, legal_non_action] inductive CredentialKind where
  | fullPowers
  | authorizationCertificate
  deriving DecidableEq, Repr

@[legal_model] def art6CredentialKinds : LegalModel (List CredentialKind) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 6, "1"⟩,
       "谈判和签署条约、协定的代表按照下列程序委派：（一）以中华人民共和国名义或者中华人民共和国政府名义缔结条约、协定，由外交部或者国务院有关部门报请国务院委派代表。代表的全权证书由国务院总理签署，也可以由外交部长签署；（二）以中华人民共和国政府部门名义缔结协定，由部门首长委派代表。代表的授权证书由部门首长签署。部门首长签署以本部门名义缔结的协定，各方约定出具全权证书的，全权证书由国务院总理签署，也可以由外交部长签署。"⟩
      "第6条第1款区分国家/政府名义（或各方约定出具时）的全权证书与部门名义的授权证书两类凭证。"
      "全权证书仅由国务院总理或外交部长签署，授权证书由部门首长签署。")
    [("全权证书", .fullPowers), ("授权证书", .authorizationCertificate)]

@[legal_model] def art6CredentialKindMapping :
    LegalModel.EnumerationMapping art6CredentialKinds :=
  art6CredentialKinds.mapAtoms
    [("全权证书", .fullPowers), ("授权证书", .authorizationCertificate)]

/-- 第6条第1款明列的证书签署人。 -/
@[legal_model, legal_non_action] inductive CredentialSigner where
  | premier
  | foreignMinister
  | departmentHead
  | otherSigner
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第6条第1款未授权签署全权证书或授权证书的其他人员，用于验证越权签署反例"]
  CredentialSigner.otherSigner

@[legal_model] def art6CredentialSigners : LegalModel (List CredentialSigner) :=
  LegalModel.ofAtoms
    (Reading.literal
      art6CredentialKinds.reading.source
      "第6条第1款明列国务院总理、外交部长与部门首长三类凭证签署人。"
      "部门首长不得签署全权证书；各方约定部门首长签协定需出具全权证书时，改由总理或外交部长签署。")
    [("国务院总理", .premier),
     ("外交部长", .foreignMinister),
     ("部门首长", .departmentHead)]

@[legal_model] def art6CredentialSignerMapping :
    LegalModel.EnumerationMapping art6CredentialSigners :=
  art6CredentialSigners.mapAtoms
    [("国务院总理", .premier),
     ("外交部长", .foreignMinister),
     ("部门首长", .departmentHead)]

/-- 第6条第1款证书签发与委派审查输入。 -/
@[legal_model] structure Art6CredentialCase where
  concludingName : ConcludingName
  credential : CredentialKind
  signer : CredentialSigner
  appointedByProperAuthority : FactStatus
  deptHeadPersonallySignsAndPartiesAgreedFullPowers : FactStatus
  deriving DecidableEq, Repr

/-- 第6条第1款规则：
- 国家/政府名义：须报请国务院委派，出具全权证书，由总理或外交部长签署；
- 部门名义：若非各方约定部门首长出具全权证书情形，由部门首长委派并签署授权证书；
  若属部门首长签署本部门名义协定且各方约定出具全权证书，则出具全权证书并由总理或外交部长签署。 -/
@[legal_model] def art6CredentialValid (c : Art6CredentialCase) : FactStatus :=
  let signerIsPremierOrFM : FactStatus :=
    match c.signer with
    | .premier | .foreignMinister => .established
    | _ => .negated
  let signerIsDeptHead : FactStatus :=
    match c.signer with
    | .departmentHead => .established
    | _ => .negated
  match c.concludingName with
  | .prc | .prcGovernment =>
      match c.credential with
      | .fullPowers => c.appointedByProperAuthority.and signerIsPremierOrFM
      | .authorizationCertificate => .negated
  | .prcGovernmentDepartment =>
      match c.credential with
      | .authorizationCertificate =>
          FactStatus.all
            [c.appointedByProperAuthority, signerIsDeptHead,
             c.deptHeadPersonallySignsAndPartiesAgreedFullPowers.not]
      | .fullPowers =>
          FactStatus.all
            [c.appointedByProperAuthority, signerIsPremierOrFM,
             c.deptHeadPersonallySignsAndPartiesAgreedFullPowers]
  | .otherName => .negated

@[legal_model] def art6CredentialModel : LegalModel (Art6CredentialCase → FactStatus) :=
  art6CredentialKinds.withExpected art6CredentialValid
    "第6条第1款依缔约名义与是否约定出具全权证书严格匹配证书类型与签署人；全权证书在任何情形下均由国务院总理或外交部长签署。"
    "不含第6条第2款无须出具全权证书的免具情形（另由 art6ExemptFromFullPowers 判定）。"

/-- 第6条第2款明列的四类无须出具全权证书人员身份。 -/
@[legal_model, legal_non_action] inductive Art6ExemptPerson where
  | premier
  | foreignMinister
  | embassyHeadForHostStateTreaty
  | deptHeadForDeptAgreement
  | delegateInIntlConferenceOrOrg
  | otherPerson
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第6条第2款四项以外的人员身份，用于检验非豁免人员仍须出具全权证书"]
  Art6ExemptPerson.otherPerson

@[legal_model] def art6ExemptPersons : LegalModel (List Art6ExemptPerson) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 6, "2"⟩,
       "下列人员谈判、签署条约、协定，无须出具全权证书：（一）国务院总理、外交部长；（二）谈判、签署与驻在国缔结条约、协定的中华人民共和国驻该国使馆馆长，但是各方另有约定的除外；（三）谈判、签署以本部门名义缔结协定的中华人民共和国政府部门首长，但是各方另有约定的除外；（四）中华人民共和国派往国际会议或者派驻国际组织，并在该会议或者该组织内参加条约、协定谈判的代表，但是该会议另有约定或者该组织章程另有规定的除外。"⟩
      "第6条第2款列举四类免具全权证书人员，其中第2至4项附“另有约定/章程另有规定除外”但书，且第4项仅限谈判而不及于签署。"
      "使馆馆长须限于与驻在国缔结条约协定，部门首长须限于本部门名义协定，国际会议/组织代表须限于该会议或组织内参加谈判。")
    [("国务院总理", .premier),
     ("外交部长", .foreignMinister),
     ("中华人民共和国驻该国使馆馆长", .embassyHeadForHostStateTreaty),
     ("中华人民共和国政府部门首长", .deptHeadForDeptAgreement),
     ("中华人民共和国派往国际会议或者派驻国际组织，并在该会议或者该组织内参加条约、协定谈判的代表", .delegateInIntlConferenceOrOrg)]

@[legal_model] def art6ExemptPersonMapping : LegalModel.EnumerationMapping art6ExemptPersons :=
  art6ExemptPersons.mapAtoms
    [("国务院总理", .premier),
     ("外交部长", .foreignMinister),
     ("中华人民共和国驻该国使馆馆长", .embassyHeadForHostStateTreaty),
     ("中华人民共和国政府部门首长", .deptHeadForDeptAgreement),
     ("中华人民共和国派往国际会议或者派驻国际组织，并在该会议或者该组织内参加条约、协定谈判的代表", .delegateInIntlConferenceOrOrg)]

/-- 第6条第2款涉及的两项缔约阶段动作：谈判与签署。 -/
@[legal_model, legal_action] inductive Art6StageAction where
  | negotiate
  | sign
  deriving DecidableEq, Repr

@[legal_model] def art6StageActions : LegalModel (List Art6StageAction) :=
  LegalModel.ofAtoms
    (Reading.literal
      art6ExemptPersons.reading.source
      "第6条第2款统领句列举谈判、签署两项阶段动作，而第4项原文仅写明“参加条约、协定谈判”。"
      "二者的差异构成第6条第2款的核心权限不对称边界。")
    [("谈判", .negotiate), ("签署", .sign)]

@[legal_model] def art6StageActionMapping : LegalModel.EnumerationMapping art6StageActions :=
  art6StageActions.mapAtoms [("谈判", .negotiate), ("签署", .sign)]

@[legal_model] def art6StageActionConcepts :
    LegalModel (Art6StageAction → List Shared.ActionVocabulary.Action) :=
  art6StageActions.withExpected
    (fun
      | .negotiate => [.conduct]
      | .sign => [.sign])
    "将谈判与签署分别映射至共享动作概念。"
    "是否免具全权证书由 art6ExemptFromFullPowers 判定。"

/-- 第6条第2款免具全权证书审查输入。 -/
@[legal_model] structure Art6ExemptionCase where
  person : Art6ExemptPerson
  stageAction : Art6StageAction
  partiesOrCharterProvidedOtherwise : FactStatus
  deriving DecidableEq, Repr

/-- 第6条第2款免具全权证书判定：
- 第1项（总理、外交部长）：谈判、签署一律无须出具全权证书，无“另有约定”但书；
- 第2、3项（使馆馆长对驻在国、部门首长对本部门协定）：谈判与签署在无相反约定时豁免；
- 第4项（派往国际会议/组织代表）：**仅限谈判（`negotiate`）**在无会议相反约定或组织章程相反规定时豁免，**签署（`sign`）不豁免**！ -/
@[legal_model] def art6ExemptFromFullPowers (c : Art6ExemptionCase) : FactStatus :=
  match c.person, c.stageAction with
  | .premier, _ => .established
  | .foreignMinister, _ => .established
  | .embassyHeadForHostStateTreaty, _ => c.partiesOrCharterProvidedOtherwise.not
  | .deptHeadForDeptAgreement, _ => c.partiesOrCharterProvidedOtherwise.not
  | .delegateInIntlConferenceOrOrg, .negotiate => c.partiesOrCharterProvidedOtherwise.not
  | .delegateInIntlConferenceOrOrg, .sign => .negated
  | .otherPerson, _ => .negated

@[legal_model] def art6ExemptionModel : LegalModel (Art6ExemptionCase → FactStatus) :=
  art6ExemptPersons.withExpected art6ExemptFromFullPowers
    "第6条第2款第1项无条件免具全权证书；第2、3项受各方另有约定但书限制；第4项仅豁免在国际会议或组织内的谈判，不豁免签署。"
    "与《维也纳条约法公约》第7条第2款（丙）项仅限通过条约约文的结构一致。"

/-- 关键边界与全分支三态刻画定理：对全部人员类别（含 `otherPerson`）与全部阶段动作（`negotiate` 与 `sign`）
完整刻画第6条第2款免具全权证书的 `= .established` 与 `= .negated` 充要条件（并由此锁定第2至4项在但书未决时保持 `.undetermined`），
同时显性证出第4项对国际会议/组织代表仅豁免谈判、不豁免签署。 -/
theorem art6_item4_negotiate_only_asymmetry (optOut : FactStatus) :
    art6ExemptFromFullPowers ⟨.delegateInIntlConferenceOrOrg, .sign, optOut⟩ = .negated ∧
    art6ExemptFromFullPowers ⟨.delegateInIntlConferenceOrOrg, .negotiate, optOut⟩ = optOut.not ∧
    art6ExemptFromFullPowers ⟨.embassyHeadForHostStateTreaty, .sign, optOut⟩ = optOut.not ∧
    art6ExemptFromFullPowers ⟨.embassyHeadForHostStateTreaty, .negotiate, optOut⟩ = optOut.not ∧
    art6ExemptFromFullPowers ⟨.deptHeadForDeptAgreement, .sign, optOut⟩ = optOut.not ∧
    art6ExemptFromFullPowers ⟨.deptHeadForDeptAgreement, .negotiate, optOut⟩ = optOut.not ∧
    art6ExemptFromFullPowers ⟨.premier, .sign, optOut⟩ = .established ∧
    art6ExemptFromFullPowers ⟨.premier, .negotiate, optOut⟩ = .established ∧
    art6ExemptFromFullPowers ⟨.foreignMinister, .sign, optOut⟩ = .established ∧
    art6ExemptFromFullPowers ⟨.foreignMinister, .negotiate, optOut⟩ = .established ∧
    art6ExemptFromFullPowers ⟨.otherPerson, .sign, optOut⟩ = .negated ∧
    art6ExemptFromFullPowers ⟨.otherPerson, .negotiate, optOut⟩ = .negated := by
  cases optOut <;> decide

theorem art6_exemption_full_characterization (c : Art6ExemptionCase) :
    (art6ExemptFromFullPowers c = .established ↔
      c.person = .premier ∨ c.person = .foreignMinister ∨
      ((c.person = .embassyHeadForHostStateTreaty ∨ c.person = .deptHeadForDeptAgreement ∨
        (c.person = .delegateInIntlConferenceOrOrg ∧ c.stageAction = .negotiate)) ∧
       c.partiesOrCharterProvidedOtherwise = .negated)) ∧
    (art6ExemptFromFullPowers c = .negated ↔
      c.person = .otherPerson ∨
      (c.person = .delegateInIntlConferenceOrOrg ∧ c.stageAction = .sign) ∨
      ((c.person = .embassyHeadForHostStateTreaty ∨ c.person = .deptHeadForDeptAgreement ∨
        (c.person = .delegateInIntlConferenceOrOrg ∧ c.stageAction = .negotiate)) ∧
       c.partiesOrCharterProvidedOtherwise = .established)) := by
  cases c with
  | mk p act opt =>
    cases p <;> cases act <;> cases opt <;> decide

theorem art6_credential_full_characterization (c : Art6CredentialCase) :
    (art6CredentialValid c = .established ↔
      c.appointedByProperAuthority = .established ∧
      (((c.concludingName = .prc ∨ c.concludingName = .prcGovernment) ∧
        c.credential = .fullPowers ∧ (c.signer = .premier ∨ c.signer = .foreignMinister)) ∨
       (c.concludingName = .prcGovernmentDepartment ∧
        ((c.credential = .authorizationCertificate ∧ c.signer = .departmentHead ∧
          c.deptHeadPersonallySignsAndPartiesAgreedFullPowers = .negated) ∨
         (c.credential = .fullPowers ∧ (c.signer = .premier ∨ c.signer = .foreignMinister) ∧
          c.deptHeadPersonallySignsAndPartiesAgreedFullPowers = .established))))) ∧
    (art6CredentialValid c = .negated ↔
      c.concludingName = .otherName ∨
      ((c.concludingName = .prc ∨ c.concludingName = .prcGovernment) ∧
        (c.credential = .authorizationCertificate ∨
         c.appointedByProperAuthority = .negated ∨
         (c.signer ≠ .premier ∧ c.signer ≠ .foreignMinister))) ∨
      (c.concludingName = .prcGovernmentDepartment ∧
        ((c.credential = .authorizationCertificate ∧
          (c.appointedByProperAuthority = .negated ∨ c.signer ≠ .departmentHead ∨
           c.deptHeadPersonallySignsAndPartiesAgreedFullPowers = .established)) ∨
         (c.credential = .fullPowers ∧
          (c.appointedByProperAuthority = .negated ∨ (c.signer ≠ .premier ∧ c.signer ≠ .foreignMinister) ∨
           c.deptHeadPersonallySignsAndPartiesAgreedFullPowers = .negated))))) := by
  cases c with
  | mk nm cred sgn app agreed =>
    cases nm <;> cases cred <;> cases sgn <;> cases app <;> cases agreed <;> decide

/-! ## 第10条：缔约双方国内生效程序不同时的相互通知生效与外交部办理 -/

/-- 第10条第2款按第7、8、9条分流的国内程序类型。 -/
@[legal_model, legal_non_action] inductive Art10DomesticStep where
  | ratificationArt7
  | approvalArt8
  | filingArt9
  | registrationArt9
  deriving DecidableEq, Repr

@[legal_model] def art10DomesticSteps : LegalModel (List Art10DomesticStep) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 10, "2"⟩,
       "前款所列条约、协定签署后，应当区别情况依照本法第七条、第八条、第九条的规定办理批准、核准、备案或者登记手续。通知照会的手续由外交部办理。"⟩
      "第10条第2款明确异种国内程序条约签署后仍须按第7至9条办理批准、核准、备案或者登记手续，并由外交部统一办理通知照会。"
      "不代替第7至9条自身对各类文书的适用范围判断。")
    [("批准", .ratificationArt7),
     ("核准", .approvalArt8),
     ("备案", .filingArt9),
     ("登记", .registrationArt9)]

@[legal_model] def art10DomesticStepMapping : LegalModel.EnumerationMapping art10DomesticSteps :=
  art10DomesticSteps.mapAtoms
    [("批准", .ratificationArt7),
     ("核准", .approvalArt8),
     ("备案", .filingArt9),
     ("登记", .registrationArt9)]

/-- 第10条异种国内程序生效审查输入。 -/
@[legal_model] structure Art10Facts where
  partiesDomesticProceduresDiffer : FactStatus
  domesticStep : Art10DomesticStep
  chinaCompletedApplicableStep : FactStatus
  otherPartyCompletedDomesticStep : FactStatus
  mutualDiplomaticNotesExchanged : FactStatus
  notesHandledByMFA : FactStatus
  deriving DecidableEq, Repr

/-- 第10条规则：双方国内生效程序不同时，须双方均完成各自国内程序、以外交照会方式相互通知且由外交部办理通知照会手续，方依本条生效。 -/
@[legal_model] def art10EffectiveByExchangeOfNotes (f : Art10Facts) : FactStatus :=
  let _ := f.domesticStep
  FactStatus.all
    [f.partiesDomesticProceduresDiffer,
     f.chinaCompletedApplicableStep,
     f.otherPartyCompletedDomesticStep,
     f.mutualDiplomaticNotesExchanged,
     f.notesHandledByMFA]

@[legal_model] def art10Model : LegalModel (Art10Facts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 10, "1"⟩,
     "缔约双方为使同一条约、协定生效需要履行的国内法律程序不同的，该条约、协定于缔约双方完成各自法律程序并以外交照会方式相互通知后生效。"⟩
    "第10条要求异种国内程序条约在双方分别完成国内程序并经外交部办理外交照会相互通知后生效；仅一方完成或未相互通知均未生效。"
    "条约本身对生效日期另有延迟约定的，另依条约原文确定。"
    art10EffectiveByExchangeOfNotes
    (methods := [.literal, .systematic])
    (supporting := [.related art10DomesticSteps.reading.source "第10条第2款规定国内步骤分流及外交部办理通知照会。"])
    (externalFacts := ["双方国内程序是否不同、各自程序是否完成、是否以外交照会相互通知及是否由外交部办理。"])

theorem art10_effective_iff (f : Art10Facts) :
    (art10EffectiveByExchangeOfNotes f = .established ↔
      f.partiesDomesticProceduresDiffer = .established ∧
      f.chinaCompletedApplicableStep = .established ∧
      f.otherPartyCompletedDomesticStep = .established ∧
      f.mutualDiplomaticNotesExchanged = .established ∧
      f.notesHandledByMFA = .established) ∧
    (art10EffectiveByExchangeOfNotes f = .negated ↔
      f.partiesDomesticProceduresDiffer = .negated ∨
      f.chinaCompletedApplicableStep = .negated ∨
      f.otherPartyCompletedDomesticStep = .negated ∨
      f.mutualDiplomaticNotesExchanged = .negated ∨
      f.notesHandledByMFA = .negated) := by
  constructor
  · simp only [art10EffectiveByExchangeOfNotes, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art10EffectiveByExchangeOfNotes, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第11条：加入多边条约和协定的双轨决定权与外交部长统一签署加入书 -/

/-- 第11条加入决定机关与签署人审查输入。 -/
@[legal_model] structure Art11AccessionFacts where
  isMultilateral : FactStatus
  withinArt7Para2Scope : FactStatus
  mfaReviewedAndProposed : FactStatus
  stateCouncilReviewed : FactStatus
  npcscDecidedAccession : FactStatus
  stateCouncilDecidedAccession : FactStatus
  instrumentSigner : CredentialSigner
  handledByMFA : FactStatus
  deriving DecidableEq, Repr

/-- 第11条规则：
- 属于第7条第2款范围的多边条约和重要协定：外交部（或有关部门会同外交部）审查建议 → 国务院审核提请 → 全国人大常委会决定加入；
- 不属于第7条第2款范围的多边条约和协定：外交部（或有关部门会同外交部）审查建议 → 国务院决定加入；
- 若 `withinArt7Para2Scope` 为 `.undetermined`，保持 `.undetermined`（绝不坍缩为否定）；
- **两轨的加入书均由外交部长签署**（`instrumentSigner = .foreignMinister`）且具体手续由外交部办理。 -/
@[legal_model] def art11AccessionValid (f : Art11AccessionFacts) : FactStatus :=
  let signerIsFM : FactStatus :=
    match f.instrumentSigner with
    | .foreignMinister => .established
    | _ => .negated
  let decisionTrack : FactStatus :=
    match f.withinArt7Para2Scope with
    | .established => f.stateCouncilReviewed.and f.npcscDecidedAccession
    | .negated => f.stateCouncilDecidedAccession
    | .undetermined => .undetermined
  FactStatus.all [f.isMultilateral, f.mfaReviewedAndProposed, decisionTrack, signerIsFM, f.handledByMFA]

@[legal_model] def art11Model : LegalModel (Art11AccessionFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 11, "1"⟩,
     "加入多边条约和协定，分别由全国人民代表大会常务委员会或者国务院决定。"⟩
    "第11条按是否属于第7条第2款范围在常委会与国务院之间划分加入决定权，但两项分支的加入书均由外交部长签署并由外交部办理手续，区别于第7条第4款批准书由主席签署、外交部长副署。"
    "仅限多边条约和协定的加入程序；不适用于双边条约。"
    art11AccessionValid
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 11, "2"⟩,
        "加入多边条约和协定的程序如下：（一）加入属于本法第七条第二款所列范围的多边条约和重要协定，由外交部或者国务院有关部门会同外交部审查后，提出建议，报请国务院审核；由国务院提请全国人民代表大会常务委员会作出加入的决定。加入书由外交部长签署，具体手续由外交部办理；（二）加入不属于本法第七条第二款所列范围的多边条约、协定，由外交部或者国务院有关部门会同外交部审查后，提出建议，报请国务院作出加入的决定。加入书由外交部长签署，具体手续由外交部办理。"⟩
        "第11条第2款两项规定分流程序及外交部长签署加入书。"])
    (externalFacts := ["条约是否属多边、是否落入第7条第2款范围、审查审核决定流程、加入书签署人与办理机关。"])

theorem art11_item1_requires_npcsc_and_fm_signature (f : Art11AccessionFacts)
    (hScope : f.withinArt7Para2Scope = .established) :
    (art11AccessionValid f = .established ↔
      f.isMultilateral = .established ∧
      f.mfaReviewedAndProposed = .established ∧
      f.stateCouncilReviewed = .established ∧
      f.npcscDecidedAccession = .established ∧
      f.instrumentSigner = .foreignMinister ∧
      f.handledByMFA = .established) ∧
    (art11AccessionValid f = .negated ↔
      f.isMultilateral = .negated ∨
      f.mfaReviewedAndProposed = .negated ∨
      f.stateCouncilReviewed = .negated ∨
      f.npcscDecidedAccession = .negated ∨
      f.instrumentSigner ≠ .foreignMinister ∨
      f.handledByMFA = .negated) := by
  constructor
  · unfold art11AccessionValid
    rw [hScope]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, FactStatus.and_eq_established_iff]
    cases f.instrumentSigner <;> simp [and_assoc]
  · unfold art11AccessionValid
    rw [hScope]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, fs_and_eq_negated_iff]
    cases f.instrumentSigner <;> simp [or_assoc]

theorem art11_item2_requires_state_council_and_fm_signature (f : Art11AccessionFacts)
    (hScope : f.withinArt7Para2Scope = .negated) :
    (art11AccessionValid f = .established ↔
      f.isMultilateral = .established ∧
      f.mfaReviewedAndProposed = .established ∧
      f.stateCouncilDecidedAccession = .established ∧
      f.instrumentSigner = .foreignMinister ∧
      f.handledByMFA = .established) ∧
    (art11AccessionValid f = .negated ↔
      f.isMultilateral = .negated ∨
      f.mfaReviewedAndProposed = .negated ∨
      f.stateCouncilDecidedAccession = .negated ∨
      f.instrumentSigner ≠ .foreignMinister ∨
      f.handledByMFA = .negated) := by
  constructor
  · unfold art11AccessionValid
    rw [hScope]
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    cases f.instrumentSigner <;> simp
  · unfold art11AccessionValid
    rw [hScope]
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]
    cases f.instrumentSigner <;> simp

theorem art11_unknown_scope_never_collapses_to_state_council_track (f : Art11AccessionFacts)
    (hMulti : f.isMultilateral = .established)
    (hRev : f.mfaReviewedAndProposed = .established)
    (hScope : f.withinArt7Para2Scope = .undetermined)
    (hSign : f.instrumentSigner = .foreignMinister)
    (hMFA : f.handledByMFA = .established) :
    art11AccessionValid f = .undetermined := by
  unfold art11AccessionValid
  rw [hMulti, hRev, hScope, hSign, hMFA]
  rfl

/-! ## 第13条：双边条约、协定的作准文字及单一通用文字例外 -/

/-- 第13条第1款明列的附加第三国文字的三种法定定位。 -/
@[legal_model, legal_non_action] inductive Art13ThirdLanguageRole where
  | equallyAuthenticThird
  | referenceOnlyUnofficial
  | prevailingOnDivergence
  deriving DecidableEq, Repr

@[legal_model] def art13ThirdLanguageRoles : LegalModel (List Art13ThirdLanguageRole) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 13, "1"⟩,
       "中华人民共和国同外国缔结的双边条约、协定，以中文和缔约另一方的官方文字写成，两种文本同等作准；必要时，可以附加使用缔约双方同意的一种第三国文字，作为同等作准的第三种正式文本或者作为起参考作用的非正式文本；经缔约双方同意，也可以规定对条约、协定的解释发生分歧时，以该第三种文本为准。"⟩
      "第13条第1款对附加使用的第三国文字规定三种可选法律地位：同等作准正式文本、参考用非正式文本、解释分歧时作准文本。"
      "采用上述任一第三种文本定位均须经缔约双方同意。")
    [("同等作准的第三种正式文本", .equallyAuthenticThird),
     ("起参考作用的非正式文本", .referenceOnlyUnofficial),
     ("解释发生分歧时，以该第三种文本为准", .prevailingOnDivergence)]

@[legal_model] def art13ThirdLanguageRoleMapping :
    LegalModel.EnumerationMapping art13ThirdLanguageRoles :=
  art13ThirdLanguageRoles.mapAtoms
    [("同等作准的第三种正式文本", .equallyAuthenticThird),
     ("起参考作用的非正式文本", .referenceOnlyUnofficial),
     ("解释发生分歧时，以该第三种文本为准", .prevailingOnDivergence)]

/-- 第13条作准文字合规审查输入。 -/
@[legal_model] structure Art13LanguageFacts where
  hasChineseAndOtherOfficialEquallyAuthentic : FactStatus
  usesSingleWidelyUsedIntlLanguageOnly : FactStatus
  isSpecificBusinessAgreement : FactStatus
  isTreatyWithIntlOrg : FactStatus
  agreedByPartiesOrIOCharter : FactStatus
  deriving DecidableEq, Repr

/-- 第13条规则：双边条约、协定原则上须以中文和对方官方文字写成且同等作准；
仅当属于具体业务事项协定或同国际组织缔结的条约、协定，且经双方同意或国际组织章程规定时，方可只使用国际上较通用的一种文字。 -/
@[legal_model] def art13LanguagePermitted (f : Art13LanguageFacts) : FactStatus :=
  let para2Exception :=
    FactStatus.all
      [f.usesSingleWidelyUsedIntlLanguageOnly,
       f.isSpecificBusinessAgreement.or f.isTreatyWithIntlOrg,
       f.agreedByPartiesOrIOCharter]
  f.hasChineseAndOtherOfficialEquallyAuthentic.or para2Exception

@[legal_model] def art13LanguageModel : LegalModel (Art13LanguageFacts → FactStatus) :=
  LegalModel.literal
    art13ThirdLanguageRoles.reading.source
    "第13条以中文本与缔约另一方官方文字同等作准为原则；单一国际通用文字例外严格限于具体业务事项协定或同国际组织缔结且经双方同意或章程规定。"
    "不涵盖多边条约由多边文本自身决定的作准文字安排。"
    art13LanguagePermitted
    (methods := [.literal, .systematic])
    (supporting :=
      [.related ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 13, "2"⟩,
        "某些属于具体业务事项的协定，以及同国际组织缔结的条约、协定，经缔约双方同意或者依照有关国际组织章程的规定，也可以只使用国际上较通用的一种文字。"⟩
        "第13条第2款规定单一国际通用文字的严格例外条件。"])
    (externalFacts := ["是否具备同等作准的中文和对方官方文本、是否属具体业务协定或同国际组织缔结、是否获双方同意或章程规定。"])

theorem art13_language_iff (f : Art13LanguageFacts) :
    (art13LanguagePermitted f = .established ↔
      f.hasChineseAndOtherOfficialEquallyAuthentic = .established ∨
      (f.usesSingleWidelyUsedIntlLanguageOnly = .established ∧
       (f.isSpecificBusinessAgreement = .established ∨ f.isTreatyWithIntlOrg = .established) ∧
       f.agreedByPartiesOrIOCharter = .established)) ∧
    (art13LanguagePermitted f = .negated ↔
      f.hasChineseAndOtherOfficialEquallyAuthentic = .negated ∧
      (f.usesSingleWidelyUsedIntlLanguageOnly = .negated ∨
       (f.isSpecificBusinessAgreement = .negated ∧ f.isTreatyWithIntlOrg = .negated) ∨
       f.agreedByPartiesOrIOCharter = .negated)) := by
  unfold art13LanguagePermitted
  cases f.hasChineseAndOtherOfficialEquallyAuthentic <;>
    cases f.usesSingleWidelyUsedIntlLanguageOnly <;>
    cases f.isSpecificBusinessAgreement <;>
    cases f.isTreatyWithIntlOrg <;>
    cases f.agreedByPartiesOrIOCharter <;> decide

theorem art13_single_language_barred_for_general_bilateral_treaty
    (agreed : FactStatus) :
    art13LanguagePermitted ⟨.negated, .established, .negated, .negated, agreed⟩ = .negated := by
  cases agreed <;> decide

/-! ## 第14条：条约、协定正本与核证副本保存机关（及“其他具有条约性质文件”文本缺口） -/

/-- 第14条明列的保存机关。 -/
@[legal_model, legal_non_action] inductive Art14Custodian where
  | ministryOfForeignAffairs
  | concludingDepartment
  | unspecifiedInArt14
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第14条字面未指定保存机关的情形，用于如实刻画文本缺口"]
  Art14Custodian.unspecifiedInArt14

@[legal_model] def art14Custodians : LegalModel (List Art14Custodian) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 14, "1"⟩,
       "以中华人民共和国或者中华人民共和国政府名义缔结的双边条约、协定的签字正本，以及经条约、协定的保存国或者国际组织核证无误的多边条约、协定的副本，由外交部保存；以中华人民共和国政府部门名义缔结的双边协定的签字正本，由本部门保存。"⟩
      "第14条明列外交部与本部门两类保存机关：国家/政府名义双边正本及多边核证副本由外交部保存，部门名义双边协定正本由本部门保存。"
      "第14条字面仅提“条约、协定”与“双边协定”，未明列第2条所述“其他具有条约、协定性质的文件”。")
    [("外交部", .ministryOfForeignAffairs), ("本部门", .concludingDepartment)]

@[legal_model] def art14CustodianMapping : LegalModel.EnumerationMapping art14Custodians :=
  art14Custodians.mapAtoms [("外交部", .ministryOfForeignAffairs), ("本部门", .concludingDepartment)]

/-- 第14条保存机关查询输入。 -/
@[legal_model] structure Art14CustodyCase where
  partyKind : TreatyPartyKind
  docCategory : TreatyDocCategory
  concludingName : ConcludingName
  deriving DecidableEq, Repr

/-- 第14条按字面原文确定保存机关。对第2条涵盖但第14条字面未列明之“其他具有条约、协定性质的文件”，
以及非第4条法定名义情形，如实返回 `unspecifiedInArt14`（反隐藏冲突铁律）。 -/
@[legal_model] def art14CustodianOf (c : Art14CustodyCase) : Art14Custodian :=
  match c.docCategory, c.partyKind, c.concludingName with
  | .otherTreatyNatureDoc, _, _ => .unspecifiedInArt14
  | _, .bilateral, .prc => .ministryOfForeignAffairs
  | _, .bilateral, .prcGovernment => .ministryOfForeignAffairs
  | .agreement, .bilateral, .prcGovernmentDepartment => .concludingDepartment
  | .treaty, .bilateral, .prcGovernmentDepartment => .unspecifiedInArt14
  | _, .multilateral, .prc => .ministryOfForeignAffairs
  | _, .multilateral, .prcGovernment => .ministryOfForeignAffairs
  | _, .multilateral, .prcGovernmentDepartment => .ministryOfForeignAffairs
  | _, _, .otherName => .unspecifiedInArt14

@[legal_model] def art14CustodyModel : LegalModel (Art14CustodyCase → Art14Custodian) :=
  art14Custodians.withExpected art14CustodianOf
    "第14条将国家/政府双边正本及多边条约协定核证副本归外交部保存，将部门名义双边协定正本归本部门保存；未就第2条“其他具有条约、协定性质的文件”指定保存机关。"
    "实务中可能由外交部条法司或部门档案制度补充，此处如实反映1990年法律原文。"

/-- 反隐藏冲突定理：第2条明确纳入调整范围的“其他具有条约、协定性质的文件”在1990年《缔结条约程序法》
第14条文本内无指定保存机关（不据此推断全法域缺乏档案保管实务规定，留交法学复核）。 -/
theorem art14_omits_other_treaty_nature_custodian (p : TreatyPartyKind) (n : ConcludingName) :
    art2InScope ⟨p, .otherTreatyNatureDoc, .established⟩ = .established ∧
    art14CustodianOf ⟨p, .otherTreatyNatureDoc, n⟩ = .unspecifiedInArt14 := by
  exact ⟨rfl, rfl⟩

theorem art14_custodian_full_characterization (c : Art14CustodyCase) :
    (art14CustodianOf c = .concludingDepartment ↔
      c.docCategory = .agreement ∧ c.partyKind = .bilateral ∧ c.concludingName = .prcGovernmentDepartment) ∧
    (art14CustodianOf c = .ministryOfForeignAffairs ↔
      c.docCategory ≠ .otherTreatyNatureDoc ∧
      ((c.partyKind = .bilateral ∧ (c.concludingName = .prc ∨ c.concludingName = .prcGovernment)) ∨
       (c.partyKind = .multilateral ∧ c.concludingName ≠ .otherName))) := by
  cases c with
  | mk p d n =>
    cases p <;> cases d <;> cases n <;> decide

/-! ## 第15条至第18条：公报公布、条约集编入、国际登记与同国际组织缔约 -/

/-- 第15条公布渠道。 -/
@[legal_model, legal_non_action] inductive Art15PublicationChannel where
  | npcscGazette
  | stateCouncilPrescribedRules
  deriving DecidableEq, Repr

@[legal_model] def art15PublicationChannels : LegalModel (List Art15PublicationChannel) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 15, "1"⟩,
       "经全国人民代表大会常务委员会决定批准或者加入的条约和重要协定，由全国人民代表大会常务委员会公报公布。其他条约、协定的公布办法由国务院规定。"⟩
      "第15条将经全国人大常委会决定批准或者加入的条约和重要协定指定由常委会公报公布，其余条约、协定由国务院规定公布办法。"
      "注意：虽第11条第2款第1项常委会决定加入的加入书由外交部长签署而非国家主席签署，但第15条仍将其与批准条约一并纳入常委会公报公布范围。")
    [("全国人民代表大会常务委员会公报", .npcscGazette),
     ("由国务院规定", .stateCouncilPrescribedRules)]

@[legal_model] def art15PublicationChannelMapping :
    LegalModel.EnumerationMapping art15PublicationChannels :=
  art15PublicationChannels.mapAtoms
    [("全国人民代表大会常务委员会公报", .npcscGazette),
     ("由国务院规定", .stateCouncilPrescribedRules)]

/-- 第15条公布渠道审查输入。 -/
@[legal_model] structure Art15Facts where
  npcscDecidedRatificationOrAccession : FactStatus
  deriving DecidableEq, Repr

/-- 第15条判定：确认是否须登载于全国人大常委会公报（与是否适用国务院规定公布办法互斥）。 -/
@[legal_model] def art15MustUseNPCSCGazette (f : Art15Facts) : FactStatus :=
  f.npcscDecidedRatificationOrAccession

@[legal_model] def art15Model : LegalModel (Art15Facts → FactStatus) :=
  art15PublicationChannels.withExpected art15MustUseNPCSCGazette
    "仅经全国人大常委会决定批准或者加入的条约和重要协定由常委会公报公布；未核定时保持未决。"
    "其余条约、协定公布办法由国务院另行规定。"

theorem art15_gazette_iff (f : Art15Facts) :
    art15MustUseNPCSCGazette f = f.npcscDecidedRatificationOrAccession :=
  rfl

/-- 第16条编入《中华人民共和国条约集》审查输入。 -/
@[legal_model] structure Art16CompilationFacts where
  treatyConcludedByPRC : FactStatus
  compilingOrgan : Art3TreatyOrgan
  deriving DecidableEq, Repr

/-- 第16条：中华人民共和国缔结的条约和协定由外交部编入《中华人民共和国条约集》。 -/
@[legal_model] def art16CompilationAuthorized (f : Art16CompilationFacts) : FactStatus :=
  let isMFA : FactStatus :=
    match f.compilingOrgan with
    | .ministryOfForeignAffairs => .established
    | _ => .negated
  f.treatyConcludedByPRC.and isMFA

@[legal_model] def art16Model : LegalModel (Art16CompilationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 16, "1"⟩,
     "中华人民共和国缔结的条约和协定由外交部编入《中华人民共和国条约集》。"⟩
    "第16条将编入《中华人民共和国条约集》的法定职责专属赋予外交部。"
    "不判断具体编纂周期或涉密条约的公开边界。"
    art16CompilationAuthorized
    (externalFacts := ["文书是否属中华人民共和国缔结的条约和协定、编纂机关是否为外交部。"])

theorem art16_compilation_exclusive_to_mfa (f : Art16CompilationFacts) :
    (art16CompilationAuthorized f = .established ↔
      f.treatyConcludedByPRC = .established ∧ f.compilingOrgan = .ministryOfForeignAffairs) ∧
    (art16CompilationAuthorized f = .negated ↔
      f.treatyConcludedByPRC = .negated ∨ f.compilingOrgan ≠ .ministryOfForeignAffairs) := by
  cases f with
  | mk c org =>
    cases c <;> cases org <;> decide

/-- 第17条国际登记受领机构类型。 -/
@[legal_model, legal_non_action] inductive Art17RegistryTarget where
  | unSecretariat
  | otherIntlOrg
  deriving DecidableEq, Repr

@[legal_model] def art17RegistryTargets : LegalModel (List Art17RegistryTarget) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 17, "1"⟩,
       "中华人民共和国缔结的条约和协定由外交部按照联合国宪章的有关规定向联合国秘书处登记。"⟩
      "第17条区分向联合国秘书处登记（专属外交部）与向其他国际组织登记（外交部或者国务院有关部门）。"
      "两款均须遵循《联合国宪章》或有关国际组织章程规定。"
      (supporting :=
        [.related ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 17, "2"⟩,
          "中华人民共和国缔结的条约和协定需要向其他国际组织登记的，由外交部或者国务院有关部门按照各该国际组织章程的规定办理。"⟩
          "第17条第2款规定向其他国际组织登记的主体与章程依据。"]))
    [("联合国秘书处", .unSecretariat), ("其他国际组织", .otherIntlOrg)]

@[legal_model] def art17RegistryTargetMapping :
    LegalModel.EnumerationMapping art17RegistryTargets :=
  art17RegistryTargets.mapAtoms [("联合国秘书处", .unSecretariat), ("其他国际组织", .otherIntlOrg)]

/-- 第17条办理国际登记机关类别。 -/
@[legal_model, legal_non_action] inductive Art17RegisteringBody where
  | ministryOfForeignAffairs
  | relevantStateCouncilDepartment
  | otherBody
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第17条未授权办理国际登记的其他主体，用于检验越权边界"]
  Art17RegisteringBody.otherBody

@[legal_model] def art17RegisteringBodies : LegalModel (List Art17RegisteringBody) :=
  LegalModel.ofAtoms
    (Reading.literal
      art17RegistryTargets.reading.source
      "第17条明列外交部与国务院有关部门两类登记办理主体，其中向联合国秘书处登记专属外交部。"
      "国务院有关部门仅在向其他国际组织登记时具办理资格。"
      (supporting := art17RegistryTargets.reading.supporting))
    [("外交部", .ministryOfForeignAffairs), ("国务院有关部门", .relevantStateCouncilDepartment)]

@[legal_model] def art17RegisteringBodyMapping :
    LegalModel.EnumerationMapping art17RegisteringBodies :=
  art17RegisteringBodies.mapAtoms
    [("外交部", .ministryOfForeignAffairs), ("国务院有关部门", .relevantStateCouncilDepartment)]

/-- 第17条国际登记审查输入。 -/
@[legal_model] structure Art17Facts where
  target : Art17RegistryTarget
  body : Art17RegisteringBody
  perCharterRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17RegistrationAuthorized (f : Art17Facts) : FactStatus :=
  match f.target, f.body with
  | .unSecretariat, .ministryOfForeignAffairs => f.perCharterRules
  | .otherIntlOrg, .ministryOfForeignAffairs => f.perCharterRules
  | .otherIntlOrg, .relevantStateCouncilDepartment => f.perCharterRules
  | _, _ => .negated

@[legal_model] def art17Model : LegalModel (Art17Facts → FactStatus) :=
  art17RegistryTargets.withExpected art17RegistrationAuthorized
    "向联合国秘书处登记专属外交部按联合国宪章办理；向其他国际组织登记由外交部或国务院有关部门按该组织章程办理。"
    "国务院有关部门不得越过外交部直接向联合国秘书处办理本条第1款登记。"

theorem art17_registration_full_characterization (f : Art17Facts) :
    (art17RegistrationAuthorized f = .established ↔
      f.perCharterRules = .established ∧
      ((f.target = .unSecretariat ∧ f.body = .ministryOfForeignAffairs) ∨
       (f.target = .otherIntlOrg ∧
        (f.body = .ministryOfForeignAffairs ∨ f.body = .relevantStateCouncilDepartment)))) ∧
    (art17RegistrationAuthorized f = .negated ↔
      f.perCharterRules = .negated ∨
      f.body = .otherBody ∨
      (f.target = .unSecretariat ∧ f.body = .relevantStateCouncilDepartment)) := by
  cases f with
  | mk tgt b ch =>
    cases tgt <;> cases b <;> cases ch <;> decide

theorem art17_un_registration_exclusive_to_mfa (b : Art17RegisteringBody) (ch : FactStatus) :
    (art17RegistrationAuthorized ⟨.unSecretariat, b, ch⟩ = .established ↔
      b = .ministryOfForeignAffairs ∧ ch = .established) ∧
    (art17RegistrationAuthorized ⟨.unSecretariat, b, ch⟩ = .negated ↔
      b ≠ .ministryOfForeignAffairs ∨ ch = .negated) := by
  cases b <;> cases ch <;> decide

/-- 第18条同国际组织缔约的双重依据审查输入。 -/
@[legal_model] structure Art18IOFacts where
  concludedWithIntlOrg : FactStatus
  compliesWithThisLaw : FactStatus
  compliesWithIOCharter : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18IOTreatyCompliant (f : Art18IOFacts) : FactStatus :=
  FactStatus.all [f.concludedWithIntlOrg, f.compliesWithThisLaw, f.compliesWithIOCharter]

@[legal_model] def art18Model : LegalModel (Art18IOFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 18, "1"⟩,
     "中华人民共和国同国际组织缔结条约和协定的程序，依照本法及有关国际组织章程的规定办理。"⟩
    "第18条要求同国际组织缔结条约和协定须同时符合本法与有关国际组织章程规定。"
    "当本法与特定国际组织章程存在程序冲突时，须结合具体章程与条约法原则另行个案判断。"
    art18IOTreatyCompliant
    (externalFacts := ["缔约对方是否为国际组织、程序是否同时符合本法及该组织章程。"])

theorem art18_io_treaty_iff (f : Art18IOFacts) :
    (art18IOTreatyCompliant f = .established ↔
      f.concludedWithIntlOrg = .established ∧
      f.compliesWithThisLaw = .established ∧
      f.compliesWithIOCharter = .established) ∧
    (art18IOTreatyCompliant f = .negated ↔
      f.concludedWithIntlOrg = .negated ∨
      f.compliesWithThisLaw = .negated ∨
      f.compliesWithIOCharter = .negated) := by
  constructor
  · simp only [art18IOTreatyCompliant, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art18IOTreatyCompliant, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-! ## 第19条：修改、废除或者退出比照缔结程序（及第12条接受路径传导不对称） -/

/-- 第19条明列的三类条约后续变更与终止动作。 -/
@[legal_model, legal_action] inductive Art19ChangeAction where
  | modification
  | abrogation
  | withdrawal
  deriving DecidableEq, Repr

@[legal_model] def art19ChangeActions : LegalModel (List Art19ChangeAction) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 19, "1"⟩,
       "中华人民共和国缔结的条约和协定的修改、废除或者退出的程序，比照各该条约、协定的缔结的程序办理。"⟩
      "第19条明列修改、废除与退出三类程序动作，一律比照各该条约、协定的缔结程序办理。"
      "“比照办理”使原缔结路径的机关分工直接传导至后续修改、废除或退出。")
    [("修改", .modification), ("废除", .abrogation), ("退出", .withdrawal)]

@[legal_model] def art19ChangeActionMapping :
    LegalModel.EnumerationMapping art19ChangeActions :=
  art19ChangeActions.mapAtoms
    [("修改", .modification), ("废除", .abrogation), ("退出", .withdrawal)]

@[legal_model] def art19ChangeActionConcepts :
    LegalModel (Art19ChangeAction → List Shared.ActionVocabulary.Action) :=
  art19ChangeActions.withExpected
    (fun
      | .modification => [.amend]
      | .abrogation => [.abrogate]
      | .withdrawal => [.revoke])
    "将第19条修改、废除、退出映射至共享动作概念。"
    "具体比照决定机关由 art19MirroredAuthority 判定。"

/-- 条约原缔结路径（衔接第7、8、9、11、12条）。 -/
@[legal_auxiliary "用于刻画第19条“比照各该条约、协定的缔结的程序办理”所映射的原缔结轨道，非第19条独立明列枚举"]
inductive TreatyEntryTrack where
  | art7RatificationNPCSC
  | art8ApprovalStateCouncil
  | art9FilingOrRegistration
  | art11Item1AccessionNPCSC
  | art11Item2AccessionStateCouncil
  | art12AcceptanceStateCouncil
  deriving DecidableEq, Repr

/-- 第19条比照结果所对应的国内最终决定/办理主体类别。 -/
@[legal_auxiliary "表示第19条比照原缔结程序映射出的国内主导机关类别"]
inductive Art19MirroredAuthority where
  | npcStandingCommitteeAndPresident
  | npcStandingCommitteeDecision
  | stateCouncilDecision
  | deptOrStateCouncilFiling
  deriving DecidableEq, Repr

/-- 第19条比照映射函数：按原缔结路径映射后续修改、废除或退出的国内主导机关。 -/
@[legal_model] def art19MirroredAuthority (act : Art19ChangeAction) (track : TreatyEntryTrack) :
    Art19MirroredAuthority :=
  let _ := act
  match track with
  | .art7RatificationNPCSC => .npcStandingCommitteeAndPresident
  | .art11Item1AccessionNPCSC => .npcStandingCommitteeDecision
  | .art8ApprovalStateCouncil | .art11Item2AccessionStateCouncil | .art12AcceptanceStateCouncil =>
      .stateCouncilDecision
  | .art9FilingOrRegistration => .deptOrStateCouncilFiling

@[legal_model] def art19Model :
    LegalModel (Art19ChangeAction → TreatyEntryTrack → Art19MirroredAuthority) :=
  art19ChangeActions.withExpected art19MirroredAuthority
    "第19条对修改、废除或者退出统一适用比照原缔结程序原则；因此经第12条国务院接受方式缔结的多边重要条约，其后续修改、废除或退出在字面上亦归入国务院决定路径，而与第7条批准或第11条第2款第1项加入的全国人大常委会路径分歧。"
    "该传导不对称由第12条未区分第7条第2款重要条约与第19条比照原则共同产生，待法学专家复核定性。"

/-- 传导不对称定理：在1990年《缔结条约程序法》本法文本内，同一第7条第2款重要多边条约若经第12条
国务院接受缔结，则依第19条比照程序其修改、废除或退出绕开全国人大常委会，与经第7条批准或第11条第2款第1项
加入的退出路径相反（不预断具体条约实务做法，留交法学复核）。 -/
theorem art19_art12_acceptance_exit_bypasses_npcsc (act : Art19ChangeAction) :
    art19MirroredAuthority act .art7RatificationNPCSC = .npcStandingCommitteeAndPresident ∧
    art19MirroredAuthority act .art11Item1AccessionNPCSC = .npcStandingCommitteeDecision ∧
    art19MirroredAuthority act .art12AcceptanceStateCouncil = .stateCouncilDecision ∧
    art19MirroredAuthority act .art8ApprovalStateCouncil = .stateCouncilDecision ∧
    art19MirroredAuthority act .art11Item2AccessionStateCouncil = .stateCouncilDecision ∧
    art19MirroredAuthority act .art9FilingOrRegistration = .deptOrStateCouncilFiling ∧
    art19MirroredAuthority act .art12AcceptanceStateCouncil ≠
      art19MirroredAuthority act .art11Item1AccessionNPCSC := by
  cases act <;> decide

/-! ## 第20条与第21条：国务院实施条例授权与施行日期精确公历边界 -/

/-- 第20条实施条例制定审查输入。 -/
@[legal_model] structure Art20ImplRegFacts where
  organ : Art3TreatyOrgan
  basedOnThisLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第20条：国务院可以根据本法制定实施条例。 -/
@[legal_model] def art20ImplRegAuthorized (f : Art20ImplRegFacts) : FactStatus :=
  let isSC : FactStatus :=
    match f.organ with
    | .stateCouncil => .established
    | _ => .negated
  isSC.and f.basedOnThisLaw

@[legal_model] def art20Model : LegalModel (Art20ImplRegFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 20, "1"⟩,
     "国务院可以根据本法制定实施条例。"⟩
    "第20条将制定本法实施条例的裁量授权专属赋予国务院，且须以本法为依据。"
    "“可以”表示授权性规范，不构成强制制定行政法规的法定时限义务。"
    art20ImplRegAuthorized
    (externalFacts := ["制定主体是否为国务院、规范内容是否根据本法制定。"])

theorem art20_impl_reg_iff (f : Art20ImplRegFacts) :
    (art20ImplRegAuthorized f = .established ↔
      f.organ = .stateCouncil ∧ f.basedOnThisLaw = .established) ∧
    (art20ImplRegAuthorized f = .negated ↔
      f.organ ≠ .stateCouncil ∨ f.basedOnThisLaw = .negated) := by
  cases f with
  | mk org b =>
    cases org <;> cases b <;> decide

/-- 第21条规定的本法公布兼施行日期（1990年12月28日）。 -/
@[legal_model] def treatyLawEffectiveYmd : Ymd :=
  ⟨1990, 12, 28⟩

/-- 第21条施行时间边界判定（基于 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历）：
非法公历日期失败关闭返回 `.undetermined`；早于 `1990-12-28` 返回 `.negated`；
自 `1990-12-28`（含当日）起返回 `.established`。 -/
@[legal_model] def art21InForceOn (queryDate : Ymd) : FactStatus :=
  if !queryDate.valid then .undetermined
  else FactStatus.ofBool (treatyLawEffectiveYmd.le queryDate)

@[legal_model] def art21Model : LegalModel (Ymd → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 21, "1"⟩,
     "本法自公布之日起施行。"⟩
    "本法于1990年12月28日通过并同日公布，自公布之日起即行生效（零施行缓冲期）；非法日期保持未决。"
    "仅刻画本法施行起算日期，不推定对1990年12月28日前已缔结条约的溯及力。"
    art21InForceOn
    (assumptions := ["公布日期核对为1990年12月28日（中华人民共和国主席令第三十七号）。"])
    (externalFacts := ["待审查缔约程序发生的实际公历日期。"])

theorem art21_in_force_full_characterization (d : Ymd) :
    (art21InForceOn d = .established ↔ d.valid = true ∧ treatyLawEffectiveYmd.le d = true) ∧
    (art21InForceOn d = .negated ↔ d.valid = true ∧ treatyLawEffectiveYmd.le d = false) ∧
    (art21InForceOn d = .undetermined ↔ d.valid = false) := by
  unfold art21InForceOn
  cases d.valid <;> cases treatyLawEffectiveYmd.le d <;> decide

theorem art21_effective_boundary :
    art21InForceOn ⟨1990, 12, 27⟩ = .negated ∧
    art21InForceOn ⟨1990, 12, 28⟩ = .established ∧
    art21InForceOn ⟨1990, 2, 29⟩ = .undetermined := by
  decide

/-! ## 匿名边界与反例回归 -/

example :
    art6CredentialValid ⟨.prcGovernmentDepartment, .fullPowers, .departmentHead, .established, .established⟩ = .negated ∧
    art6CredentialValid ⟨.prcGovernmentDepartment, .fullPowers, .foreignMinister, .established, .established⟩ = .established ∧
    art6CredentialValid ⟨.prcGovernmentDepartment, .authorizationCertificate, .departmentHead, .established, .negated⟩ = .established ∧
    art6CredentialValid ⟨.prcGovernmentDepartment, .authorizationCertificate, .departmentHead, .established, .undetermined⟩ = .undetermined := by
  decide

example :
    art6ExemptFromFullPowers ⟨.premier, .sign, .established⟩ = .established ∧
    art6ExemptFromFullPowers ⟨.embassyHeadForHostStateTreaty, .sign, .established⟩ = .negated ∧
    art6ExemptFromFullPowers ⟨.delegateInIntlConferenceOrOrg, .negotiate, .negated⟩ = .established ∧
    art6ExemptFromFullPowers ⟨.delegateInIntlConferenceOrOrg, .sign, .negated⟩ = .negated := by
  decide

example :
    art11AccessionValid ⟨.established, .negated, .established, .negated, .negated, .established, .foreignMinister, .established⟩ = .established ∧
    art11AccessionValid ⟨.established, .established, .established, .established, .established, .negated, .premier, .established⟩ = .negated := by
  decide

end CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.TreatyProcedureFull
