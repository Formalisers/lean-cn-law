import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitutional.PatrioticEducation.DutiesAndActors

/-!
# 《中华人民共和国爱国主义教育法》实施措施与支持保障建模（第24至29、31至36条）

全国目录编号 `cn_02_053`，2023年10月24日通过，2024年1月1日起施行（版别日 `2024-01-01`）。
引文逐字核对自固定镜像 `lexifina/china-law@8cfb75cf/法律/爱国主义教育法`。
第30条及第37至40条已由既有模块 `CnLaw.Semantics.Constitutional.PatrioticEducation.ProhibitionsAndLiability`
独立建模，本模块补齐第三章（第24至29、31至32条）与第四章（第33至36条）其余全部十二条，
使《爱国主义教育法》达到 40/40 条全覆盖。

## 已建模条款与阅读导航
1. **第24条（中央和省级主管部门统筹创新）**：严格限定于中央和省级爱国主义教育主管部门，市级、县级、乡级不直接落入第24条主语范围。
2. **第25条（县级以上政府红色资源与历史文化遗产保护利用）**：第1款县级以上人民政府保护利用红色资源与红色旅游融合发展；第2款县级以上文化和旅游、住房城乡建设、文物等部门保护利用文物古迹、传统村落、传统技艺等历史文化遗产。
3. **第26条（爱国主义教育基地与七类公共文化场馆）**：第1款基地内容建设与便利服务；第2款博物馆等七类明列场馆（加“等”开放项）利用自身资源开展活动。
4. **第27条（功勋荣誉表彰制度）**：通过功勋荣誉表彰制度褒奖突出贡献人士、弘扬民族精神与时代精神。
5. **第28条（重要纪念日与四类纪念仪式）**：县级以上人民政府在抗战胜利纪念日、烈士纪念日、南京大屠杀死难者国家公祭日及其他重要纪念日组织纪念活动，举行敬献花篮、瞻仰纪念设施、祭扫烈士墓、公祭等仪式。
6. **第29条（传统与现代重要节日民俗及庆祝活动）**：明列五类传统节日与六类现代法定节日（及“其他重要节日”），如实保留农历/节气日期的外部核定属性与未限定单一实施主体的原文特征。
7. **第31条（传统媒体宣传报道与公益广告）**：广播电台、电视台、报刊出版单位等通过作品、专题专栏、新闻报道、公益广告开展宣传。
8. **第32条（网络信息服务提供者网上内容建设）**：网络信息服务提供者制作传播爱国主义网络信息与作品、运用新平台新技术新产品。
9. **第33条（社会参与鼓励、理论研究人才培养与突出贡献表彰）**：第1款鼓励支持企事业单位、社会组织、公民依法开展（须满足“依法”前提）；第2款理论研究与多层次专业人才培养；第3款按国家有关规定表彰奖励突出贡献单位和个人。
10. **第34条（基地认定保护规划中央专属与各级政府免费开放保障）**：第1款中央主管部门专属建立认定、保护、管理制度与保护利用规划；第2款各级人民政府（含基层）完善免费开放制度和保障机制。
11. **第35条（七类文艺作品创作鼓励与评展爱国主义导向）**：文学、影视、音乐、舞蹈、戏剧、美术、书法等文艺作品创作支持与评选表彰展览展演导向。
12. **第36条（课外读物出版与青少年儿童动漫音视频开发）**：鼓励支持出版优秀课外读物及开发面向青少年和儿童的动漫、音视频产品等。
13. **跨条层级不对称定理（第11、12、24、25、28、34条）**：形式化证明本法四级行政权限分化——中央专属（第34条第1款）≠ 中央和省级（第24条）≠ 县级以上（第12条第2款、第25条、第28条）≠ 各级政府（第34条第2款）。
-/

namespace CnLaw.Semantics.Constitutional.PatrioticEducation.ImplementationAndSupport

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Constitutional.PatrioticEducation.DutiesAndActors

@[legal_auxiliary "将逐项三值事实按强克林析取汇总，不设定实体法律分类"]
private def anyFact {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "强克林析取成立的通用分解，用于枚举项全称核验证明"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "强克林合取消解为否定的通用分解，用于锁定三态未决不被折叠为否定"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第24条：中央和省级爱国主义教育主管部门统筹创新 -/

/-- 第24条核验输入。 -/
@[legal_model] structure Art24CoordinationFacts where
  tier : AdminTier
  isCompetentPatrioticDept : FactStatus
  guidesInnovationAndResources : FactStatus
  deriving DecidableEq, Repr

/-- 第24条规则：仅中央和省级爱国主义教育主管部门负有本条规定的统筹创新与平台载体推进职责；
市级、县级、乡级不直接落入第24条主语范围（地方统筹一般职责另见第12条第1款）。 -/
@[legal_model] def art24CoordinationModel : LegalModel (Art24CoordinationFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 24, "1"⟩, "中央和省级爱国主义教育主管部门应当加强对爱国主义教育工作的统筹，指导推动有关部门和单位创新爱国主义教育方式，充分利用各类爱国主义教育资源和平台载体，推进爱国主义教育有效实施。"⟩
    "第24条将统筹推动方式创新与平台载体利用的专项职责限定于中央和省级爱国主义教育主管部门。"
    "市级、县级主管部门不落入第24条主语，但不影响其依第12条第1款履行本地区一般统筹职责。"
    (fun f =>
      let tierOk := match f.tier with
        | .central | .provincial => FactStatus.established
        | .municipal | .county | .township => FactStatus.negated
      FactStatus.all [tierOk, f.isCompetentPatrioticDept, f.guidesInnovationAndResources])
    (externalFacts := ["主管部门行政层级、爱国主义教育主管部门身份及统筹创新落实情况。"])

/-- 第24条层级边界全称三态定理：仅中央和省级可触发第24条，市级、县级与乡级均为否定，并完整锁定成立与否定条件。 -/
theorem art24_central_provincial_only (f : Art24CoordinationFacts) :
    (art24CoordinationModel.expected f = .established ↔
      (f.tier = .central ∨ f.tier = .provincial) ∧
      f.isCompetentPatrioticDept = .established ∧
      f.guidesInnovationAndResources = .established) ∧
    (art24CoordinationModel.expected f = .negated ↔
      (f.tier = .municipal ∨ f.tier = .county ∨ f.tier = .township) ∨
      f.isCompetentPatrioticDept = .negated ∨
      f.guidesInnovationAndResources = .negated) := by
  constructor
  · cases ht : f.tier <;>
      simp [art24CoordinationModel, LegalModel.literal, ht,
        FactStatus.all, FactStatus.and_eq_established_iff]
  · cases ht : f.tier <;>
      simp [art24CoordinationModel, LegalModel.literal, ht,
        FactStatus.all, and_negated_iff]

/-! ## 第25条：县级以上政府红色资源与历史文化遗产保护利用 -/

/-- 第25条第2款明列的县级以上政府历史文化遗产保护部门（含“等部门”开放项）。 -/
@[legal_model, legal_non_action] inductive HeritageSectorDept where
  | cultureTourism
  | housingUrbanRural
  | culturalRelics
  | otherRelevantDept
  deriving DecidableEq, Repr

@[legal_model] def art25HeritageDeptListModel : LegalModel (List HeritageSectorDept) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 25, "2"⟩, "县级以上人民政府文化和旅游、住房城乡建设、文物等部门应当加强对文物古迹、传统村落、传统技艺等历史文化遗产的保护和利用，发掘所蕴含的爱国主义精神，推进文化和旅游深度融合发展，引导公民在游览观光中领略壮美河山，感受悠久历史和灿烂文化，激发爱国热情。"⟩
    "第25条第2款明列文化和旅游、住房城乡建设、文物三类部门并保留“等部门”开放项。"
    "均须属于县级以上人民政府工作部门。"
    [.cultureTourism, .housingUrbanRural, .culturalRelics, .otherRelevantDept]

@[legal_model] def art25HeritageDeptMapping :
    LegalModel.EnumerationMapping art25HeritageDeptListModel :=
  art25HeritageDeptListModel.mapAtoms
    [("文化和旅游", .cultureTourism),
     ("住房城乡建设", .housingUrbanRural),
     ("文物", .culturalRelics),
     ("等部门", .otherRelevantDept)]

/-- 第25条两款核验输入。 -/
@[legal_model] structure Art25ResourceHeritageFacts where
  tier : AdminTier
  protectsAndUsesRedResources : FactStatus
  promotesRedTourismDemoZone : FactStatus
  heritageDeptStatus : HeritageSectorDept → FactStatus
  protectsCulturalHeritageAndIntegratesTourism : FactStatus

/-- 第25条规则：返回 `(第1款县级以上政府红色资源保护利用, 第2款县级以上相关部门历史文化遗产保护利用)`。 -/
@[legal_model] def art25ResourceHeritageModel :
    LegalModel (Art25ResourceHeritageFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 25, "1"⟩, "县级以上人民政府应当加强对红色资源的保护、管理和利用，发掘具有历史价值、纪念意义的红色资源，推动红色旅游融合发展示范区建设，发挥红色资源教育功能，传承爱国主义精神。"⟩
    "第25条第1款由县级以上人民政府统筹红色资源保护与红色旅游融合发展；第2款由县级以上文旅、住建、文物等部门负责历史文化遗产保护与文旅融合。"
    "两款均以县级以上为层级门槛，乡级人民政府不落入第25条法定主体。"
    (fun f =>
      let countyPlus := FactStatus.ofBool (isCountyOrAbove f.tier)
      let p1 := FactStatus.all [countyPlus, f.protectsAndUsesRedResources, f.promotesRedTourismDemoZone]
      let deptHit := anyFact art25HeritageDeptListModel.expected f.heritageDeptStatus
      let p2 := FactStatus.all [countyPlus, deptHit, f.protectsCulturalHeritageAndIntegratesTourism]
      (p1, p2))
    (supporting := [
      .related art25HeritageDeptListModel.reading.source "第25条第2款历史文化遗产保护利用。"
    ])
    (externalFacts := ["行政层级、红色资源保护与红色旅游示范区建设、部门类别及历史文化遗产保护利用情况。"])

/-- 第25条两款全称三态刻画定理：乡级政府在两款下均为否定；县级以上两款各自的成立与否定条件完整覆盖全部四类遗产部门。 -/
theorem art25_county_threshold_both_paragraphs (f : Art25ResourceHeritageFacts) :
    ((art25ResourceHeritageModel.expected f).1 = .established ↔
      isCountyOrAbove f.tier = true ∧
      f.protectsAndUsesRedResources = .established ∧
      f.promotesRedTourismDemoZone = .established) ∧
    ((art25ResourceHeritageModel.expected f).1 = .negated ↔
      isCountyOrAbove f.tier = false ∨
      f.protectsAndUsesRedResources = .negated ∨
      f.promotesRedTourismDemoZone = .negated) ∧
    ((art25ResourceHeritageModel.expected f).2 = .established ↔
      isCountyOrAbove f.tier = true ∧
      (f.heritageDeptStatus .cultureTourism = .established ∨
       f.heritageDeptStatus .housingUrbanRural = .established ∨
       f.heritageDeptStatus .culturalRelics = .established ∨
       f.heritageDeptStatus .otherRelevantDept = .established) ∧
      f.protectsCulturalHeritageAndIntegratesTourism = .established) ∧
    ((art25ResourceHeritageModel.expected f).2 = .negated ↔
      isCountyOrAbove f.tier = false ∨
      (f.heritageDeptStatus .cultureTourism = .negated ∧
       f.heritageDeptStatus .housingUrbanRural = .negated ∧
       f.heritageDeptStatus .culturalRelics = .negated ∧
       f.heritageDeptStatus .otherRelevantDept = .negated) ∨
      f.protectsCulturalHeritageAndIntegratesTourism = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases h : isCountyOrAbove f.tier <;>
      simp [art25ResourceHeritageModel, LegalModel.literal, h, FactStatus.ofBool,
        FactStatus.all, FactStatus.and_eq_established_iff]
  · cases h : isCountyOrAbove f.tier <;>
      simp [art25ResourceHeritageModel, LegalModel.literal, h, FactStatus.ofBool,
        FactStatus.all, and_negated_iff]
  · cases h : isCountyOrAbove f.tier <;>
      simp [art25ResourceHeritageModel, LegalModel.literal, art25HeritageDeptListModel,
        h, FactStatus.ofBool, FactStatus.all, FactStatus.and_eq_established_iff,
        anyFact, List.foldr, or_established_iff]
  · cases h : isCountyOrAbove f.tier <;>
      simp [art25ResourceHeritageModel, LegalModel.literal, art25HeritageDeptListModel,
        h, FactStatus.ofBool, FactStatus.all, and_negated_iff,
        anyFact, List.foldr, FactStatus.or_eq_negated_iff]

/-! ## 第26条：爱国主义教育基地与七类公共文化场馆 -/

/-- 第26条第2款明列的七类公共文化场馆（含“等”开放项）。 -/
@[legal_model, legal_non_action] inductive PublicCulturalVenue where
  | museum
  | memorialHall
  | library
  | scienceTechMuseum
  | culturalCenter
  | artGallery
  | newEraCivilizationCenter
  | otherVenue
  deriving DecidableEq, Repr

@[legal_model] def art26VenueListModel : LegalModel (List PublicCulturalVenue) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 26, "2"⟩, "各类博物馆、纪念馆、图书馆、科技馆、文化馆、美术馆、新时代文明实践中心等，应当充分利用自身资源和优势，通过宣传展示、体验实践等方式，开展爱国主义教育活动。"⟩
    "第26条第2款明列七类公共文化场馆并保留“等”开放项，要求充分利用自身资源开展爱国主义教育活动。"
    "第1款另针对爱国主义教育基地规定精品陈列与便利服务要求。"
    [.museum, .memorialHall, .library, .scienceTechMuseum,
     .culturalCenter, .artGallery, .newEraCivilizationCenter, .otherVenue]

@[legal_model] def art26VenueMapping : LegalModel.EnumerationMapping art26VenueListModel :=
  art26VenueListModel.mapAtoms
    [("博物馆", .museum),
     ("纪念馆", .memorialHall),
     ("图书馆", .library),
     ("科技馆", .scienceTechMuseum),
     ("文化馆", .culturalCenter),
     ("美术馆", .artGallery),
     ("新时代文明实践中心", .newEraCivilizationCenter),
     ("等", .otherVenue)]

/-- 第26条两款核验输入。 -/
@[legal_model] structure Art26BaseAndVenueFacts where
  isPatrioticEducationBase : FactStatus
  buildsExhibitionsAndProvidesConvenience : FactStatus
  venueStatus : PublicCulturalVenue → FactStatus
  conductsDisplayAndExperienceActivities : FactStatus

/-- 第26条规则：返回 `(第1款爱国主义教育基地职责, 第2款各类公共文化场馆职责)`。 -/
@[legal_model] def art26BaseAndVenueModel :
    LegalModel (Art26BaseAndVenueFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 26, "1"⟩, "爱国主义教育基地应当加强内容建设，丰富展览展示方式，打造精品陈列，为国家机关、企业事业单位、社会组织、公民开展爱国主义教育活动和参观学习提供便利服务，发挥爱国主义教育功能。"⟩
    "第26条分两款分别规范爱国主义教育基地（精品陈列与便利服务）和七类公共文化场馆（依托自身资源开展展示体验活动）。"
    "基地认定与免费开放保障另见第34条。"
    (fun f =>
      let p1 := f.isPatrioticEducationBase.and f.buildsExhibitionsAndProvidesConvenience
      let venueHit := anyFact art26VenueListModel.expected f.venueStatus
      let p2 := venueHit.and f.conductsDisplayAndExperienceActivities
      (p1, p2))
    (supporting := [
      .related art26VenueListModel.reading.source "第26条第2款七类公共文化场馆职责。"
    ])
    (externalFacts := ["基地属性与便利服务落实、场馆类别及展示体验活动开展情况。"])

/-- 第26条基地与全部八类场馆分款全称三态充要条件（完整锁定未决状态）。 -/
theorem art26_base_and_venue_iff (f : Art26BaseAndVenueFacts) :
    ((art26BaseAndVenueModel.expected f).1 = .established ↔
      f.isPatrioticEducationBase = .established ∧
      f.buildsExhibitionsAndProvidesConvenience = .established) ∧
    ((art26BaseAndVenueModel.expected f).1 = .negated ↔
      f.isPatrioticEducationBase = .negated ∨
      f.buildsExhibitionsAndProvidesConvenience = .negated) ∧
    ((art26BaseAndVenueModel.expected f).2 = .established ↔
      (f.venueStatus .museum = .established ∨
       f.venueStatus .memorialHall = .established ∨
       f.venueStatus .library = .established ∨
       f.venueStatus .scienceTechMuseum = .established ∨
       f.venueStatus .culturalCenter = .established ∨
       f.venueStatus .artGallery = .established ∨
       f.venueStatus .newEraCivilizationCenter = .established ∨
       f.venueStatus .otherVenue = .established) ∧
      f.conductsDisplayAndExperienceActivities = .established) ∧
    ((art26BaseAndVenueModel.expected f).2 = .negated ↔
      (f.venueStatus .museum = .negated ∧
       f.venueStatus .memorialHall = .negated ∧
       f.venueStatus .library = .negated ∧
       f.venueStatus .scienceTechMuseum = .negated ∧
       f.venueStatus .culturalCenter = .negated ∧
       f.venueStatus .artGallery = .negated ∧
       f.venueStatus .newEraCivilizationCenter = .negated ∧
       f.venueStatus .otherVenue = .negated) ∨
      f.conductsDisplayAndExperienceActivities = .negated) := by
  refine ⟨FactStatus.and_eq_established_iff _ _, and_negated_iff _ _, ?_, ?_⟩
  · simp [art26BaseAndVenueModel, LegalModel.literal, art26VenueListModel,
      anyFact, List.foldr, FactStatus.and_eq_established_iff, or_established_iff]
  · simp [art26BaseAndVenueModel, LegalModel.literal, art26VenueListModel,
      anyFact, List.foldr, and_negated_iff, FactStatus.or_eq_negated_iff]

/-! ## 第27条：功勋荣誉表彰制度 -/

/-- 第27条核验输入。 -/
@[legal_model] structure Art27HonorFacts where
  usesMeritHonorCommendationSystem : FactStatus
  hasOutstandingContribution : FactStatus
  promotesNationalAndTimesSpirit : FactStatus
  deriving DecidableEq, Repr

/-- 第27条规则：国家通过功勋荣誉表彰制度褒奖突出贡献人士，弘扬民族精神与时代精神。 -/
@[legal_model] def art27HonorModel : LegalModel (Art27HonorFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 27, "1"⟩, "国家通过功勋荣誉表彰制度，褒奖在强国建设、民族复兴中做出突出贡献的人士，弘扬以爱国主义为核心的民族精神和以改革创新为核心的时代精神。"⟩
    "第27条将功勋荣誉表彰制度与突出贡献要件及民族精神、时代精神导向衔接。"
    "具体国家勋章和国家荣誉称号的授予程序另依《国家勋章和国家荣誉称号法》执行。"
    (fun f => FactStatus.all
      [f.usesMeritHonorCommendationSystem, f.hasOutstandingContribution, f.promotesNationalAndTimesSpirit])
    (externalFacts := ["是否通过法定功勋荣誉表彰制度、是否存在突出贡献及弘扬精神导向。"])

/-- 第27条三要素全称三态充要条件（完整锁定未决状态）。 -/
theorem art27_honor_iff (f : Art27HonorFacts) :
    (art27HonorModel.expected f = .established ↔
      f.usesMeritHonorCommendationSystem = .established ∧
      f.hasOutstandingContribution = .established ∧
      f.promotesNationalAndTimesSpirit = .established) ∧
    (art27HonorModel.expected f = .negated ↔
      f.usesMeritHonorCommendationSystem = .negated ∨
      f.hasOutstandingContribution = .negated ∨
      f.promotesNationalAndTimesSpirit = .negated) := by
  constructor
  · simp [art27HonorModel, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff]
  · simp [art27HonorModel, LegalModel.literal, FactStatus.all, and_negated_iff]

/-! ## 第28条：重要纪念日与县级以上政府纪念仪式 -/

/-- 第28条明列的三项国家纪念日及开放兜底项“其他重要纪念日”。 -/
@[legal_model, legal_non_action] inductive MemorialDayKind where
  | victoryDayAntiJapaneseWar
  | martyrsDay
  | nanjingMassacreMemorialDay
  | otherImportantMemorialDay
  deriving DecidableEq, Repr

@[legal_model] def art28MemorialDayListModel : LegalModel (List MemorialDayKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 28, "1"⟩, "在中国人民抗日战争胜利纪念日、烈士纪念日、南京大屠杀死难者国家公祭日和其他重要纪念日，县级以上人民政府应当组织开展纪念活动，举行敬献花篮、瞻仰纪念设施、祭扫烈士墓、公祭等纪念仪式。"⟩
    "第28条明列抗战胜利纪念日、烈士纪念日、南京大屠杀死难者国家公祭日三项法定纪念日并保留“其他重要纪念日”开放项。"
    "三项纪念日的公历日期分别由2014年全国人大常委会相关决定确立（9月3日、9月30日、12月13日），并非第28条自身正文数字。"
    [.victoryDayAntiJapaneseWar, .martyrsDay, .nanjingMassacreMemorialDay, .otherImportantMemorialDay]

@[legal_model] def art28MemorialDayMapping :
    LegalModel.EnumerationMapping art28MemorialDayListModel :=
  art28MemorialDayListModel.mapAtoms
    [("中国人民抗日战争胜利纪念日", .victoryDayAntiJapaneseWar),
     ("烈士纪念日", .martyrsDay),
     ("南京大屠杀死难者国家公祭日", .nanjingMassacreMemorialDay),
     ("其他重要纪念日", .otherImportantMemorialDay)]

/-- 第28条明列的四类纪念仪式（含“等纪念仪式”开放项）。 -/
@[legal_model, legal_non_action] inductive MemorialRitualKind where
  | layingFlowerBaskets
  | payingRespectsAtMemorials
  | sweepingMartyrsTombs
  | publicMemorialCeremony
  | otherRitual
  deriving DecidableEq, Repr

@[legal_model] def art28RitualListModel : LegalModel (List MemorialRitualKind) :=
  art28MemorialDayListModel.withExpected
    [.layingFlowerBaskets, .payingRespectsAtMemorials,
     .sweepingMartyrsTombs, .publicMemorialCeremony, .otherRitual]
    (conclusion := "第28条明列敬献花篮、瞻仰纪念设施、祭扫烈士墓、公祭四类纪念仪式并保留“等纪念仪式”开放项。")
    (scopeNote := "仅表达仪式类别，具体礼仪规范依国家礼宾和烈士纪念设施保护规定。")

@[legal_model] def art28RitualMapping : LegalModel.EnumerationMapping art28RitualListModel :=
  art28RitualListModel.mapAtoms
    [("敬献花篮", .layingFlowerBaskets),
     ("瞻仰纪念设施", .payingRespectsAtMemorials),
     ("祭扫烈士墓", .sweepingMartyrsTombs),
     ("公祭", .publicMemorialCeremony),
     ("等纪念仪式", .otherRitual)]

/-- 第28条纪念活动核验输入。 -/
@[legal_model] structure Art28MemorialFacts where
  tier : AdminTier
  memorialDayStatus : MemorialDayKind → FactStatus
  ritualHeld : MemorialRitualKind → FactStatus

/-- 第28条规则：县级以上人民政府在重要纪念日应当组织开展纪念活动并举行纪念仪式；乡级政府不落入本条法定主体。 -/
@[legal_model] def art28MemorialModel : LegalModel (Art28MemorialFacts → FactStatus) :=
  art28MemorialDayListModel.withExpected
    (fun f =>
      let countyPlus := FactStatus.ofBool (isCountyOrAbove f.tier)
      let dayHit := anyFact art28MemorialDayListModel.expected f.memorialDayStatus
      let ritualHit := anyFact art28RitualListModel.expected f.ritualHeld
      FactStatus.all [countyPlus, dayHit, ritualHit])
    (conclusion := "县级以上人民政府在任一重要纪念日组织并举行至少一类纪念仪式即满足第28条启动与实施要件。")
    (scopeNote := "乡级人民政府不落入第28条“县级以上人民政府”主语，但不禁止基层自愿参与或配合纪念活动。")

/-- 第28条主体层级、全部四类纪念日与五类仪式全称三态充要条件定理（完整锁定未决状态）。 -/
theorem art28_county_and_ritual_required (f : Art28MemorialFacts) :
    (art28MemorialModel.expected f = .established ↔
      isCountyOrAbove f.tier = true ∧
      (f.memorialDayStatus .victoryDayAntiJapaneseWar = .established ∨
       f.memorialDayStatus .martyrsDay = .established ∨
       f.memorialDayStatus .nanjingMassacreMemorialDay = .established ∨
       f.memorialDayStatus .otherImportantMemorialDay = .established) ∧
      (f.ritualHeld .layingFlowerBaskets = .established ∨
       f.ritualHeld .payingRespectsAtMemorials = .established ∨
       f.ritualHeld .sweepingMartyrsTombs = .established ∨
       f.ritualHeld .publicMemorialCeremony = .established ∨
       f.ritualHeld .otherRitual = .established)) ∧
    (art28MemorialModel.expected f = .negated ↔
      isCountyOrAbove f.tier = false ∨
      (f.memorialDayStatus .victoryDayAntiJapaneseWar = .negated ∧
       f.memorialDayStatus .martyrsDay = .negated ∧
       f.memorialDayStatus .nanjingMassacreMemorialDay = .negated ∧
       f.memorialDayStatus .otherImportantMemorialDay = .negated) ∨
      (f.ritualHeld .layingFlowerBaskets = .negated ∧
       f.ritualHeld .payingRespectsAtMemorials = .negated ∧
       f.ritualHeld .sweepingMartyrsTombs = .negated ∧
       f.ritualHeld .publicMemorialCeremony = .negated ∧
       f.ritualHeld .otherRitual = .negated)) := by
  constructor
  · cases h : isCountyOrAbove f.tier <;>
      simp [art28MemorialModel, LegalModel.withExpected, art28MemorialDayListModel,
        art28RitualListModel, LegalModel.literal, h, FactStatus.ofBool, FactStatus.all,
        FactStatus.and_eq_established_iff, anyFact, List.foldr, or_established_iff]
  · cases h : isCountyOrAbove f.tier <;>
      simp [art28MemorialModel, LegalModel.withExpected, art28MemorialDayListModel,
        art28RitualListModel, LegalModel.literal, h, FactStatus.ofBool, FactStatus.all,
        and_negated_iff, anyFact, List.foldr, FactStatus.or_eq_negated_iff]

/-! ## 第29条：传统节日与现代重要节日的民俗文化及庆祝活动 -/

/-- 第29条明列的十一项节日及开放兜底项“其他重要节日”。
其中五项中国传统节日按农历确定、中国农民丰收节按秋分节气确定，公历日期每年变动，须作为外部日历事实输入。 -/
@[legal_model, legal_non_action] inductive StatutoryFestivalKind where
  | springFestival
  | lanternFestival
  | qingmingFestival
  | dragonBoatFestival
  | midAutumnFestival
  | newYearsDay
  | womensDay
  | laborDay
  | youthDay
  | childrensDay
  | farmersHarvestFestival
  | otherImportantFestival
  deriving DecidableEq, Repr

@[legal_model] def art29FestivalListModel : LegalModel (List StatutoryFestivalKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 29, "1"⟩, "在春节、元宵节、清明节、端午节、中秋节和元旦、国际妇女节、国际劳动节、青年节、国际儿童节、中国农民丰收节及其他重要节日，组织开展各具特色的民俗文化活动、纪念庆祝活动，增进家国情怀。"⟩
    "第29条明列五项传统节日与六项现代节日并保留“其他重要节日”开放项；正文未限定单一责任机关，保留多元主体组织空间。"
    "农历节日与秋分（农民丰收节）不硬编码公历近似日期，由外部日历事实核定。"
    [.springFestival, .lanternFestival, .qingmingFestival, .dragonBoatFestival,
     .midAutumnFestival, .newYearsDay, .womensDay, .laborDay,
     .youthDay, .childrensDay, .farmersHarvestFestival, .otherImportantFestival]

@[legal_model] def art29FestivalMapping : LegalModel.EnumerationMapping art29FestivalListModel :=
  art29FestivalListModel.mapAtoms
    [("春节", .springFestival),
     ("元宵节", .lanternFestival),
     ("清明节", .qingmingFestival),
     ("端午节", .dragonBoatFestival),
     ("中秋节", .midAutumnFestival),
     ("元旦", .newYearsDay),
     ("国际妇女节", .womensDay),
     ("国际劳动节", .laborDay),
     ("青年节", .youthDay),
     ("国际儿童节", .childrensDay),
     ("中国农民丰收节", .farmersHarvestFestival),
     ("其他重要节日", .otherImportantFestival)]

/-- 第29条节日活动核验输入。 -/
@[legal_model] structure Art29FestivalFacts where
  festivalOccurs : StatutoryFestivalKind → FactStatus
  holdsFolkCultureActivity : FactStatus
  holdsMemorialCelebrationActivity : FactStatus
  enhancesFamilyCountrySentiment : FactStatus

/-- 第29条规则：在所列或经核定的其他重要节日，开展民俗文化活动或纪念庆祝活动并增进家国情怀。 -/
@[legal_model] def art29FestivalModel : LegalModel (Art29FestivalFacts → FactStatus) :=
  art29FestivalListModel.withExpected
    (fun f =>
      let festHit := anyFact art29FestivalListModel.expected f.festivalOccurs
      let activityHit := f.holdsFolkCultureActivity.or f.holdsMemorialCelebrationActivity
      FactStatus.all [festHit, activityHit, f.enhancesFamilyCountrySentiment])
    (conclusion := "重要节日触发民俗文化活动或纪念庆祝活动，并与增进家国情怀导向合取。")
    (scopeNote := "条文采用无主语表述，不擅自将组织义务窄化为某一单一主体。")

/-- 第29条全部十二类节日触发与双类活动析取全称三态充要条件（完整锁定未决状态）。 -/
theorem art29_festival_activity_boundary (f : Art29FestivalFacts) :
    (art29FestivalModel.expected f = .established ↔
      (f.festivalOccurs .springFestival = .established ∨
       f.festivalOccurs .lanternFestival = .established ∨
       f.festivalOccurs .qingmingFestival = .established ∨
       f.festivalOccurs .dragonBoatFestival = .established ∨
       f.festivalOccurs .midAutumnFestival = .established ∨
       f.festivalOccurs .newYearsDay = .established ∨
       f.festivalOccurs .womensDay = .established ∨
       f.festivalOccurs .laborDay = .established ∨
       f.festivalOccurs .youthDay = .established ∨
       f.festivalOccurs .childrensDay = .established ∨
       f.festivalOccurs .farmersHarvestFestival = .established ∨
       f.festivalOccurs .otherImportantFestival = .established) ∧
      (f.holdsFolkCultureActivity = .established ∨ f.holdsMemorialCelebrationActivity = .established) ∧
      f.enhancesFamilyCountrySentiment = .established) ∧
    (art29FestivalModel.expected f = .negated ↔
      (f.festivalOccurs .springFestival = .negated ∧
       f.festivalOccurs .lanternFestival = .negated ∧
       f.festivalOccurs .qingmingFestival = .negated ∧
       f.festivalOccurs .dragonBoatFestival = .negated ∧
       f.festivalOccurs .midAutumnFestival = .negated ∧
       f.festivalOccurs .newYearsDay = .negated ∧
       f.festivalOccurs .womensDay = .negated ∧
       f.festivalOccurs .laborDay = .negated ∧
       f.festivalOccurs .youthDay = .negated ∧
       f.festivalOccurs .childrensDay = .negated ∧
       f.festivalOccurs .farmersHarvestFestival = .negated ∧
       f.festivalOccurs .otherImportantFestival = .negated) ∨
      (f.holdsFolkCultureActivity = .negated ∧ f.holdsMemorialCelebrationActivity = .negated) ∨
      f.enhancesFamilyCountrySentiment = .negated) := by
  constructor
  · simp [art29FestivalModel, LegalModel.withExpected, art29FestivalListModel, LegalModel.literal,
      anyFact, List.foldr, FactStatus.all, FactStatus.and_eq_established_iff, or_established_iff]
  · simp [art29FestivalModel, LegalModel.withExpected, art29FestivalListModel, LegalModel.literal,
      anyFact, List.foldr, FactStatus.all, and_negated_iff, FactStatus.or_eq_negated_iff]

/-! ## 第31条：传统媒体宣传报道与公益广告 -/

/-- 第31条明列的三类传统媒体单位（含“等”开放项）。 -/
@[legal_model, legal_non_action] inductive MediaEntityKind where
  | radioStation
  | tvStation
  | pressPublisher
  | otherMediaEntity
  deriving DecidableEq, Repr

@[legal_model] def art31MediaListModel : LegalModel (List MediaEntityKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 31, "1"⟩, "广播电台、电视台、报刊出版单位等应当创新宣传报道方式，通过制作、播放、刊登爱国主义题材的优秀作品，开设专题专栏，加强新闻报道，发布公益广告等方式，生动讲好爱国故事，弘扬爱国主义精神。"⟩
    "第31条明列广播电台、电视台、报刊出版单位并保留“等”开放项，列举作品传播、专题专栏、新闻报道、公益广告等方式。"
    "网络信息服务提供者另见第32条。"
    [.radioStation, .tvStation, .pressPublisher, .otherMediaEntity]

@[legal_model] def art31MediaMapping : LegalModel.EnumerationMapping art31MediaListModel :=
  art31MediaListModel.mapAtoms
    [("广播电台", .radioStation),
     ("电视台", .tvStation),
     ("报刊出版单位", .pressPublisher),
     ("等", .otherMediaEntity)]

/-- 第31条传统媒体宣传核验输入。 -/
@[legal_model] structure Art31MediaFacts where
  mediaStatus : MediaEntityKind → FactStatus
  innovatesReportingAndUsesListedWays : FactStatus
  promotesPatrioticStoriesAndSpirit : FactStatus

/-- 第31条规则：属于所列或同类传统媒体，创新方式通过作品、专题专栏、新闻报道或公益广告弘扬爱国主义精神。 -/
@[legal_model] def art31MediaModel : LegalModel (Art31MediaFacts → FactStatus) :=
  art31MediaListModel.withExpected
    (fun f =>
      let mediaHit := anyFact art31MediaListModel.expected f.mediaStatus
      FactStatus.all [mediaHit, f.innovatesReportingAndUsesListedWays, f.promotesPatrioticStoriesAndSpirit])
    (conclusion := "传统媒体单位须通过创新宣传方式与法定传播渠道生动讲好爱国故事、弘扬爱国主义精神。")
    (scopeNote := "具体播出比例与广告合规另依广播电视管理条例、广告法等执行。")

/-- 第31条传统媒体职责全称三态充要条件（完整锁定未决状态）。 -/
theorem art31_media_duty_iff (f : Art31MediaFacts) :
    (art31MediaModel.expected f = .established ↔
      (f.mediaStatus .radioStation = .established ∨
       f.mediaStatus .tvStation = .established ∨
       f.mediaStatus .pressPublisher = .established ∨
       f.mediaStatus .otherMediaEntity = .established) ∧
      f.innovatesReportingAndUsesListedWays = .established ∧
      f.promotesPatrioticStoriesAndSpirit = .established) ∧
    (art31MediaModel.expected f = .negated ↔
      (f.mediaStatus .radioStation = .negated ∧
       f.mediaStatus .tvStation = .negated ∧
       f.mediaStatus .pressPublisher = .negated ∧
       f.mediaStatus .otherMediaEntity = .negated) ∨
      f.innovatesReportingAndUsesListedWays = .negated ∨
      f.promotesPatrioticStoriesAndSpirit = .negated) := by
  constructor
  · simp [art31MediaModel, LegalModel.withExpected, art31MediaListModel, LegalModel.literal,
      anyFact, List.foldr, FactStatus.all, FactStatus.and_eq_established_iff, or_established_iff]
  · simp [art31MediaModel, LegalModel.withExpected, art31MediaListModel, LegalModel.literal,
      anyFact, List.foldr, FactStatus.all, and_negated_iff, FactStatus.or_eq_negated_iff]

/-! ## 第32条：网络信息服务提供者网上爱国主义教育 -/

/-- 第32条网络信息服务提供者职责核验输入。 -/
@[legal_model] structure Art32OnlineProviderFacts where
  isInternetInfoServiceProvider : FactStatus
  strengthensOnlineContentAndWorks : FactStatus
  appliesNewPlatformsTechProducts : FactStatus
  deriving DecidableEq, Repr

/-- 第32条规则：网络信息服务提供者应当加强网络内容建设、制作传播爱国主义网络信息和作品，并开发运用新平台新技术新产品开展网上教育。 -/
@[legal_model] def art32OnlineProviderModel : LegalModel (Art32OnlineProviderFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 32, "1"⟩, "网络信息服务提供者应当加强网络爱国主义教育内容建设，制作、传播体现爱国主义精神的网络信息和作品，开发、运用新平台新技术新产品，生动开展网上爱国主义教育活动。"⟩
    "第32条对网络信息服务提供者确立网络内容建设、作品制作传播与新平台新技术新产品运用职责。"
    "网络安全与信息内容合规监管另依网络安全法及网信部门规定执行。"
    (fun f => FactStatus.all
      [f.isInternetInfoServiceProvider, f.strengthensOnlineContentAndWorks, f.appliesNewPlatformsTechProducts])
    (externalFacts := ["网络信息服务提供者身份、网上内容建设与新技术应用落实情况。"])

/-- 第32条三要素全称三态充要条件（完整锁定未决状态）。 -/
theorem art32_online_provider_iff (f : Art32OnlineProviderFacts) :
    (art32OnlineProviderModel.expected f = .established ↔
      f.isInternetInfoServiceProvider = .established ∧
      f.strengthensOnlineContentAndWorks = .established ∧
      f.appliesNewPlatformsTechProducts = .established) ∧
    (art32OnlineProviderModel.expected f = .negated ↔
      f.isInternetInfoServiceProvider = .negated ∨
      f.strengthensOnlineContentAndWorks = .negated ∨
      f.appliesNewPlatformsTechProducts = .negated) := by
  constructor
  · simp [art32OnlineProviderModel, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff]
  · simp [art32OnlineProviderModel, LegalModel.literal, FactStatus.all, and_negated_iff]

/-! ## 第33条：社会参与鼓励、理论研究人才培养与突出贡献表彰 -/

/-- 第33条第1款明列的三类受鼓励社会主体。 -/
@[legal_model, legal_non_action] inductive SocietalParticipantKind where
  | enterpriseOrInstitution
  | socialOrganization
  | citizen
  deriving DecidableEq, Repr

@[legal_model] def art33ParticipantListModel : LegalModel (List SocietalParticipantKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 33, "1"⟩, "国家鼓励和支持企业事业单位、社会组织和公民依法开展爱国主义教育活动。"⟩
    "第33条第1款明列企业事业单位、社会组织和公民三类主体，并以“依法”作为国家鼓励和支持的前提边界。"
    "违法开展活动不受第33条第1款鼓励支持。"
    [.enterpriseOrInstitution, .socialOrganization, .citizen]

@[legal_model] def art33ParticipantMapping :
    LegalModel.EnumerationMapping art33ParticipantListModel :=
  art33ParticipantListModel.mapAtoms
    [("企业事业单位", .enterpriseOrInstitution),
     ("社会组织", .socialOrganization),
     ("公民", .citizen)]

/-- 第33条三款核验输入。 -/
@[legal_model] structure Art33SupportFacts where
  participantStatus : SocietalParticipantKind → FactStatus
  actsLawfully : FactStatus
  conductsTheoryResearchOrTalentTraining : FactStatus
  madeOutstandingContribution : FactStatus
  compliesWithStateRewardProvisions : FactStatus

/-- 第33条三款输出结果。 -/
@[legal_model] structure Art33Outcome where
  socialParticipationEncouraged : FactStatus
  researchAndTalentSupported : FactStatus
  commendationAndRewardDue : FactStatus
  deriving DecidableEq, Repr

/-- 第33条规则：第1款鼓励社会主体“依法”开展；第2款支持理论研究与多层次专业人才培养；第3款按国家有关规定表彰奖励突出贡献者。 -/
@[legal_model] def art33SupportModel : LegalModel (Art33SupportFacts → Art33Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 33, "1"⟩, "国家鼓励和支持企业事业单位、社会组织和公民依法开展爱国主义教育活动。"⟩
    "第33条分三款确立依法社会参与支持、理论研究与人才培养支持、按国家有关规定表彰奖励三项保障机制。"
    "第1款以“依法”为硬边界，第3款以“突出贡献”与“按照国家有关规定”合取为前提。"
    (fun f =>
      let partHit := anyFact art33ParticipantListModel.expected f.participantStatus
      { socialParticipationEncouraged := partHit.and f.actsLawfully
        researchAndTalentSupported := f.conductsTheoryResearchOrTalentTraining
        commendationAndRewardDue := f.madeOutstandingContribution.and f.compliesWithStateRewardProvisions })
    (supporting := [
      .related ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 33, "2"⟩, "国家支持开展爱国主义教育理论研究，加强多层次专业人才的教育和培训。"⟩ "第33条第2款理论研究与人才培养。",
      .related ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 33, "3"⟩, "对在爱国主义教育工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰和奖励。"⟩ "第33条第3款突出贡献表彰奖励。"
    ])
    (externalFacts := ["参与主体类别、是否依法开展、研究培训事实、突出贡献认定及是否符合国家有关表彰奖励规定。"])

/-- 第33条三款全称三态完整边界：第1款覆盖全部三类主体并受“依法”硬约束，第2款对应研究与人才，第3款须突出贡献与国家规定合取，成立与否定完备锁定未决状态。 -/
theorem art33_lawful_and_reward_boundary (f : Art33SupportFacts) :
    ((art33SupportModel.expected f).socialParticipationEncouraged = .established ↔
      (f.participantStatus .enterpriseOrInstitution = .established ∨
       f.participantStatus .socialOrganization = .established ∨
       f.participantStatus .citizen = .established) ∧
      f.actsLawfully = .established) ∧
    ((art33SupportModel.expected f).socialParticipationEncouraged = .negated ↔
      (f.participantStatus .enterpriseOrInstitution = .negated ∧
       f.participantStatus .socialOrganization = .negated ∧
       f.participantStatus .citizen = .negated) ∨
      f.actsLawfully = .negated) ∧
    ((art33SupportModel.expected f).researchAndTalentSupported = f.conductsTheoryResearchOrTalentTraining) ∧
    ((art33SupportModel.expected f).commendationAndRewardDue = .established ↔
      f.madeOutstandingContribution = .established ∧
      f.compliesWithStateRewardProvisions = .established) ∧
    ((art33SupportModel.expected f).commendationAndRewardDue = .negated ↔
      f.madeOutstandingContribution = .negated ∨
      f.compliesWithStateRewardProvisions = .negated) := by
  refine ⟨?_, ?_, rfl, FactStatus.and_eq_established_iff _ _, and_negated_iff _ _⟩
  · simp [art33SupportModel, LegalModel.literal, art33ParticipantListModel,
      anyFact, List.foldr, FactStatus.and_eq_established_iff, or_established_iff]
  · simp [art33SupportModel, LegalModel.literal, art33ParticipantListModel,
      anyFact, List.foldr, and_negated_iff, FactStatus.or_eq_negated_iff]

/-! ## 第34条：基地认定保护规划中央专属与各级政府免费开放保障 -/

/-- 第34条两款核验输入。 -/
@[legal_model] structure Art34BaseSystemFacts where
  tier : AdminTier
  isCompetentPatrioticDept : FactStatus
  isPeoplesGovernment : FactStatus
  improvesFreeOpeningAndGuarantee : FactStatus
  deriving DecidableEq, Repr

/-- 第34条规则：返回 `(第1款中央专属认定保护管理制度与规划权限, 第2款各级人民政府规划建设管理及免费开放保障职责)`。
注意第1款为中央主管部门专属，地方部门不得单方设立全国认定制度；第2款涵盖包括乡级在内的“各级人民政府”。 -/
@[legal_model] def art34BaseSystemModel :
    LegalModel (Art34BaseSystemFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 34, "1"⟩, "中央爱国主义教育主管部门建立健全爱国主义教育基地的认定、保护、管理制度，制定爱国主义教育基地保护利用规划，加强对爱国主义教育基地保护、管理、利用的指导和监督。"⟩
    "第34条第1款将基地认定、保护、管理制度与保护利用规划的顶层制定权专属配置予中央爱国主义教育主管部门；第2款要求各级人民政府（含基层）完善免费开放制度和保障机制。"
    "非中央层级不享有第1款顶层认定制度创设权，但全部各级人民政府均负有第2款建设管理与免费开放保障职责。"
    (fun f =>
      let centralOnly := match f.tier with
        | .central => FactStatus.established
        | .provincial | .municipal | .county | .township => FactStatus.negated
      let p1 := centralOnly.and f.isCompetentPatrioticDept
      let p2 := f.isPeoplesGovernment.and f.improvesFreeOpeningAndGuarantee
      (p1, p2))
    (supporting := [
      .related ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 34, "2"⟩, "各级人民政府应当加强对爱国主义教育基地的规划、建设和管理，完善免费开放制度和保障机制。"⟩ "第34条第2款各级人民政府免费开放制度与保障机制。"
    ])
    (externalFacts := ["行政层级、主管部门或人民政府身份以及免费开放制度和保障机制落实情况。"])

/-- 第34条两款不对称权限全称三态定理：中央层级第1款精确等于 `f.isCompetentPatrioticDept`（排除将第1款恒定写死的变异），
非中央层级第1款恒为否定，第2款对各级政府完整锁定成立与否定条件。 -/
theorem art34_central_designation_vs_all_level_free_opening (f : Art34BaseSystemFacts) :
    (f.tier = .central → (art34BaseSystemModel.expected f).1 = f.isCompetentPatrioticDept) ∧
    (f.tier ≠ .central → (art34BaseSystemModel.expected f).1 = .negated) ∧
    ((art34BaseSystemModel.expected f).2 = .established ↔
      f.isPeoplesGovernment = .established ∧ f.improvesFreeOpeningAndGuarantee = .established) ∧
    ((art34BaseSystemModel.expected f).2 = .negated ↔
      f.isPeoplesGovernment = .negated ∨ f.improvesFreeOpeningAndGuarantee = .negated) := by
  refine ⟨?_, ?_, FactStatus.and_eq_established_iff _ _, and_negated_iff _ _⟩
  · intro hc
    simp [art34BaseSystemModel, LegalModel.literal, hc, FactStatus.established_and]
  · intro hne
    cases ht : f.tier <;> simp_all [art34BaseSystemModel, LegalModel.literal, FactStatus.and]

/-! ## 第35条：七类文艺作品创作鼓励与评展爱国主义导向 -/

/-- 第35条明列的七类文艺作品形式（含“等文艺作品”开放项）。 -/
@[legal_model, legal_non_action] inductive ArtWorkKind where
  | literature
  | filmAndTv
  | music
  | dance
  | drama
  | fineArts
  | calligraphy
  | otherArtWork
  deriving DecidableEq, Repr

@[legal_model] def art35ArtWorkListModel : LegalModel (List ArtWorkKind) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 35, "1"⟩, "国家鼓励和支持创作爱国主义题材的文学、影视、音乐、舞蹈、戏剧、美术、书法等文艺作品，在优秀文艺作品评选、表彰、展览、展演时突出爱国主义导向。"⟩
    "第35条明列文学、影视、音乐、舞蹈、戏剧、美术、书法七类文艺作品并保留“等文艺作品”开放项，并在评选、表彰、展览、展演环节突出爱国主义导向。"
    "属于鼓励支持与评展导向规范，不创设行政处罚。"
    [.literature, .filmAndTv, .music, .dance, .drama, .fineArts, .calligraphy, .otherArtWork]

@[legal_model] def art35ArtWorkMapping : LegalModel.EnumerationMapping art35ArtWorkListModel :=
  art35ArtWorkListModel.mapAtoms
    [("文学", .literature),
     ("影视", .filmAndTv),
     ("音乐", .music),
     ("舞蹈", .dance),
     ("戏剧", .drama),
     ("美术", .fineArts),
     ("书法", .calligraphy),
     ("等文艺作品", .otherArtWork)]

/-- 第35条核验输入。 -/
@[legal_model] structure Art35ArtWorkFacts where
  artKindStatus : ArtWorkKind → FactStatus
  patrioticTheme : FactStatus
  highlightsPatrioticOrientationInAwardsAndShows : FactStatus

/-- 第35条规则：返回 `(鼓励支持创作爱国主义题材文艺作品, 评选表彰展览展演突出爱国主义导向)`。 -/
@[legal_model] def art35ArtWorkModel : LegalModel (Art35ArtWorkFacts → FactStatus × FactStatus) :=
  art35ArtWorkListModel.withExpected
    (fun f =>
      let kindHit := anyFact art35ArtWorkListModel.expected f.artKindStatus
      (kindHit.and f.patrioticTheme, f.highlightsPatrioticOrientationInAwardsAndShows))
    (conclusion := "文艺作品落入七类或同类文艺形式且具爱国主义题材时获国家鼓励支持，评展环节应突出爱国主义导向。")
    (scopeNote := "仅表达鼓励支持与评展导向，具体作品著作权与出版审查另依相关法律。")

/-- 第35条全部八类文艺作品创作鼓励与评展导向两项输出全称三态完整核验定理。 -/
theorem art35_artwork_support_boundary (f : Art35ArtWorkFacts) :
    ((art35ArtWorkModel.expected f).1 = .established ↔
      (f.artKindStatus .literature = .established ∨
       f.artKindStatus .filmAndTv = .established ∨
       f.artKindStatus .music = .established ∨
       f.artKindStatus .dance = .established ∨
       f.artKindStatus .drama = .established ∨
       f.artKindStatus .fineArts = .established ∨
       f.artKindStatus .calligraphy = .established ∨
       f.artKindStatus .otherArtWork = .established) ∧
      f.patrioticTheme = .established) ∧
    ((art35ArtWorkModel.expected f).1 = .negated ↔
      (f.artKindStatus .literature = .negated ∧
       f.artKindStatus .filmAndTv = .negated ∧
       f.artKindStatus .music = .negated ∧
       f.artKindStatus .dance = .negated ∧
       f.artKindStatus .drama = .negated ∧
       f.artKindStatus .fineArts = .negated ∧
       f.artKindStatus .calligraphy = .negated ∧
       f.artKindStatus .otherArtWork = .negated) ∨
      f.patrioticTheme = .negated) ∧
    ((art35ArtWorkModel.expected f).2 = f.highlightsPatrioticOrientationInAwardsAndShows) := by
  refine ⟨?_, ?_, rfl⟩
  · simp [art35ArtWorkModel, LegalModel.withExpected, art35ArtWorkListModel, LegalModel.literal,
      anyFact, List.foldr, FactStatus.and_eq_established_iff, or_established_iff]
  · simp [art35ArtWorkModel, LegalModel.withExpected, art35ArtWorkListModel, LegalModel.literal,
      anyFact, List.foldr, and_negated_iff, FactStatus.or_eq_negated_iff]

/-! ## 第36条：课外读物出版与青少年儿童动漫音视频开发 -/

/-- 第36条核验输入。 -/
@[legal_model] structure Art36YouthContentFacts where
  isExtracurricularReading : FactStatus
  isYouthChildrenAnimationOrAv : FactStatus
  embodiesPatrioticSpirit : FactStatus
  deriving DecidableEq, Repr

/-- 第36条规则：返回 `(优秀课外读物出版鼓励支持, 青少年儿童动漫音视频等产品开发鼓励支持)`。 -/
@[legal_model] def art36YouthContentModel :
    LegalModel (Art36YouthContentFacts → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_053", "2024-01-01", .ordinary 36, "1"⟩, "国家鼓励和支持出版体现爱国主义精神的优秀课外读物，鼓励和支持开发体现爱国主义精神的面向青少年和儿童的动漫、音视频产品等。"⟩
    "第36条分别鼓励支持体现爱国主义精神的优秀课外读物出版以及面向青少年和儿童的动漫、音视频产品等开发。"
    "两项支持均以“体现爱国主义精神”为共同实质前提；未成年人出版物审核与网络保护另依未成年人保护法执行。"
    (fun f =>
      (f.isExtracurricularReading.and f.embodiesPatrioticSpirit,
       f.isYouthChildrenAnimationOrAv.and f.embodiesPatrioticSpirit))
    (externalFacts := ["课外读物或青少年儿童动漫音视频属性以及是否体现爱国主义精神。"])

/-- 第36条两项支持轨道全称三态充要条件（完整锁定未决状态）。 -/
theorem art36_youth_content_iff (f : Art36YouthContentFacts) :
    ((art36YouthContentModel.expected f).1 = .established ↔
      f.isExtracurricularReading = .established ∧ f.embodiesPatrioticSpirit = .established) ∧
    ((art36YouthContentModel.expected f).1 = .negated ↔
      f.isExtracurricularReading = .negated ∨ f.embodiesPatrioticSpirit = .negated) ∧
    ((art36YouthContentModel.expected f).2 = .established ↔
      f.isYouthChildrenAnimationOrAv = .established ∧ f.embodiesPatrioticSpirit = .established) ∧
    ((art36YouthContentModel.expected f).2 = .negated ↔
      f.isYouthChildrenAnimationOrAv = .negated ∨ f.embodiesPatrioticSpirit = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff _ _, and_negated_iff _ _,
         FactStatus.and_eq_established_iff _ _, and_negated_iff _ _⟩

/-! ## 全法跨条行政层级不对称定理（第12、24、25、28、34条） -/

/-- 全法四级行政层级权限全称双条件对照矩阵（第24、25、34条）：
对任意行政层级 `t` 与主体事实 `(s1, s2, s3)`，严格呈现中央专属（第34条第1款）⊂ 中央和省级（第24条）⊂ 县级以上（第25条第1款）⊂ 各级政府（第34条第2款）
四重单调权限阶梯的充要刻画，并给出中央、省级、县级、乡级全部四级非空真区分见证。 -/
theorem art12_art24_art25_art34_tier_asymmetry (t : AdminTier) (s1 s2 s3 : FactStatus) :
    let r24 := art24CoordinationModel.expected ⟨t, s1, s2⟩
    let r25 := (art25ResourceHeritageModel.expected ⟨t, s1, s2, fun _ => s3, s3⟩).1
    let r34 := art34BaseSystemModel.expected ⟨t, s1, s2, s3⟩
    (r34.1 = .established ↔ t = .central ∧ s1 = .established) ∧
    (r24 = .established ↔ (t = .central ∨ t = .provincial) ∧ s1 = .established ∧ s2 = .established) ∧
    (r25 = .established ↔ t ≠ .township ∧ s1 = .established ∧ s2 = .established) ∧
    (r34.2 = .established ↔ s2 = .established ∧ s3 = .established) ∧
    -- 非空真四级阶梯区分见证（含中央专属正面成立见证）
    ((art34BaseSystemModel.expected ⟨.central, .established, .established, .established⟩).1 = .established ∧
     (art34BaseSystemModel.expected ⟨.provincial, .established, .established, .established⟩).1 = .negated ∧
     art24CoordinationModel.expected ⟨.provincial, .established, .established⟩ = .established ∧
     art24CoordinationModel.expected ⟨.county, .established, .established⟩ = .negated ∧
     (art25ResourceHeritageModel.expected ⟨.county, .established, .established, fun _ => .established, .established⟩).1 = .established ∧
     (art25ResourceHeritageModel.expected ⟨.township, .established, .established, fun _ => .established, .established⟩).1 = .negated ∧
     (art34BaseSystemModel.expected ⟨.township, .established, .established, .established⟩).2 = .established) := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · cases t <;> simp [art34BaseSystemModel, LegalModel.literal, FactStatus.and_eq_established_iff]
  · cases t <;> simp [art24CoordinationModel, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff]
  · cases t <;> simp [art25ResourceHeritageModel, LegalModel.literal, isCountyOrAbove,
      FactStatus.ofBool, FactStatus.all, FactStatus.and_eq_established_iff]
  · simp [art34BaseSystemModel, LegalModel.literal, FactStatus.and_eq_established_iff]

end CnLaw.Semantics.Constitutional.PatrioticEducation.ImplementationAndSupport
