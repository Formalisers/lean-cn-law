import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.LegalModel.Attributes

namespace CnLaw.Semantics.Shared.Qualifiers
open CnLaw.LegalModel

/-- 共用的限定词身份，不在这里规定任何特定法源的含义。 -/
inductive QualifierKind where
  | foundation
  | fundamental
  | essential
  deriving DecidableEq

abbrev TemporalQualifier := TemporalConcept QualifierKind

/-- 程度副词的身份；最高程度不预设比较域、数值刻度或唯一最高项。 -/
inductive DegreeAdverbKind where
  | superlative
  deriving DecidableEq

abbrev TemporalDegreeAdverb := TemporalConcept DegreeAdverbKind

/-- 副词修饰的对象是定性限定词；如何应用仍由具体法源规定。 -/
structure DegreeQualification where
  degree : TemporalDegreeAdverb
  qualifier : TemporalQualifier

attribute [deprecated "Use a source-checked TemporalRelation for the qualified property." (since := "2026-12-21")] QualifierKind
attribute [deprecated "Use a source-checked TemporalRelation for the qualified property." (since := "2026-12-21")] TemporalQualifier
attribute [deprecated "Use a source-checked TemporalRelation for the qualified property." (since := "2026-12-21")] DegreeAdverbKind
attribute [deprecated "Use a source-checked TemporalRelation for the qualified property." (since := "2026-12-21")] TemporalDegreeAdverb
attribute [deprecated "Use a source-checked TemporalRelation for the qualified property." (since := "2026-12-21")] DegreeQualification

end CnLaw.Semantics.Shared.Qualifiers
