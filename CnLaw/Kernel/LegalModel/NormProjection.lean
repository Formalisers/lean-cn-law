import CnLaw.Kernel.Norm

namespace CnLaw.LegalModel

/-- A tree-local declaration that this sentence is to be compared as one
unconditional subject–predicate norm. Sentences with other shapes need a
different projection; a generic `NKind` value does not opt in. -/
structure SimpleNormEffect where
  kind : NKind

end CnLaw.LegalModel
