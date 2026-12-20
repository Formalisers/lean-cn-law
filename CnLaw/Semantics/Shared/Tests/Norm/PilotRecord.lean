-- @audit-support
import CnLaw.Kernel.Norm

namespace CnLaw.OfflineNormBatch
/-- A candidate with checked provenance; its legal interpretation is pending review.
The compiler checks only the references supplied with the candidate. -/
structure Record (Position : Type) where
  rule : Norm
  source : Position
  targets : List Position
  asOf : Nat
  schema : String
  model : String
  prompt : String
  externalFacts : List String

end CnLaw.OfflineNormBatch
