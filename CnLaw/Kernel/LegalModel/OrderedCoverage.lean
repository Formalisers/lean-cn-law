import CnLaw.Kernel.LegalModel.Attributes

namespace CnLaw.LegalModel
open Lean

/-- AI: Opt a reviewed template into position checks for its generated editions.
The tag supplies no spans and proves no agreement with an independent Norm. -/
initialize orderedCoverageTag : TagAttribute ←
  registerTagAttribute `legal_ordered_coverage "Check ordered source components in NormVerify" fun decl => do
    unless (versionedComponentsTag.getParam? (← getEnv) decl).isSome do
      throwError "Expected a versioned source-component template: {decl}"
    let ty := (← getConstInfo decl).type
    unless ty.isAppOf ``OrderedSourceMapping && ty.getAppArgs[2]!.isConstOf ``ReviewTypeBinding do
      throwError "Expected ReviewTypeBinding components: {decl}"

end CnLaw.LegalModel
