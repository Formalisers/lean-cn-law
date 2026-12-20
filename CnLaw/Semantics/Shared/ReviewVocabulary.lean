import CnLaw.Syntax.ReviewVocabulary
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Shared.LegalIdentityRelations
import CnLaw.Semantics.Shared.Qualifiers

namespace CnLaw.Semantics.Shared

instance : CnLaw.Syntax.ReviewDomain (CnLaw.LegalModel.TemporalConcept ActionVocabulary.Action) :=
  ⟨"action", "动作", "Action", none⟩

@[deprecated CnLaw.Syntax.ActorScopeReading (since := "2026-05-22")]
abbrev ActorScopeReading := CnLaw.Syntax.ActorScopeReading

@[deprecated CnLaw.Syntax.ActorScopeReading.proposal (since := "2026-05-22")]
abbrev ActorScopeReading.proposal := @CnLaw.Syntax.ActorScopeReading.proposal

@[deprecated CnLaw.Syntax.actorScopeWord (since := "2026-05-22")]
abbrev actorScopeWord := @CnLaw.Syntax.actorScopeWord

end CnLaw.Semantics.Shared
