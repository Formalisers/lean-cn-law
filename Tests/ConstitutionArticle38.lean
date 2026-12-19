import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«038-PersonalityDignity»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.PersonalityDignity

private def sentences := article38.reviewProjection.sentences

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (fun row =>
  row.source.quotation == "中华人民共和国公民的人格尊严不受侵犯。" ||
    row.source.quotation == "禁止用任何方法对公民进行侮辱、诽谤和诬告陷害。")
#guard (sentences.filter (·.source.quotation == "中华人民共和国公民的人格尊严不受侵犯。")).length == 6
#guard (sentences.filter (·.source.quotation == "禁止用任何方法对公民进行侮辱、诽谤和诬告陷害。")).length == 6

private def knownCitizen : FactStatus × FactStatus × FactStatus :=
  (.established, .established, .established)
private def missingNationality : FactStatus × FactStatus × FactStatus :=
  (.established, .established, .undetermined)
private def noNationality : FactStatus × FactStatus × FactStatus :=
  (.established, .established, .negated)

private def right := dignityInviolable.model.expected.protection
#guard right.effect == (.right, dignityInviolable.dignity)
#guard right.activeStatus (.established, knownCitizen) == .established
#guard right.activeStatus (.established, missingNationality) == .undetermined
#guard right.activeStatus (.established, noNationality) == .negated

private def ban := prohibitedDignityActs.model.expected.prohibition
private def evidenceOnly (act : ObjectId) (status : FactStatus) : ObjectId → FactStatus :=
  fun id => if act == id then status else .negated

#guard ban.effect.1 == .prohibition
#guard ban.effect.2.length == 3
#guard ban.effect.2.eraseDups.length == 3
#guard ban.effect.2.all (fun act =>
  ban.activeStatus (.established, .established, evidenceOnly act .established) == .established &&
  ban.activeStatus (.established, .established, evidenceOnly act .negated) == .negated &&
  ban.activeStatus (.established, .established, evidenceOnly act .undetermined) == .undetermined &&
  ban.activeStatus (.established, .undetermined, evidenceOnly act .established) == .undetermined &&
  ban.activeStatus (.established, .negated, evidenceOnly act .established) == .negated)
#guard ban.activeStatus (.established, .established,
  evidenceOnly ⟨"not-an-enumerated-act"⟩ .established) == .negated
#guard dignityInviolable.termEntries.any (fun row => row.declaresTerm && row.spelling == "人格尊严")


private def subject : ObjectId := ⟨"subject"⟩
private def other : ObjectId := ⟨"other"⟩
private def event : ObjectId := ⟨"event"⟩
private def secondEvent : ObjectId := ⟨"second-event"⟩

private def ask (atDay : Nat) (act victim : ObjectId) : FactStatus :=
  prohibitedDignityActs.prohibitAt Nat atDay act victim .established
    (fun _ _ => .established)
    (fun day person _ _ _ =>
      if day == 4 && person == subject then .established else .undetermined)
    (fun day focus person kind =>
      if day == 4 && focus == event && person == subject && kind == prohibitedDignityActs.insult
      then .established else .negated)

#guard ask 4 event subject == .established
#guard ask 4 secondEvent subject == .negated
#guard ask 5 event subject == .negated
#guard ask 4 event other == .negated
#guard prohibitedDignityActs.prohibitAt Nat 4 event other .established
    (fun _ _ => .established) (fun _ person _ _ _ =>
      if person == subject then .established else .undetermined)
    (fun _ _ _ kind => evidenceOnly prohibitedDignityActs.insult .established kind) == .undetermined

-- Check both current-edition rules against the independently generated national corpus.
private def national := CnLawNational.N.Constitution.S001.i_92.rules
#guard national.map (·.quote) ==
  ((sentences.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation))
#guard national.map (·.kind) == [right.effect.1, ban.effect.1]
#guard national.all (fun r => r.cond.isEmpty && r.exc.isEmpty)

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString

#guard (sentences.filter (·.source.quotation.startsWith "禁止")).all fun row =>
  row.tree.constituentSpans.any fun means =>
    spanText row means.span == "用任何方法" && means.parent.isSome &&
    row.tree.constituentSpans.any (fun target =>
      spanText row target.span == "对公民" && target.parent == means.parent) &&
    row.tree.constituentSpans.any (fun acts =>
      spanText row acts.span == "侮辱、诽谤和诬告陷害" && acts.parent == means.parent)

#print axioms prohibitedDignityActs.prohibitAt
#print axioms article38.reviewProjection
#guard prohibitedDignityActs.termEntries.any (fun row => !row.declaresTerm && row.spelling == "公民")
