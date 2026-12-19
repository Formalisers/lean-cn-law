import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«039-DwellingInviolability»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.DwellingInviolability
open CnLaw.Semantics.Constitution.CitizenshipAndRights

private def sentences := article39.reviewProjection.sentences
private def protectedText := "中华人民共和国公民的住宅不受侵犯。"
private def prohibitionText := "禁止非法搜查或者非法侵入公民的住宅。"
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.quotation == protectedText)).length == 6
#guard (sentences.filter (·.source.quotation == prohibitionText)).length == 6
#guard dwellingInviolable.termEntries.any (fun row => row.declaresTerm && row.spelling == "住宅")
#guard prohibitDwellingIntrusions.termEntries.any (fun row => !row.declaresTerm && row.spelling == "住宅")

private def resident : ObjectId := ⟨"resident"⟩
private def other : ObjectId := ⟨"other-person"⟩
private def house : ObjectId := ⟨"dwelling"⟩
private def otherHouse : ObjectId := ⟨"other-dwelling"⟩
private def event : ObjectId := ⟨"event"⟩
private def otherEvent : ObjectId := ⟨"other-event"⟩
private def protection := dwellingInviolable.model.expected.protection
private def prohibition := prohibitDwellingIntrusions.model.expected.prohibition
private def holder : FactStatus × FactStatus × FactStatus := (.established, .established, .established)
#guard protection.activeStatus (.established, holder, .established) == .established
#guard protection.activeStatus (.established, holder, .undetermined) == .undetermined
#guard protection.activeStatus (.established, holder, .negated) == .negated
#guard prohibition.effect.2 == protection.effect.2

#guard dwellingInviolable.protectedAgainst.subject == dwellingInviolable.dwelling
#guard dwellingInviolable.protectedAgainst.property == dwellingInviolable.infringement

private def evaluateInfringement (place : ObjectId) (status : FactStatus) :=
  dwellingInviolable.infringementAbsentOn place (fun where_ target action =>
    if where_ == house && target == dwellingInviolable.dwelling &&
      action == dwellingInviolable.infringement then status else .undetermined)
#guard [.established, .negated, .undetermined].all (fun status =>
  evaluateInfringement house status == status.not &&
  evaluateInfringement otherHouse status == .undetermined &&
  protection.activeStatus (.established, holder, .established) == .established)


private def only (kind : ObjectId) (state : FactStatus := .established) : ObjectId → FactStatus :=
  fun k => if k == kind then state else .negated
private def applies (act unlawfulness : ObjectId) (status : FactStatus := .established) :=
  prohibition.activeStatus (.established, .established, .established, only act, only unlawfulness status)
#guard applies prohibitDwellingIntrusions.search prohibitDwellingIntrusions.unlawfulSearch == .established
#guard applies prohibitDwellingIntrusions.entry prohibitDwellingIntrusions.unlawfulEntry == .established
#guard applies prohibitDwellingIntrusions.search prohibitDwellingIntrusions.unlawfulEntry == .negated
#guard applies prohibitDwellingIntrusions.entry prohibitDwellingIntrusions.unlawfulSearch == .negated
#guard applies prohibitDwellingIntrusions.search prohibitDwellingIntrusions.unlawfulSearch .undetermined ==
  .undetermined
#guard applies prohibitDwellingIntrusions.entry prohibitDwellingIntrusions.unlawfulEntry .undetermined ==
  .undetermined

private def checkEvent (day : Nat) (e person place : ObjectId) : FactStatus :=
  prohibitDwellingIntrusions.prohibitAt Nat day e person place .established
    (fun p kind => if p == resident && kind == defineCitizenship.person then .established else .undetermined)
    (fun day p country relation nationality =>
      if day == 5 && p == resident && country == defineCitizenship.nationalityState &&
          relation == defineCitizenship.hasNationality && nationality == defineCitizenship.nationality
      then .established else .undetermined)
    (fun _ p d kind =>
      if p == resident && d == house && kind == dwellingInviolable.dwelling then .established else .negated)
    (fun _ ev d k =>
      if ev == event && d == house then only prohibitDwellingIntrusions.search .established k else .negated)
    (fun _ ev d k =>
      if ev == event && d == house then only prohibitDwellingIntrusions.unlawfulSearch .established k else .negated)
#guard checkEvent 5 event resident house == .established
#guard checkEvent 4 event resident house == .undetermined
#guard checkEvent 5 otherEvent resident house == .negated
#guard checkEvent 5 event other house == .negated
#guard checkEvent 5 event resident otherHouse == .negated

private def norm := CnLawNational.N.Constitution.S001.i_93.rules
#guard norm.map (·.quote) ==
  (sentences.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)
#guard norm.map (·.kind) == [protection.effect.1, prohibition.effect.1]
#print axioms prohibitDwellingIntrusions.prohibitAt

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString

-- In every edition, “的” belongs to the resident modifier, not to the
-- action or the dwelling head. The residence evidence is checked above.
#guard sentences.all fun row =>
  let residentModifier := if row.source.quotation == protectedText then "中华人民共和国公民的" else "公民的"
  row.tree.constituentSpans.any fun modifier =>
    modifier.phrase && modifier.parent.isSome && spanText row modifier.span == residentModifier &&
    row.tree.constituentSpans.any (fun leaf =>
      spanText row leaf.span == "的" && leaf.parent == some modifier.id) &&
    row.tree.constituentSpans.any (fun head =>
      spanText row head.span == "住宅" && head.parent == modifier.parent)

#guard (sentences.filter (·.source.quotation == prohibitionText)).all fun row =>
  row.tree.constituentSpans.any fun alternatives =>
    spanText row alternatives.span == "非法搜查或者非法侵入" && alternatives.parent.isSome &&
    row.tree.constituentSpans.any (fun target =>
      spanText row target.span == "公民的住宅" && target.parent == alternatives.parent) &&
    row.tree.constituentSpans.any (fun first =>
      spanText row first.span == "非法搜查" &&
        row.tree.constituentSpans.any (fun second =>
          spanText row second.span == "非法侵入" && second.parent == first.parent))
