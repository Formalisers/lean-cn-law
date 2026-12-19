import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«047-CreativeFreedom»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.CreativeFreedom
private def sentences := article47.reviewProjection.sentences
private def national := CnLawNational.N.Constitution.S001.i_110.rules
private def freedom := culturalFreedoms.model.expected.freedomRule
private def support := encourageCreativeWork.model.expected.supportRule

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard national.map (·.kind) == [freedom.effect.1, support.effect.1]
#guard freedom.effect.2.eraseDups.length == 3
#guard support.effect.2.2.eraseDups.length == 2
#guard support.effect.2.2 == [encourageCreativeWork.encouragement, encourageCreativeWork.assistance]

private def one (x : ObjectId) (s : FactStatus := .established) (y : ObjectId) : FactStatus :=
  if x == y then s else .negated
private def state (id : OrgId) : FactStatus :=
  if id == encourageCreativeWork.state then .established else .negated
private def citizenAndCreative (kind : ObjectId) : FactStatus :=
  if kind == encourageCreativeWork.holder || kind == encourageCreativeWork.creative then .established else .negated
private def supportsBenefit (status : FactStatus) (r beneficiary : ObjectId) : FactStatus :=
  if r == encourageCreativeWork.benefit && beneficiary == encourageCreativeWork.people then status else .negated

#guard freedom.activeStatus (.established, one culturalFreedoms.citizen) == .established
#guard freedom.activeStatus (.established, one culturalFreedoms.citizen .undetermined) == .undetermined
#guard freedom.activeStatus (.established, one encourageCreativeWork.benefit) == .negated

#guard [encourageCreativeWork.education, encourageCreativeWork.science, encourageCreativeWork.technology,
    encourageCreativeWork.literature, encourageCreativeWork.art, encourageCreativeWork.otherUndertaking].all (fun field =>
  support.activeStatus (.established, state, citizenAndCreative, one field, supportsBenefit .established)
    == .established)
#guard support.activeStatus (.established, state, citizenAndCreative, one encourageCreativeWork.otherUndertaking .undetermined,
  supportsBenefit .established) == .undetermined
#guard support.activeStatus (.established, state, citizenAndCreative, one encourageCreativeWork.education,
  supportsBenefit .undetermined) == .undetermined
#guard support.activeStatus (.established, state, citizenAndCreative, one encourageCreativeWork.education,
  supportsBenefit .negated) == .negated
#guard support.activeStatus (.established, state, one encourageCreativeWork.holder, one encourageCreativeWork.education,
  supportsBenefit .established) == .negated

private def key : CreativeWorkKey := ⟨⟨"citizen"⟩, ⟨"work"⟩⟩
private def query (target : CreativeWorkKey) :=
  encourageCreativeWork.supportFor target .established state (fun _ => citizenAndCreative)
    (fun _ => one encourageCreativeWork.education)
    (fun k => supportsBenefit (if k == key then .established else .undetermined))
#guard query key == .established
#guard query { key with work := ⟨"other-work"⟩ } == .undetermined
#guard query { key with citizen := ⟨"other-citizen"⟩ } == .undetermined

private def otherWork : CreativeWorkKey := {key with work := ⟨"unrelated-work"⟩}
private def splitSupport (statusWork areaWork benefitWork : CreativeWorkKey) :=
  encourageCreativeWork.supportFor key .established state
    (fun observed => if observed == statusWork then citizenAndCreative else fun _ => .undetermined)
    (fun observed => if observed == areaWork then one encourageCreativeWork.education
      else fun _ => .undetermined)
    (fun observed => supportsBenefit (if observed == benefitWork then .established else .undetermined))

#guard splitSupport key key key == .established
#guard splitSupport otherWork key key == .undetermined
#guard splitSupport key otherWork key == .undetermined
#guard splitSupport key key otherWork == .undetermined

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.quotation.startsWith "国家对于")).all fun row =>
  row.tree.constituentSpans.any fun host =>
    spanText row host.span == "有益于人民的创造性工作" &&
    row.tree.constituentSpans.any (fun modifier =>
      spanText row modifier.span == "有益于人民的" && modifier.parent.isSome)
#print axioms encourageCreativeWork.supportFor
#guard encourageCreativeWork.termEntries.any (fun row => row.spelling == "文化事业" && !row.declaresTerm)
