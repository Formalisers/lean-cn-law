import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«046-EducationRights»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.EducationRights

private def sentences := article46.reviewProjection.sentences
private def national := CnLawNational.N.Constitution.S001.i_108.rules ++ CnLawNational.N.Constitution.S001.i_109.rules
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)

private def education := educationOfCitizens.model.expected.educationRule
private def cultivation := cultivateFullDevelopment.model.expected.cultivationRule
private def dimension := cultivateFullDevelopment.model.expected.coversDimension
-- The independent data groups the first sentence under a right; the exact
-- original explicitly includes a duty as well.
#guard national.map (·.kind) == [.right, cultivation.effect.1]
#guard education.effect.1 == [.right, .duty]
#guard education.activeStatus (.established, fun k =>
  if k == educationOfCitizens.citizen then .established else .negated) == .established
#guard education.activeStatus (.established, fun _ => .undetermined) == .undetermined
#guard education.activeStatus (.established, fun _ => .negated) == .negated

private def student : ObjectId := ⟨"article46.case.student"⟩
private def observedEducation (person : ObjectId) (status : FactStatus) :=
  educationOfCitizens.educationReceivedBy person (fun actual role content =>
    if actual == student && role == educationOfCitizens.citizen &&
      content == educationOfCitizens.education then status else .undetermined)
#guard [.established, .negated, .undetermined].all (fun status =>
  observedEducation student status == status &&
  education.activeStatus (.established, fun key =>
    if key == educationOfCitizens.citizen then .established else .negated) == .established)
#guard observedEducation ⟨"article46.case.other"⟩ .established == .undetermined

private def state (id : OrgId) : FactStatus :=
  if id == cultivateFullDevelopment.state then .established else .negated
#guard [cultivateFullDevelopment.youth, cultivateFullDevelopment.adolescents,
    cultivateFullDevelopment.children].all (fun ageGroup =>
  cultivation.activeStatus (.established, state, fun k =>
    if k == ageGroup then .established else .negated) == .established)
#guard cultivation.activeStatus (.established, state, fun _ => .undetermined) == .undetermined
#guard cultivation.activeStatus (.established, state, fun _ => .negated) == .negated
#guard cultivation.activeStatus (.established, fun _ => .negated, fun _ => .established) == .negated

#guard cultivation.effect.2.2.2.eraseDups.length == 3
#guard cultivation.effect.2.2.2.all (fun kind => dimension kind (fun _ => .negated) == .established)
#guard dimension ⟨"not-enumerated"⟩ (fun _ => .undetermined) == .undetermined
#guard dimension ⟨"not-enumerated"⟩ (fun _ => .negated) == .negated
#guard dimension ⟨"separately-evidenced"⟩ (fun _ => .established) == .established
#print axioms cultivateFullDevelopment.coversDimension

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  row.tree.constituentSpans.any fun audience =>
    spanText row audience.span == "青年、少年、儿童" &&
    row.tree.constituentSpans.any (fun development =>
      spanText row development.span == "在品德、智力、体质等方面全面发展" &&
        development.parent == audience.parent)


private def markerUnder (row : SentenceProjection) (phrase marker : String) : Bool :=
  row.tree.constituentSpans.any fun parent =>
    parent.phrase && spanText row parent.span == phrase &&
    row.tree.constituentSpans.any (fun child =>
      !child.phrase && spanText row child.span == marker && child.parent == some parent.id)

#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  markerUnder row "受教育的" "的" && markerUnder row "受教育的权利和义务" "和" &&
  row.tree.constituentSpans.any (fun subjectMatter =>
    spanText row subjectMatter.span == "受教育的" && subjectMatter.parent.isSome &&
    ["权利", "义务"].all (fun label => row.tree.constituentSpans.any (fun node =>
      spanText row node.span == label && node.parent == subjectMatter.parent)))

#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  markerUnder row "青年、少年、儿童" "、" &&
  markerUnder row "品德、智力、体质等方面" "、" &&
  markerUnder row "在品德、智力、体质等方面" "在"
