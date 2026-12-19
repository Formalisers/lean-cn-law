import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«023-ProfessionalTalent»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.ProfessionalTalent

private def sentences := article23.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

private def policy := developTalent.model.expected
#guard policy.modality == .duty
#guard policy.referent == policy.intellectuals
#guard policy.referent != developTalent.professionals
#guard developTalent.conditions != developTalent.role

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    let rs := sentences.filter (fun row => row.source.provision.edition == ref.key)
    (sourceAt? ref 23 1).any fun src =>
      !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

private def onlyProfessional (id : ObjectId) : FactStatus :=
  if id == developTalent.professionals then .established else .negated

#guard (talentRoleFor none onlyProfessional).toOption ==
  some (developTalent.modernization, developTalent.role, .negated)
#guard (talentRoleFor (some `professionalsAndIntellectuals) onlyProfessional).toOption ==
  some (developTalent.modernization, developTalent.role, .established)
#guard (talentRoleFor (some `unknown) onlyProfessional).toOption.isNone
#guard policy.trainingFor .established developTalent.state onlyProfessional
   (fun id => if id == developTalent.service then .undetermined else .negated)
  == (.undetermined, developTalent.train)
#guard ["专业人才", "知识分子"].all (fun word =>
  developTalent.termEntries.any (fun occ => occ.declaresTerm && occ.spelling == word))

#guard policy.enablingRole ==
  (developTalent.enable, developTalent.conditions, developTalent.exercise, developTalent.role)

private def trainedPerson : ObjectId := ⟨"case.professional"⟩
#guard developTalent.trainingOn .established developTalent.state trainedPerson
  (fun candidate category facet =>
    if candidate == trainedPerson && category == developTalent.professionals &&
      facet == developTalent.professionalCharacter then .established else .negated)
  (fun candidate action target =>
    if candidate == trainedPerson && action == developTalent.service &&
      target == developTalent.serviceObject then .undetermined else .negated)
  == (.undetermined, developTalent.train)
#guard developTalent.expansionRole.2.2 == developTalent.intellectuals
#guard developTalent.modernizationScope.subject == developTalent.role
