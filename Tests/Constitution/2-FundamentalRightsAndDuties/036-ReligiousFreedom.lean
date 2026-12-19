import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«036-ReligiousFreedom»

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.ReligiousFreedom

private def sentences := article36.reviewProjection.sentences
#guard sentences.length == 30
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "4")).length == 6

private def paragraphQuotations :=
  (sentences.map (fun row => (row.source.provision.paragraph, row.source.quotation))).eraseDups
#guard paragraphQuotations.length == 5
#guard paragraphQuotations.contains
  ("1", "中华人民共和国公民有宗教信仰自由。")
#guard paragraphQuotations.contains
  ("2", "任何国家机关、社会团体和个人不得强制公民信仰宗教或者不信仰宗教，不得歧视信仰宗教的公民和不信仰宗教的公民。")
#guard paragraphQuotations.contains
  ("3", "国家保护正常的宗教活动。")
#guard paragraphQuotations.contains
  ("3", "任何人不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动。")
#guard paragraphQuotations.contains
  ("4", "宗教团体和宗教事务不受外国势力的支配。")

private def first := religiousFreedom.model.expected
#guard first.entitlement.effect ==
  [⟨"cn.constitution.art36.freedomToBelieve"⟩, ⟨"cn.constitution.art36.freedomNotToBelieve"⟩]
#guard first.entitlement.activeStatus (.established, .established) == .established
#guard first.entitlement.activeStatus (.negated, .established) == .negated
#guard first.entitlement.activeStatus (.established, .negated) == .negated
#guard first.entitlement.activeStatus (.established, .undetermined) == .undetermined

private def second := coercionAndDiscrimination.model.expected
#guard second.quantified == .universal
#guard second.coercionRule.effect == .prohibition
#guard second.coercionRule.activeStatus
  (.established, .established, .established, .established, .established, .established, .established)
  == .established
#guard second.coercionRule.activeStatus
  (.established, .established, .negated, .negated, .established, .established, .negated)
  == .established
#guard second.coercionRule.activeStatus
  (.established, .negated, .negated, .negated, .established, .negated, .negated)
  == .negated
#guard second.coercionRule.activeStatus
  (.established, .established, .negated, .negated, .undetermined, .established, .negated)
  == .undetermined
#guard second.coercionRule.activeStatus
  (.negated, .established, .established, .established, .established, .established, .established)
  == .negated
#guard second.discriminationRule.effect == .prohibition
#guard second.discriminationRule.activeStatus
  (.established, .established, .established, .established, .established, .established, .established)
  == .established
#guard second.discriminationRule.activeStatus
  (.established, .negated, .established, .negated, .established, .negated, .established)
  == .established
#guard second.discriminationRule.activeStatus
  (.established, .established, .negated, .negated, .established, .negated, .negated)
  == .negated
#guard second.discriminationRule.activeStatus
  (.established, .negated, .established, .negated, .undetermined, .established, .negated)
  == .undetermined
#guard second.discriminationRule.activeStatus
  (.negated, .established, .established, .established, .established, .established, .established)
  == .negated

-- Hold scope and citizenship fixed. Every listed actor and each protected branch
-- must work alone; an all-positive example cannot detect a dropped disjunct.
private def listedActors : List (FactStatus × FactStatus × FactStatus) :=
  [(.established, .negated, .negated), (.negated, .established, .negated),
    (.negated, .negated, .established)]
private def separateBranches : List (FactStatus × FactStatus) :=
  [(.established, .negated), (.negated, .established)]

#guard listedActors.all fun (organ, group, person) =>
  separateBranches.all fun (believing, nonbelieving) =>
    second.coercionRule.activeStatus
      (.established, organ, group, person, .established, believing, nonbelieving) == .established &&
    second.discriminationRule.activeStatus
      (.established, organ, group, person, .established, believing, nonbelieving) == .established

private def thirdProtection := protectNormalReligiousActivities.model.expected
#guard thirdProtection.state ==
  CnLaw.Semantics.Constitution.StateInstitutions.stateNature.subject.id
#guard thirdProtection.protection.effect == .duty
#guard thirdProtection.protection.activeStatus (.established, .established, .established) == .established
#guard thirdProtection.protection.activeStatus (.established, .established, .negated) == .negated
#guard thirdProtection.protection.activeStatus (.established, .negated, .established) == .negated
#guard thirdProtection.protection.activeStatus (.established, .established, .undetermined) == .undetermined
#guard thirdProtection.protection.activeStatus (.negated, .established, .established) == .negated

private def thirdProhibition := prohibitReligiousAbuse.model.expected
#guard thirdProhibition.quantified == .universal
#guard thirdProhibition.abuseBan.effect == .prohibition
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .established, .established, .established, .established) == .established
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .established, .negated, .established, .negated) == .established
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .established, .negated, .negated, .established) == .established
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .established, .negated, .negated, .negated) == .negated
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .negated, .established, .established, .established) == .negated
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .established, .negated, .undetermined, .negated) == .undetermined
#guard thirdProhibition.abuseBan.activeStatus
  (.negated, .established, .established, .established, .established, .established) == .negated

-- Distinguish an excluded subject from a subject whose identity is unknown.
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .negated, .established, .established, .negated, .negated) == .negated
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .undetermined, .established, .established, .negated, .negated) == .undetermined
#guard thirdProhibition.abuseBan.activeStatus
  (.established, .established, .established, .established, .negated, .negated) == .established

private def fourth := religiousIndependence.model.expected
#guard fourth.independence.effect == .prohibition
#guard fourth.independence.activeStatus (.established, .established, .established, .established)
  == .established
#guard fourth.independence.activeStatus (.established, .established, .negated, .established)
  == .established
#guard fourth.independence.activeStatus (.established, .negated, .established, .established)
  == .established
#guard fourth.independence.activeStatus (.established, .negated, .negated, .established)
  == .negated
#guard fourth.independence.activeStatus (.established, .established, .established, .negated)
  == .negated
#guard fourth.independence.activeStatus (.established, .established, .established, .undetermined)
  == .undetermined
#guard fourth.independence.activeStatus (.negated, .established, .established, .established)
  == .negated

open CnLaw.Objects

#guard sentences.all (fun row =>
  ((CnLaw.Semantics.Constitution.editionFamily.namedReferences.find?
      (·.reference.key == row.source.provision.edition)) >>= fun version =>
    CnLaw.Generated.Constitution.RetainedParagraphs.sourceAt? version.reference 36
      row.source.provision.paragraph.toNat!).any (fun source =>
        source.quotation == String.join ((sentences.filter (fun other =>
          other.source.provision.paragraph == row.source.provision.paragraph &&
          other.source.provision.edition == row.source.provision.edition)).map (·.source.quotation))))

#guard religiousFreedom.termEntries.any (fun row => !row.declaresTerm && row.spelling == "宗教信仰")
#guard coercionAndDiscrimination.termEntries.any (fun row => !row.declaresTerm && row.spelling == "社会团体")
#guard first.freedomFor religiousFreedom.belief .established (fun key =>
  if key == religiousFreedom.citizen then .established else .negated) == .established
#guard first.freedomFor religiousFreedom.belief .established (fun key =>
  if key == religiousFreedom.citizen then .undetermined else .established) == .undetermined

private def indicators (positive : List ObjectId) (key : ObjectId) : FactStatus :=
  if positive.contains key then .established else .negated
#guard second.coercionFor .established (indicators [coercionAndDiscrimination.individual,
  coercionAndDiscrimination.coercionCitizen, coercionAndDiscrimination.coercion,
  coercionAndDiscrimination.coercedNonbelief]) == .established
#guard second.coercionFor .established (indicators [coercionAndDiscrimination.individual,
  coercionAndDiscrimination.coercionCitizen, coercionAndDiscrimination.discrimination,
  coercionAndDiscrimination.coercedNonbelief]) == .negated
#guard second.discriminationFor .established (indicators [coercionAndDiscrimination.socialGroup,
  coercionAndDiscrimination.nonreligiousCitizen, coercionAndDiscrimination.discrimination,
  coercionAndDiscrimination.discriminatedNonbelief]) == .established
#guard thirdProtection.protectionFor protectNormalReligiousActivities.state .established
  (fun key => if key == protectNormalReligiousActivities.normal then .undetermined else .established)
  == .undetermined
#guard thirdProhibition.abuseFor .established
  (indicators [prohibitReligiousAbuse.person, prohibitReligiousAbuse.means,
    prohibitReligiousAbuse.harm, prohibitReligiousAbuse.affectedCitizen]) == .established
#guard thirdProhibition.abuseFor .established
  (indicators [prohibitReligiousAbuse.person, prohibitReligiousAbuse.disruption]) == .negated
#guard fourth.independenceFor .established
  (indicators [religiousIndependence.religiousAffair, religiousIndependence.foreignForce]) == .negated
#guard fourth.independenceFor .established (fun key =>
  if key == religiousIndependence.domination then .undetermined else .established) == .undetermined

private def witnessActor : ObjectId := ⟨"case.actor"⟩
private def witnessTarget : ObjectId := ⟨"case.target"⟩
private def witnessActivity : ObjectId := ⟨"case.activity"⟩
private def otherActivity : ObjectId := ⟨"case.other-activity"⟩

private def protectionQueries (normal actual : FactStatus) (actualTarget : ObjectId) :
    FactStatus × FactStatus :=
  let duty := protectNormalReligiousActivities.protectionOn
    protectNormalReligiousActivities.state .established witnessActivity
    (fun event act domain =>
      if event == witnessActivity && act == protectNormalReligiousActivities.activity &&
        domain == protectNormalReligiousActivities.religiousDomain then .established else .negated)
    (fun event key =>
      if event == witnessActivity && key == protectNormalReligiousActivities.normal then normal else actual)
  let performed := protectNormalReligiousActivities.protectionPerformedOn
    protectNormalReligiousActivities.state witnessActivity
    (fun actor event key =>
      if actor == protectNormalReligiousActivities.state && event == actualTarget &&
        key == protectNormalReligiousActivities.protect then actual else .negated)
  (duty, performed)

-- The duty does not depend on whether protection happened, and actual
-- protection does not establish that the event falls under this duty.
private def protectionStates : List FactStatus := [.established, .negated, .undetermined]
#guard protectionStates.all (fun normal =>
  protectionStates.all (fun actual => protectionQueries normal actual witnessActivity == (normal, actual)))
#guard protectionQueries .established .established otherActivity == (.established, .negated)

private def caseAbuse (meansEvent : ObjectId) :=
  prohibitReligiousAbuse.abuseOn .established witnessActor witnessActivity (some witnessTarget)
    (fun who kind =>
      if (who == witnessActor && kind == prohibitReligiousAbuse.person) ||
        (who == witnessTarget && kind == prohibitReligiousAbuse.affectedCitizen)
      then .established else .negated)
    (fun who event method object =>
      if who == witnessActor && event == meansEvent && method == prohibitReligiousAbuse.means &&
        object == prohibitReligiousAbuse.religion then .established else .negated)
    (fun who event act kind => if who == witnessActor && event == witnessActivity &&
      act == prohibitReligiousAbuse.carryOut && kind == prohibitReligiousAbuse.activity then .established else .negated)
    (fun _ _ _ => .negated)
    (fun event who act object => if event == witnessActivity && who == witnessTarget &&
      act == prohibitReligiousAbuse.harm && object == prohibitReligiousAbuse.bodyHealth then .established else .negated)
#guard caseAbuse witnessActivity == .established
#guard caseAbuse otherActivity == .negated
#guard religiousIndependence.independenceOn .established witnessActor witnessTarget
  (fun id kind _ => if (id == witnessActor && kind == religiousIndependence.foreignForce) ||
    (id == witnessTarget && kind == religiousIndependence.religiousGroup) then .established else .negated)
  (fun _ _ _ => .undetermined) == .undetermined
