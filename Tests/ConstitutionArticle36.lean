import CnLaw.Semantics.Constitution.FundamentalRightsAndDuties.ReligiousFreedom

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
