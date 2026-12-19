import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»

/-!
# 宪法第二章：公民身份、平等和人权

国籍证据、公民身份的适用、公民平等和国家人权职责分别记录。
2004 年新增第三款，原权利义务句顺移而未改，不把人权职责限制为公民专属。
-/
namespace CnLaw.Semantics.Constitution.CitizenshipAndRights

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article33
  retained_from .enacted1982
  locate_sources CnLaw.Generated.Constitution.RetainedParagraphs.sentenceIndex
  where
  -- AI 层级原文：句子｜凡具有中华人民共和国国籍的人都是中华人民共和国公民。
  | S defineCitizenship source 33 "1"
    -- AI 层级原文：名词短语｜凡具有中华人民共和国国籍的人
    | NOUN
      | ADV "凡"
      -- AI 层级原文：动词短语·修饰｜具有中华人民共和国国籍的
      | VERB .adjunction
        | VERB "具有" =>
            model_word hasNationality : ObjectId := ⟨"cn.constitution.art33.holdsNationality"⟩ =>
              { explanation := "只以同一人的有效国籍作为本款认定的关系。", value := .term hasNationality }
        -- AI 层级原文：名词短语｜中华人民共和国国籍
        | NOUN
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm =>
                model_word nationalityState : OrgId := stateNature.subject.id =>
                  { explanation := "国籍判断的所属国家。", value := .term nationalityState }
          | NOUN "国籍" export_term nationalityTerm =>
              model_word nationality : ObjectId := ⟨"cn.constitution.nationality"⟩ =>
                { explanation := "此处以中华人民共和国为所属国家；本条不规定如何取得或丧失。", value := .term nationality }
        | PART "的"
      | NOUN "人" =>
          model_word person : ObjectId := ⟨"cn.constitution.art33.person"⟩ =>
            { explanation := "被分类者为人；不是依机关、团体或其他对象核证。", value := .term person }
    -- AI 层级原文：动词短语｜都是中华人民共和国公民
    | VERB
      | ADV "都"
      | AUX "是"
      -- AI 层级原文：名词短语｜中华人民共和国公民
      | NOUN
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model_word citizenClass : ObjectId := protectListedOwnership.citizen =>
                { explanation := "原有公民标识在这里取得国籍定义，不另造同名类别。", value := .term citizenClass }
      , { description := "国籍已证成即可依本定义确认公民身份；缺乏国籍资料不证明没有国籍，也不由本句确定取得或丧失程序。未通过本定义确认不是反向认定非公民。",
          formalization := fun node =>
            model_phrase root_field recognition :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, isPerson, hasNationality) => inScope.and (isPerson.and hasNationality)
                blocked := fun _ => .negated
                effect := .definition } =>
            model_phrase root_field recognizeFrom :
              (OrgId → ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun country category inScope evidence =>
                if country == defineCitizenship.nationalityState && category == defineCitizenship.citizenClass then
                  defineCitizenship.recognition.activeStatus
                    (inScope, evidence defineCitizenship.person, evidence defineCitizenship.nationality)
                else .negated) =>
            model_phrase recognizeAt :
              ((Time : Type) → Time → ObjectId → FactStatus → (ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → OrgId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun _ instant who scope classify nationalityRecord =>
                recognition.activeStatus (scope, classify who defineCitizenship.person,
                  nationalityRecord instant who defineCitizenship.nationalityState
                    defineCitizenship.hasNationality defineCitizenship.nationality)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜中华人民共和国公民在法律面前一律平等。
  | S equalBeforeLaw source 33 "2"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word equalityCitizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "复用第十三条的公民类别，身份判断依第一款。", value := .term equalityCitizen }
    -- AI 层级原文：形容词短语｜在法律面前一律平等
    | ADJ
      -- AI 层级原文：介词短语·修饰｜在法律面前
      | ADP .adjunction
        | ADP "在"
        -- AI 层级原文：名词短语｜法律面前
        | NOUN
          | NOUN "法律" =>
              model_word lawContext : ObjectId := constitutionalSupremacy.nationalLaw =>
                { explanation := "平等的语境是法律，不代替核查具体待遇。", value := .term lawContext }
          | NOUN "面前" =>
              model_word legalTreatment : ObjectId := ⟨"cn.constitution.art33.legalTreatment"⟩ =>
                { explanation := "说明平等适用的法律语境，不等同于个案待遇已经相同。", value := .term legalTreatment }
      | ADV "一律"
      | ADJ "平等" =>
          model_word equalityKind : ObjectId := ⟨"cn.constitution.art33.equalBeforeLaw"⟩ =>
            { explanation := "法律面前的平等，不由条文推出个案待遇已经相同。", value := .term equalityKind }
      , { description := "确认公民在法律面前的平等保障，不从形式分类反推具体待遇已经相同。",
          formalization := fun node =>
            model_phrase root_field equality :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, citizen) => inScope.and citizen
                blocked := fun _ => .negated
                effect := .right } =>
            model_phrase root_field equalityFor :
              (ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun kind inScope evidence =>
                if kind == equalBeforeLaw.equalityKind then
                  equalBeforeLaw.equality.activeStatus (inScope, evidence equalBeforeLaw.equalityCitizen)
                else .negated) =>
            model_phrase equalityInLegalContext :
              (ObjectId → ObjectId → FactStatus → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun who context scope classify legalContext =>
                equalityFor equalBeforeLaw.equalityKind
                  (scope.and (legalContext context equalBeforeLaw.lawContext equalBeforeLaw.legalTreatment))
                  (classify who)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家尊重和保障人权。
  | S respectHumanRights source 33 "3" retained_from .amended2004
    | NOUN "国家" =>
        model_word responsibleState : OrgId := stateNature.subject.id =>
          { explanation := "两项人权职责的共同主体，不指称特定救济机关。", value := .term responsibleState }
    -- AI 层级原文：动词短语｜尊重和保障人权
    | VERB
      -- AI 层级原文：动词短语｜尊重和保障
      | VERB
        | VERB "尊重" =>
            model_word respect : ObjectId := ⟨"cn.constitution.art33.respectHumanRights"⟩ =>
              { explanation := "国家负有独立的尊重职责。", value := .term respect }
        | CCONJ "和"
        | VERB "保障" .conj =>
            model_word protect : ObjectId := ⟨"cn.constitution.art33.protectHumanRights"⟩ =>
              { explanation := "国家负有独立的保障职责。", value := .term protect }
      | NOUN "人权" export_term humanRightsTerm =>
          model_word humanRight : ObjectId := ⟨"cn.constitution.humanRights"⟩ =>
            { explanation := "国家尊重和保障的对象，不附加公民身份条件。", value := .term humanRight }
      , { description := "国家同时负有尊重、保障职责；本款主语与对象不含国籍条件，也不直接列举个案救济。",
          formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, humanRight, respect, protect) =>
                  inScope.and (humanRight.and (respect.or protect))
                blocked := fun _ => .negated
                effect := .duty } =>
            model_phrase root_field responsibility :
              (OrgId → ObjectId → FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun who action inScope evidence =>
                if who == respectHumanRights.responsibleState && (action == respectHumanRights.respect ||
                    action == respectHumanRights.protect)
                then inScope.and (evidence respectHumanRights.humanRight)
                else .negated) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜任何公民享有宪法和法律规定的权利，同时必须履行宪法和法律规定的义务。
  | S rightsAndDuties source 33 "3"
    -- AI 层级原文：名词短语｜任何公民
    | NOUN
      | DET "任何"
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word entitledCitizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "复用第十三条的公民类别，身份判断依第一款。", value := .term entitledCitizen }
    -- AI 层级原文：动词短语｜享有宪法和法律规定的权利，同时必须履行宪法和法律规定的义务
    | VERB
      -- AI 层级原文：动词短语｜享有宪法和法律规定的权利
      | VERB
        | VERB "享有" =>
            model_word enjoy : ObjectId := ⟨"cn.constitution.art33.enjoyRight"⟩ =>
              { explanation := "权利分支，不以前已履行义务为前提。", value := .term enjoy }
        -- AI 层级原文：名词短语｜宪法和法律规定的权利
        | NOUN
          -- AI 层级原文：动词短语·修饰｜宪法和法律规定的
          | VERB .adjunction
            -- AI 层级原文：名词短语｜宪法和法律
            | NOUN
              | NOUN "宪法" =>
                  use_term constitutionalSupremacy.constitutionTerm => ClauseTree.writtenToken .NOUN spelling
              | CCONJ "和"
              | NOUN "法律" .conj =>
                  use_term constitutionalSupremacy.nationalLawTerm => ClauseTree.writtenToken .NOUN spelling
            | VERB "规定" =>
                model_word rightPrescription : ObjectId := ⟨"cn.constitution.art33.rightPrescription"⟩ =>
                  { explanation := "核实所主张权利的具体规定。", value := .term rightPrescription }
            | PART "的"
          | NOUN "权利" =>
              model_word sourcedRight : ObjectId := ⟨"cn.constitution.art33.sourcedRight"⟩ =>
                { explanation := "权利的依据须分别查证，不将履行义务当作前提。", value := .term sourcedRight }
        , { formalization := fun node =>
              model_phrase root_field right :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, citizen, sourcedRight) => inScope.and (citizen.and sourcedRight)
                  blocked := fun _ => .negated
                  effect := .right } =>
              model_phrase root_field rightFor :
                (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
                (fun inScope evidence =>
                  rightsAndDuties.right.activeStatus
                    (inScope, evidence rightsAndDuties.entitledCitizen,
                      evidence rightsAndDuties.sourcedRight)) =>
              model_phrase rightFrom :
                (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
                (fun scope person claim classify basis =>
                  right.activeStatus (scope, classify person rightsAndDuties.entitledCitizen,
                    basis person claim rightsAndDuties.enjoy rightsAndDuties.rightPrescription)) => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜同时必须履行宪法和法律规定的义务
      | VERB .conj
        | ADV "同时"
        | AUX "必须"
        | VERB "履行" =>
            model_word perform : ObjectId := ⟨"cn.constitution.art33.performDuty"⟩ =>
              { explanation := "义务分支，不以享有一项具体权利为前提。", value := .term perform }
        -- AI 层级原文：名词短语｜宪法和法律规定的义务
        | NOUN
          -- AI 层级原文：动词短语·修饰｜宪法和法律规定的
          | VERB .adjunction
            -- AI 层级原文：名词短语｜宪法和法律
            | NOUN
              | NOUN "宪法" =>
                  use_term constitutionalSupremacy.constitutionTerm => ClauseTree.writtenToken .NOUN spelling
              | CCONJ "和"
              | NOUN "法律" .conj =>
                  use_term constitutionalSupremacy.nationalLawTerm => ClauseTree.writtenToken .NOUN spelling
            | VERB "规定" =>
                model_word dutyPrescription : ObjectId := ⟨"cn.constitution.art33.dutyPrescription"⟩ =>
                  { explanation := "核实义务的具体规定，与权利依据分别核对。", value := .term dutyPrescription }
            | PART "的"
          | NOUN "义务" =>
              model_word sourcedDuty : ObjectId := ⟨"cn.constitution.art33.sourcedDuty"⟩ =>
                { explanation := "义务的依据须分别查证，不将享有权利当作前提。", value := .term sourcedDuty }
        , { description := "「同时」连接同一主体的两类规范，不把先履行义务设为享有权利的条件。",
            formalization := fun node =>
              model_phrase root_field duty :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, citizen, sourcedDuty) => inScope.and (citizen.and sourcedDuty)
                  blocked := fun _ => .negated
                  effect := .duty } =>
              model_phrase root_field dutyFor :
                (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
                (fun inScope evidence =>
                  rightsAndDuties.duty.activeStatus
                    (inScope, evidence rightsAndDuties.entitledCitizen,
                      evidence rightsAndDuties.sourcedDuty)) =>
              model_phrase dutyFrom :
                (FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
                (fun scope person act classify basis =>
                  duty.activeStatus (scope, classify person rightsAndDuties.entitledCitizen,
                    basis person act rightsAndDuties.perform rightsAndDuties.dutyPrescription)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CitizenshipAndRights

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.CitizenshipAndRights

private def sentences := article33.reviewProjection.sentences
#guard sentences.length == 20
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
private def rights := sentences.filter (·.legacyDeclarationKey == `rightsAndDuties)
#guard rights.map (·.source.provision.paragraph) == ["3", "3", "3", "3", "4", "4"]
#guard ((sentences.filter (·.legacyDeclarationKey == `respectHumanRights)).map (·.source.provision.edition))
  == ["2004-03-14", "2018-03-11"]

#guard defineCitizenship.model.expected.recognition.effect == .definition
#guard defineCitizenship.model.expected.recognition.activeStatus (.established, .established, .undetermined)
  == .undetermined
#guard equalBeforeLaw.model.expected.equality.effect == .right
#guard equalBeforeLaw.model.expected.equality.activeStatus (.established, .established) == .established

#guard respectHumanRights.model.expected.protection.effect == .duty
#guard respectHumanRights.model.expected.protection.activeStatus (.established, .established, .established, .negated)
  == .established
#guard respectHumanRights.model.expected.protection.activeStatus (.established, .established, .negated, .established)
  == .established
#guard rightsAndDuties.model.expected.right.activeStatus (.established, .established, .established)
  == .established
#guard rightsAndDuties.model.expected.duty.activeStatus (.established, .established, .undetermined)
  == .undetermined

open CnLaw.Objects

#guard sentences.all (fun row =>
  ((CnLaw.Semantics.Constitution.editionFamily.namedReferences.find?
      (·.reference.key == row.source.provision.edition)) >>= fun version =>
    CnLaw.Generated.Constitution.RetainedParagraphs.sourceAt? version.reference 33
      (row.source.provision.paragraph.toNat!)).any
        (·.quotation == row.source.quotation))

#guard defineCitizenship.termEntries.any (fun row => !row.declaresTerm && row.spelling == "公民")
#guard defineCitizenship.termEntries.any (fun row => row.declaresTerm && row.spelling == "国籍")
#guard respectHumanRights.termEntries.any (fun row => row.declaresTerm && row.spelling == "人权")

private def recognition := defineCitizenship.model.expected.recognizeFrom
#guard recognition defineCitizenship.nationalityState defineCitizenship.citizenClass .established
  (fun _ => .established) == .established
#guard recognition defineCitizenship.nationalityState defineCitizenship.citizenClass .established
  (fun key => if key == defineCitizenship.nationality then .undetermined else .established) == .undetermined
#guard recognition ⟨"not-PRC"⟩ defineCitizenship.citizenClass .established
  (fun _ => .established) == .negated

private def responsibility := respectHumanRights.model.expected.responsibility
#guard responsibility respectHumanRights.responsibleState respectHumanRights.respect .established
  (fun key => if key == respectHumanRights.humanRight then .established else .negated) == .established
#guard responsibility respectHumanRights.responsibleState respectHumanRights.protect .established
  (fun key => if key == respectHumanRights.humanRight then .undetermined else .established) == .undetermined
#guard responsibility respectHumanRights.responsibleState ⟨"other-act"⟩ .established
  (fun _ => .established) == .negated

private def paired := rightsAndDuties.model.expected
#guard paired.rightFor .established
  (fun key => if key == rightsAndDuties.sourcedDuty then .negated else .established) == .established
#guard paired.dutyFor .established
  (fun key => if key == rightsAndDuties.sourcedRight then .negated else .established) == .established

private def recognizedPerson : ObjectId := ⟨"case.person"⟩
private def otherPerson : ObjectId := ⟨"case.other-person"⟩
private def datedCitizenship (certified : ObjectId) (atTime : Nat) (status : FactStatus) :=
  defineCitizenship.recognizeAt Nat 2018 recognizedPerson .established
    (fun id kind => if id == recognizedPerson && kind == defineCitizenship.person then .established else .negated)
    (fun time person nation relation category =>
      if time == atTime && person == certified && nation == defineCitizenship.nationalityState &&
         relation == defineCitizenship.hasNationality && category == defineCitizenship.nationality then status else .undetermined)

#guard datedCitizenship recognizedPerson 2018 .established == .established
#guard datedCitizenship recognizedPerson 2017 .established == .undetermined
#guard datedCitizenship otherPerson 2018 .established == .undetermined
#guard rightsAndDuties.rightFrom .established recognizedPerson otherPerson (fun _ _ => .established)
  (fun _ _ act basis =>
    if act == rightsAndDuties.perform && basis == rightsAndDuties.dutyPrescription then .established else .undetermined)
  == .undetermined
#guard rightsAndDuties.dutyFrom .established recognizedPerson otherPerson (fun _ _ => .established)
  (fun _ _ act basis =>
    if act == rightsAndDuties.perform && basis == rightsAndDuties.dutyPrescription then .established else .undetermined)
  == .established
CNLAW-END-TESTS -/
