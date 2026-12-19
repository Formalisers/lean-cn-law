import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»

/-!
# 宪法第二章：受教育的权利义务和全面发展

第一款并列规定公民受教育的权利和义务。第二款规定国家培养青年、
少年、儿童全面发展，列举品德、智力、体质三个方面；不因「等」把
未核实的方面直接纳入，也不以第二款对象限制第一款的公民。
-/
namespace CnLaw.Semantics.Constitution.EducationRights

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.Education

formalized_article article46
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民有受教育的权利和义务。
  | S educationOfCitizens source 46 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民
    | NOUN
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model_word citizen : ObjectId := protectListedOwnership.citizen =>
              { explanation := "第一款适用公民，不限于第二款的青年、少年和儿童。",
                value := .term citizen }
    -- AI 层级原文：动词短语｜有受教育的权利和义务
    | VERB
      | VERB "有" =>
          model_word qualifies : (FactStatus → FactStatus → FactStatus) := FactStatus.and =>
            { explanation := "同一公民身份是两项规范共同的适用范围。", value := .term qualifies }
      -- AI 层级原文：名词短语｜受教育的权利和义务
      | NOUN
        -- AI 层级原文：动词短语·修饰｜受教育的
        | VERB .adjunction
          | AUX "受" =>
              model_word receives : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                PropertyAttribution.mk =>
                { explanation := "公民是接受教育的一方，不是提供教育的一方。", value := .term receives }
          | NOUN "教育" =>
              model_word education : ObjectId := developEducation.educationDomain =>
                { explanation := "复用第十九条教育领域；此处是公民接受教育。",
                  value := .term education }
          | PART "的" []
        | NOUN "权利" =>
            model_word educationRight : NKind := .right =>
              { explanation := "确认公民有受教育的权利。", value := .term educationRight }
        | CCONJ "和" []
        | NOUN "义务" .conj =>
            model_word educationDuty : NKind := .duty =>
              { explanation := "同时规定受教育义务，不在本句确定具体学段和处罚。",
                value := .term educationDuty }
      , { formalization := fun node =>
            model_phrase root_field receivingEducation : (PropertyAttribution ObjectId ObjectId) :=
              (educationOfCitizens.receives educationOfCitizens.citizen educationOfCitizens.education) =>
            model_phrase root_field educationRule :
              (CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus))
                (List NKind × ObjectId) FactStatus) :=
              { applies := fun (scope, evidence) =>
                  educationOfCitizens.qualifies scope (evidence receivingEducation.subject)
                blocked := fun _ => .negated
                effect := ([educationOfCitizens.educationRight, educationOfCitizens.educationDuty],
                  receivingEducation.property) } =>
            model_phrase educationReceivedBy :
              (ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun person evidence =>
                evidence person receivingEducation.subject receivingEducation.property) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家培养青年、少年、儿童在品德、智力、体质等方面全面发展。
  | S cultivateFullDevelopment source 46 "2"
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "是本款的义务主体，不直接指定某一学校或机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜培养青年、少年、儿童在品德、智力、体质等方面全面发展
    | VERB
      | VERB "培养" =>
          model_word cultivation : NKind := .duty =>
            { explanation := "确认全面培养的国家职责，不由本款推定实际培养结果。",
              value := .term cultivation }
      -- AI 层级原文：名词短语｜青年、少年、儿童
      | NOUN
        | NOUN "青年" =>
            model_word youth : ObjectId := ⟨"cn.constitution.art46.youth"⟩ =>
              { explanation := "并列对象之一；本条不设具体年龄阈值。", value := .term youth }
        | PUNCT "、" []
        | NOUN "少年" .conj =>
            model_word adolescents : ObjectId := ⟨"cn.constitution.art46.adolescents"⟩ =>
              { explanation := "并列对象之一，不要求还属于青年或儿童。", value := .term adolescents }
        | PUNCT "、" []
        | NOUN "儿童" .conj =>
            model_word children : ObjectId := ⟨"cn.constitution.art46.children"⟩ =>
              { explanation := "并列对象之一；具体资格按适用依据核对。", value := .term children }
      -- AI 层级原文：动词短语｜在品德、智力、体质等方面全面发展
      | VERB
        -- AI 层级原文：名词短语｜在品德、智力、体质等方面
        | NOUN .advmod
          | ADP "在" =>
              model_word withinDimensions : (List ObjectId → ObjectId → Bool) := List.contains =>
                { explanation := "限定全面发展的方面；列举之外仍要另核依据。", value := .term withinDimensions }
          -- AI 层级原文：名词短语｜品德、智力、体质等方面
          | NOUN
            | NOUN "品德" =>
                model_word character : ObjectId := ⟨"cn.constitution.art46.character"⟩ =>
                  { explanation := "列举方面之一。", value := .term character }
            | PUNCT "、" []
            | NOUN "智力" .conj =>
                model_word intellect : ObjectId := ⟨"cn.constitution.art46.intellect"⟩ =>
                  { explanation := "列举方面之一，不替代品德和体质。", value := .term intellect }
            | PUNCT "、" []
            | NOUN "体质" .conj =>
                model_word physical : ObjectId := ⟨"cn.constitution.art46.physical"⟩ =>
                  { explanation := "列举方面之一。", value := .term physical }
            | PART "等" =>
                model_word openDimensions : (Bool → FactStatus → FactStatus) :=
                  (fun listed additional => if listed then .established else additional) =>
                  { explanation := "列举非穷尽；未列事项须另有依据，不能自动纳入。",
                    value := .term openDimensions }
            | NOUN "方面" =>
                model_word aspects : ObjectId := ⟨"cn.constitution.art46.dimensions"⟩ =>
                  { explanation := "整个并列组共同限定全面发展。", value := .term aspects }
        | ADV "全面" =>
            model_word comprehensive : ObjectId := ⟨"cn.constitution.art46.comprehensive"⟩ =>
              { explanation := "并列方面不互相排斥，也不能用一项取代另外两项。",
                value := .term comprehensive }
        | VERB "发展" =>
            model_word development : ObjectId := ⟨"cn.constitution.art46.development"⟩ =>
              { explanation := "培养的目标，不等于已达到某项发展指标。",
                value := .term development }
      , { formalization := fun node =>
            model_phrase root_field cultivationRule :
              (CnLaw.RulePair.Rule (FactStatus × (OrgId → FactStatus) × (ObjectId → FactStatus))
                (NKind × ObjectId × ObjectId × List ObjectId) FactStatus) :=
              { applies := fun (scope, actor, evidence) =>
                  let covered := (evidence cultivateFullDevelopment.youth).or
                    ((evidence cultivateFullDevelopment.adolescents).or (evidence cultivateFullDevelopment.children))
                  scope.and ((actor cultivateFullDevelopment.state).and covered)
                blocked := fun _ => .negated
                effect := (cultivateFullDevelopment.cultivation, cultivateFullDevelopment.development,
                  cultivateFullDevelopment.comprehensive,
                  [cultivateFullDevelopment.character, cultivateFullDevelopment.intellect,
                   cultivateFullDevelopment.physical]) } =>
            model_phrase root_field coversDimension :
              (ObjectId → (ObjectId → FactStatus) → FactStatus) :=
              (fun candidate evidence =>
                cultivateFullDevelopment.openDimensions
                  (cultivateFullDevelopment.withinDimensions cultivationRule.effect.2.2.2 candidate)
                  (evidence candidate)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EducationRights

/- CNLAW-EMBEDDED-TESTS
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
CNLAW-END-TESTS -/
