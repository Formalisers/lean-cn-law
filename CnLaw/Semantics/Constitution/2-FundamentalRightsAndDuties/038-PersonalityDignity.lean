import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

/-!
# 宪法第二章：人格尊严

两句同属第三十八条第一款。第一句确认人格尊严不受侵犯；
第二句禁止对公民实施三种分别成立的行为。「用任何方法」统摄三项，
不要求先识别手段，也不把明确不属于三项的行为认定为合法。
-/

namespace CnLaw.Semantics.Constitution.PersonalityDignity

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.CitizenshipAndRights

formalized_article article38
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国公民的人格尊严不受侵犯。
  | S dignityInviolable source 38 "1"
    -- AI 层级原文：名词短语｜中华人民共和国公民的人格尊严
    | NOUN
      -- AI 层级原文：名词短语·修饰｜中华人民共和国公民的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜中华人民共和国公民
        | NOUN
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model_word root_field citizenship :
                  (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                  defineCitizenship.model.expected.recognition =>
                  { explanation := "沿用第三十三条第一款的公民认定。",
                    value := .term citizenship }
        | PART "的"
      -- AI 层级原文：名词短语｜人格尊严
      | NOUN export_term personalityDignityTerm
        | NOUN "人格" =>
            model_word personality : ObjectId := ⟨"cn.constitution.art38.personality"⟩ =>
              { explanation := "限定为人的人格，不是第五条社会主义法制的尊严。",
                value := .term personality }
        | NOUN "尊严" =>
            model_word dignity : ObjectId := ⟨"cn.constitution.art38.personalityDignity"⟩ =>
              { explanation := "此处指公民的人格尊严，不把它缩成第二句的三种行为。",
                value := .term dignity }
        , { formalization := fun node =>
              model_phrase root_field dignityScope : (PropertyAttribution ObjectId ObjectId) :=
                ⟨dignityInviolable.dignity, dignityInviolable.personality⟩ => node }
    -- AI 层级原文：动词短语｜不受侵犯
    | VERB
      | ADV "不"
      | AUX "受"
      | VERB "侵犯" =>
          model_word rightModality : NKind := .right =>
            { explanation := "「不受侵犯」确认受保护的权利，不预判个案。",
              value := .term rightModality }
      , { formalization := fun node =>
            model_phrase root_field protection :
              (CnLaw.RulePair.Rule (FactStatus × (FactStatus × FactStatus × FactStatus))
                (NKind × ObjectId) FactStatus) :=
              { applies := fun (scope, identity) =>
                  scope.and (dignityInviolable.citizenship.activeStatus identity)
                blocked := fun _ => .negated
                effect := (dignityInviolable.rightModality, dignityInviolable.dignity) } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜禁止用任何方法对公民进行侮辱、诽谤和诬告陷害。
  | S prohibitedDignityActs source 38 "1"
    | VERB "禁止" =>
        model_word banModality : NKind := .prohibition =>
          { explanation := "禁止下列行为，不从本句推出具体处罚。", value := .term banModality }
    -- AI 层级原文：动词短语｜用任何方法对公民进行侮辱、诽谤和诬告陷害
    | VERB
      -- AI 层级原文：名词短语｜用任何方法
      | NOUN .advmod
        | ADP "用"
          , { explanation := "引出施行方式。", value := .fromSyntax }
        -- AI 层级原文：名词短语｜任何方法
        | NOUN
          | DET "任何" =>
              model_word root_field allMethods : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "任一手段都在规范范围内；手段未查明不阻断已证行为。",
                  value := .term allMethods }
          | NOUN "方法" =>
              model_word means : ObjectId := ⟨"cn.constitution.art38.means"⟩ =>
                { explanation := "三项行为共同的手段维度，不是第四种行为。",
                  value := .term means }
      -- AI 层级原文：名词短语｜对公民
      | NOUN .advmod
        | ADP "对"
          , { explanation := "引出行为对象。", value := .fromSyntax }
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model_word targetCitizenship :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                defineCitizenship.model.expected.recognition =>
                { explanation := "三项行为共同的对象是公民；所核身份是被针对者，而非行为人。",
                  value := .term targetCitizenship }
      | VERB "进行" =>
          model_word directedConduct : (FactStatus → FactStatus → FactStatus) :=
            (fun target acted => target.and acted) =>
            { explanation := "三种行为均须针对同一公民，不另设第四种行为。",
              value := .term directedConduct }
      -- AI 层级原文：名词短语｜侮辱、诽谤和诬告陷害
      | NOUN
        | VERB "侮辱" =>
            model_word insult : ObjectId := ⟨"cn.constitution.art38.insult"⟩ =>
              { explanation := "独立禁止项；具体事实是否构成侮辱须另有证据。",
                value := .term insult }
        | PUNCT "、"
        | VERB "诽谤" .conj =>
            model_word defamation : ObjectId := ⟨"cn.constitution.art38.defamation"⟩ =>
              { explanation := "独立禁止项，不以同时构成侮辱为必要条件。",
                value := .term defamation }
        | CCONJ "和"
        | VERB "诬告陷害" .conj =>
            model_word falseAccusation : ObjectId :=
              ⟨"cn.constitution.art38.falseAccusation"⟩ =>
              { explanation := "原文中为一项，不自行拆成两个独立禁项。",
                value := .term falseAccusation }
      , { description := "三项各自可成立；同一受针对者的身份和行为证据共同决定本句适用。",
          formalization := fun node =>
            model_phrase root_field prohibition :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × (ObjectId → FactStatus))
                (NKind × List ObjectId) FactStatus) :=
              { applies := fun (scope, identity, evidence) =>
                  let acted := (evidence prohibitedDignityActs.insult).or
                    ((evidence prohibitedDignityActs.defamation).or
                      (evidence prohibitedDignityActs.falseAccusation))
                  scope.and (prohibitedDignityActs.directedConduct identity acted)
                blocked := fun _ => .negated
                effect := (prohibitedDignityActs.banModality,
                  [prohibitedDignityActs.insult, prohibitedDignityActs.defamation,
                   prohibitedDignityActs.falseAccusation]) } =>
            model_phrase prohibitAt :
              ((Time : Type) → Time → ObjectId → ObjectId → FactStatus →
                (ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → OrgId → ObjectId → ObjectId → FactStatus) →
                (Time → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun _ instant event target scope classify nationalityRecord actedAgainst =>
                let citizenship := prohibitedDignityActs.targetCitizenship
                let citizen := citizenship.activeStatus
                  (scope, classify target defineCitizenship.person,
                    nationalityRecord instant target defineCitizenship.nationalityState
                      defineCitizenship.hasNationality defineCitizenship.nationality)
                prohibition.activeStatus
                  (scope, citizen, actedAgainst instant event target)) =>
            node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PersonalityDignity

/- CNLAW-EMBEDDED-TESTS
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
CNLAW-END-TESTS -/
