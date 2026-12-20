import CnLawNational.S.Constitution.S001
import CnLawNormVerify.RetainedConstructorEvidence
import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLawNormVerify.ConstitutionLegislativePowers
import CnLawNormVerify.ConstitutionCongressPersonnel
import CnLawNormVerify.ConstitutionListedPowers
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Constitution CnLaw.Semantics.OrganizationAuthority
open CnLaw.Generated.Constitution.RetainedParagraphs

private def powers62 : List SourceText :=
  [LegislativePowers.legislativeFunctions.reading.source,
   LegislativePowers.superviseConstitutionImplementation.reading.source,
   LegislativePowers.basicLegislationPowers.reading.source,
   Personnel.selectionItem4.reading.source,
   Personnel.selectionItem5.reading.source,
   Personnel.selectionItem6.reading.source,
   Personnel.selectionItem7.reading.source,
   Personnel.selectionItem8.reading.source,
   Personnel.selectionItem9.reading.source,
   ListedPowers.listedPairsItem10.reading.source,
   ListedPowers.listedPairsItem11.reading.source,
   ListedPowers.listedPairsItem12.reading.source,
   ListedPowers.listedPairsItem13.reading.source,
   ListedPowers.listedPairsItem14.reading.source,
   ListedPowers.listedPairsItem15.reading.source,
   ListedPowers.residualPowerScope.reading.source]

private def editions62 : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]

private def items62 (edition : CnLaw.Edition.Reference) : List SourceText :=
  ((sentenceIndex.rows.find? (·.1 == (.ordinary 62 : ArticleId))).map Prod.snd).getD [] |>.filterMap
    fun (quotation, _) => (sentenceIndex.find? edition (.ordinary 62) quotation).filter
      fun item => item.provision.paragraph.startsWith "1."

private def itemContent (quote : String) : String :=
  String.join ((quote.splitOn "）").drop 1 |>.intersperse "）")

private def locations62 (n : Nat) := (List.range n).map (fun i => s!"1.{i+1}")

-- Compare the archival item positions to the existing authority bindings.
-- Except for the 2018 insertion, the operative text is retained at a new item number.
#guard editions62.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    let current := edition == .amended2018
    let items := items62 ref
    let expected := if current then powers62
      else (powers62.take 6) ++ (powers62.drop 7)
    let intro := LegislativePowers.congressPowerIntroduction.reading.source.quotation
    items.map (·.provision.paragraph) == locations62 expected.length &&
      (items.map (fun item => itemContent item.quotation)) ==
        (expected.map (fun item => itemContent item.quotation)) &&
      (sourceAt? ref 62 1).any (·.quotation == intro ++ String.join (items.map (·.quotation))) &&
      (items.zipIdx.all fun (item, i) =>
        (item.quotation.splitOn "；").length == (if i == 4 || i == 5 then 3 else
          if i + 1 == items.length then 1 else 2))

#guard (editionFamily.reference? .amended2018).any fun ref =>
  let items := items62 ref
  items.map (·.quotation) == powers62.map (·.quotation) &&
    (items.map (·.provision.paragraph)) == powers62.map (·.provision.paragraph) &&
    (sentenceIndex.find? ref (.ordinary 62) "（八）选举国家监察委员会主任；").isNone &&
    (sentenceIndex.find? ref (.ordinary 62) "（四）罢免国家监察委员会主任；").isNone

#guard (editionFamily.reference? .amended2004).any fun ref =>
  (sentenceIndex.find? ref (.ordinary 62) "（七）选举国家监察委员会主任；").isNone &&
  (sentenceIndex.find? ref (.ordinary 62) "（七）选举最高人民法院院长；").any
    (·.provision.paragraph == "1.7")

#guard Personnel.selectionItem7.expected == [⟨npcOrgId,.elect,.supervisionDirector,none⟩]
#guard Personnel.removalForOffice .supervisionDirector == ⟨npcOrgId,.remove,.supervisionDirector,none⟩
#guard !(Personnel.selectionItem8.expected.contains ⟨npcOrgId,.elect,.supervisionDirector,none⟩)
#guard (Personnel.selectionItem5.expected.length,Personnel.selectionItem6.expected.length) == (7,2)
#guard ListedPowers.residualPower npcOrgId "matter" none == .undetermined

-- 独立抽取核对 2018 年的职权清单。实际表决和任免另需个案证据。
private def extracted62 := CnLawNational.N.Constitution.S001.i_134.rules
#guard extracted62.map (·.quote) == powers62.map (·.quotation)
#guard extracted62.all fun record => record.kind == .power && record.who == "全国人民代表大会"
#guard ([Personnel.selectionItem4, Personnel.selectionItem5, Personnel.selectionItem6,
    Personnel.selectionItem7, Personnel.selectionItem8, Personnel.selectionItem9].zip
    ((extracted62.drop 3).take 6)).all fun (model, record) =>
  Personnel.decodeSelectionRecord record.what == some model.expected

-- Each provision keeps its own authority conditions. Evidence for the premier's
-- nomination does not satisfy the president's or the CMC chair's route.
#guard (Personnel.selectionForOffice .premier).nominationEvidence
  (fun source => if source == .premier then .established else .undetermined) == .undetermined
#guard (Personnel.selectionForOffice .vicePremier).nominationEvidence
  (fun source => if source == .premier then .established else .undetermined) == .established
#guard (Personnel.selectionForOffice .militaryMember).nominationEvidence
  (fun source => if source == .premier then .established else .undetermined) == .undetermined
#guard ListedPowers.listedPower npcOrgId .change .standingCommitteeDecision .undetermined == .undetermined
#guard ListedPowers.listedPower npcscOrgId .change .standingCommitteeDecision .established == .negated
#guard ListedPowers.listedPower npcOrgId .change .stateBudget .established == .negated

-- 保持公开机关接口，并与正式树的当版主体核对。
#guard Congress.Function.electSupervisionDirector.holder == npcOrgId
#guard (CongressPowers.powers.modelAt .amended2018).any fun model =>
  model.expected.1 == Congress.Function.electSupervisionDirector.holder

-- 用迁移前保留的短语配对检查查询在整个有限输入域的结果。
private def independentListedPairs :=
  [ListedPowers.listedPairsItem10Mapping.entries, ListedPowers.listedPairsItem11Mapping.entries,
   ListedPowers.listedPairsItem12Mapping.entries, ListedPowers.listedPairsItem13Mapping.entries,
   ListedPowers.listedPairsItem14Mapping.entries, ListedPowers.listedPairsItem15Mapping.entries]
    |>.flatten |>.flatMap Prod.snd

#guard [npcOrgId, npcscOrgId].all fun actor =>
  ListedPowers.actionUniverse.all fun action =>
    ListedPowers.listedSubjectTerms.expected.all fun subject =>
      [FactStatus.established, .negated, .undetermined].all fun evidence =>
        let expected :=
          if actor != npcOrgId || !independentListedPairs.contains (action, subject) then .negated
          else if subject == .standingCommitteeDecision then evidence else .established
        ListedPowers.listedPower actor action subject evidence == expected

-- A compiled constructor must be bound to the real printed edition. A wrong
-- digest or unlicensed use of Article 62 for the removal action yields no proof.
#eval show Lean.MetaM Unit from do
  let law := CnLawNational.S.Constitution.S001.statute
  let digest := CnLawNational.S.Constitution.S001.sha256
  let some reference := CnLaw.Semantics.Constitution.editionFamily.reference? .amended2018
    | throwError "Article 62 needs the reviewed 2018 edition"
  let some paragraph := CnLaw.Generated.Constitution.RetainedParagraphs.sourceAt? reference 62 1
    | throwError "Article 62 paragraph archive missing"
  let [articleOutline] := law.sections.filter (·.articleId == (.ordinary 62 : CnLaw.ArticleId))
    | throwError "Article 62 outline missing"
  let outline : NormSemanticsPilot.SourceStructure := ⟨reference, law, law.effectiveDate, digest, digest⟩
  let source : NormSemanticsPilot.CompleteSourceEvidence :=
    ⟨paragraph, articleOutline.subs.map Prod.fst, articleOutline.childPaths⟩
  let owners := Std.HashSet.ofList ["CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.PowerVocabulary"]
  let bindings ← CnLawNormVerify.checkedRetainedConstructors owners [outline] [source]
  unless bindings.contains ``ListedPowers.Action.decide &&
      bindings.contains ``LegislativePowers.BasicLawClass.otherBasicLaw &&
      bindings.contains ``Personnel.Nominator.militaryChair &&
      !bindings.contains ``Personnel.Action.remove do
    throwError "Incorrect formal constructor coverage for Article 62"
  let wrongDigest ← CnLawNormVerify.checkedRetainedConstructors owners
    [{ outline with expectedDigest := "other"}] [source]
  let wrongPrint ← CnLawNormVerify.checkedRetainedConstructors owners [outline]
    [{ source with full := { paragraph with quotation := paragraph.quotation ++ "另句。" }}]
  unless wrongDigest.isEmpty && wrongPrint.isEmpty do
    throwError "Unpinned or mismatched quotations supplied constructor coverage"

-- 保留旧签名和定义等价性，生产调用经新入口读取同一条文模型。
set_option linter.deprecated false in
example : Personnel.selection = Personnel.selectionForOffice := rfl

set_option linter.deprecated false in
example : Personnel.removal = Personnel.removalForOffice := rfl

set_option linter.deprecated false in
example : ListedPowers.listed = ListedPowers.listedPower := rfl

set_option linter.deprecated false in
example :
    ListedPowers.listed (actor := npcOrgId) (action := .change)
      (subject := .standingCommitteeDecision) (impropriety := .established) =
    ListedPowers.listedPower npcOrgId .change .standingCommitteeDecision .established := rfl

set_option linter.deprecated false in
example {Matter : Type} :
    ListedPowers.otherPower (Matter := Matter) = ListedPowers.residualPower (Matter := Matter) := rfl

set_option linter.deprecated false in
example : LegislativePowers.holder = LegislativePowers.legislativePowerHolder := rfl
