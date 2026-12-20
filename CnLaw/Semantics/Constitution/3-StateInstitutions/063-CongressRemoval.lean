import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.PowerVocabulary

/-!
# 全国人民代表大会的罢免职权

「有权罢免」位于统领句，管辖各项所列人员。2018 年新增监察委主任，
后续项号顺移。罢免依据、程序和实际决定另行查证。
-/

namespace CnLaw.Semantics.Constitution.CongressRemoval

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateInstitutions (powerOrgans stateNature)
open CnLaw.Semantics.OrganizationAuthority

formalized_article article63
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜全国人民代表大会有权罢免下列人员：（一）中华人民共和国主席、副主席；（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；（三）中央军事委员会主席和中央军事委员会其他组成人员；（四）国家监察委员会主任；最高人民法院院长；最高人民检察院检察长。
  | S removals source
      ({ conclusion := "全国人大有权罢免本版所列人员。"
         scopeNote := "各项继承同一个罢免行为；本条不判断某次罢免的效力。"
         value := do
           let .organization actor := congress | none
           let (country, presidencyOffices) := presidency
           let (cabinet, governmentOffices) := government
           let (militaryChairBody, militaryMembersBody, militaryOffices) := military
           let (courtBody, courtOffice) := court
           let (procuratorateBody, procuratorateOffice) := procuratorate
           unless country == stateNature.subject.id && cabinet == stateCouncilOrgId &&
               militaryChairBody == centralMilitaryCommissionOrgId &&
               militaryMembersBody == centralMilitaryCommissionOrgId &&
               courtBody == supremeCourtOrgId && procuratorateBody == supremeProcuratorateOrgId do none
           unless director.all (fun (body, _) => body == nationalSupervisionCommissionOrgId) do none
           let offices := [presidencyOffices, governmentOffices, militaryOffices] ++
             director.toList.map (fun (_, office) => [office]) ++ [[courtOffice], [procuratorateOffice]]
           let authority := offices.map fun group =>
             group.map fun office => (⟨actor, removeAction, office, none⟩ : Personnel.Power)
           return (actor, authorityMode, removeAction, authority) })
    | PROPN "全国人民代表大会" =>
        use_term powerOrgans.npcTerm =>
          model_word congress : OrgRef := powerOrgans.npc =>
            { explanation := "罢免权的机关。", value := .term congress }
    -- AI 层级原文：动词短语｜有权罢免下列人员：（一）中华人民共和国主席、副主席；（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；（三）中央军事委员会主席和中央军事委员会其他组成人员；（四）国家监察委员会主任；最高人民法院院长；最高人民检察院检察长。
    | VERB
      | AUX "有权" =>
          model_word authorityMode : NKind := .power =>
            { explanation := "授予罢免职权。", value := .term authorityMode }
      | VERB "罢免" =>
          model_word removeAction : Personnel.Action := .remove =>
            { explanation := "统领全部明列职位。", value := .term removeAction }
      -- AI 层级原文：名词短语｜下列人员
      | NOUN
        | DET "下列"
        | NOUN "人员"
      | PUNCT "："
      -- AI 层级原文：名词短语｜（一）中华人民共和国主席、副主席；（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；（三）中央军事委员会主席和中央军事委员会其他组成人员；（四）国家监察委员会主任；最高人民法院院长；最高人民检察院检察长。
      | NOUN
        -- AI 层级原文：名词短语｜（一）中华人民共和国主席、副主席；
        | NOUN bind_selected presidency := ((countryOfPresidency, [presidentOffice,vicePresidentOffice]))
          | PUNCT "（一）"
          -- AI 层级原文：名词短语｜中华人民共和国主席、副主席
          | NOUN
            | PROPN "中华人民共和国" =>
                use_term stateNature.prcTerm =>
                  model_word countryOfPresidency : OrgId := stateNature.subject.id =>
                    { explanation := "主席和副主席所指国家。", value := .term countryOfPresidency }
            -- AI 层级原文：名词短语｜主席、副主席
            | NOUN
              | NOUN "主席" =>
                  model_word presidentOffice : Personnel.Office := .president =>
                    { explanation := "罢免权所列职位。", value := .term presidentOffice }
              | PUNCT "、"
              | NOUN "副主席" =>
                  model_word vicePresidentOffice : Personnel.Office := .vicePresident =>
                    { explanation := "罢免权所列职位。", value := .term vicePresidentOffice }
          | PUNCT "；"
        -- AI 层级原文：名词短语｜（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；
        | NOUN bind_selected government := ((cabinet, [premierOffice,vicePremierOffice,stateCouncillorOffice,ministerOffice,commissionDirectorOffice,auditorGeneralOffice,secretaryGeneralOffice]))
          | PUNCT "（二）"
          -- AI 层级原文：名词短语｜国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
          | NOUN
            | PROPN "国务院" =>
                model_word cabinet : OrgId := stateCouncilOrgId =>
                  { explanation := "本项职务所属国务院。", value := .term cabinet }
            -- AI 层级原文：名词短语｜总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
            | NOUN
              | NOUN "总理" =>
                  model_word premierOffice : Personnel.Office := .premier =>
                    { explanation := "罢免权所列职位。", value := .term premierOffice }
              | PUNCT "、"
              | NOUN "副总理" =>
                  model_word vicePremierOffice : Personnel.Office := .vicePremier =>
                    { explanation := "罢免权所列职位。", value := .term vicePremierOffice }
              | PUNCT "、"
              | NOUN "国务委员" =>
                  model_word stateCouncillorOffice : Personnel.Office := .stateCouncillor =>
                    { explanation := "罢免权所列职位。", value := .term stateCouncillorOffice }
              | PUNCT "、"
              | NOUN "各部部长" =>
                  model_word ministerOffice : Personnel.Office := .minister =>
                    { explanation := "罢免权所列职位。", value := .term ministerOffice }
              | PUNCT "、"
              | NOUN "各委员会主任" =>
                  model_word commissionDirectorOffice : Personnel.Office := .commissionDirector =>
                    { explanation := "罢免权所列职位。", value := .term commissionDirectorOffice }
              | PUNCT "、"
              | NOUN "审计长" =>
                  model_word auditorGeneralOffice : Personnel.Office := .auditorGeneral =>
                    { explanation := "罢免权所列职位。", value := .term auditorGeneralOffice }
              | PUNCT "、"
              | NOUN "秘书长" =>
                  model_word secretaryGeneralOffice : Personnel.Office := .secretaryGeneral =>
                    { explanation := "罢免权所列职位。", value := .term secretaryGeneralOffice }
          | PUNCT "；"
        -- AI 层级原文：名词短语｜（三）中央军事委员会主席和中央军事委员会其他组成人员；
        | NOUN bind_selected military := ((militaryChairBody, militaryMembersBody, [militaryChairOffice,militaryMemberOffice]))
          | PUNCT "（三）"
          -- AI 层级原文：名词短语｜中央军事委员会主席和中央军事委员会其他组成人员
          | NOUN
            -- AI 层级原文：名词短语｜中央军事委员会主席
            | NOUN
              | PROPN "中央军事委员会" =>
                  model_word militaryChairBody : OrgId := centralMilitaryCommissionOrgId =>
                    { explanation := "军委主席所属机关。", value := .term militaryChairBody }
              | NOUN "主席" =>
                  model_word militaryChairOffice : Personnel.Office := .militaryChair =>
                    { explanation := "罢免权所列职位。", value := .term militaryChairOffice }
            | CCONJ "和"
            -- AI 层级原文：名词短语｜中央军事委员会其他组成人员
            | NOUN .conj
              | PROPN "中央军事委员会" =>
                  model_word militaryMembersBody : OrgId := centralMilitaryCommissionOrgId =>
                    { explanation := "其他组成人员所属机关。", value := .term militaryMembersBody }
              | NOUN "其他组成人员" =>
                  model_word militaryMemberOffice : Personnel.Office := .militaryMember =>
                    { explanation := "罢免权所列职位。", value := .term militaryMemberOffice }
          | PUNCT "；"
        -- AI 层级原文：名词短语｜（四）国家监察委员会主任；
        | NOUN retained_from .amended2018 bind_selected director := ((supervisionBody, supervisionDirectorOffice))
          | PUNCT "（四）"
          -- AI 层级原文：名词短语｜国家监察委员会主任
          | NOUN
            | PROPN "国家监察委员会" =>
                model_word supervisionBody : OrgId := nationalSupervisionCommissionOrgId =>
                  { explanation := "监察委主任所属机关。", value := .term supervisionBody }
            | NOUN "主任" =>
                model_word supervisionDirectorOffice : Personnel.Office := .supervisionDirector =>
                  { explanation := "罢免权所列职位。", value := .term supervisionDirectorOffice }
          | PUNCT "；"
        -- AI 层级原文：名词短语｜最高人民法院院长；
        | NOUN bind_selected court := ((courtBody, courtPresidentOffice))
          | PUNCT "（四）" through .amended2004
          | PUNCT "（五）" retained_from .amended2018
          -- AI 层级原文：名词短语｜最高人民法院院长
          | NOUN
            | PROPN "最高人民法院" =>
                model_word courtBody : OrgId := supremeCourtOrgId =>
                  { explanation := "法院院长所属机关。", value := .term courtBody }
            | NOUN "院长" =>
                model_word courtPresidentOffice : Personnel.Office := .courtPresident =>
                  { explanation := "罢免权所列职位。", value := .term courtPresidentOffice }
          | PUNCT "；"
        -- AI 层级原文：名词短语｜最高人民检察院检察长。
        | NOUN bind_selected procuratorate := ((procuratorateBody, procuratorGeneralOffice))
          | PUNCT "（五）" through .amended2004
          | PUNCT "（六）" retained_from .amended2018
          -- AI 层级原文：名词短语｜最高人民检察院检察长
          | NOUN
            | PROPN "最高人民检察院" =>
                model_word procuratorateBody : OrgId := supremeProcuratorateOrgId =>
                  { explanation := "检察长所属机关。", value := .term procuratorateBody }
            | NOUN "检察长" =>
                model_word procuratorGeneralOffice : Personnel.Office := .procuratorGeneral =>
                  { explanation := "罢免权所列职位。", value := .term procuratorGeneralOffice }
          | PUNCT "。"

end CnLaw.Semantics.Constitution.CongressRemoval


/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«063-CongressRemoval»
import CnLawNormVerify.ConstitutionCongressPersonnel
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CongressRemoval
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Generated.Constitution.RetainedParagraphs

private def editions63 : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def archivedItems63 (ref : CnLaw.Edition.Reference) :=
  ((sentenceIndex.rows.find? (·.1 == (.ordinary 63 : ArticleId))).map Prod.snd).getD []
    |>.filterMap fun (quote, _) => (uniqueSentenceSource? ref (.ordinary 63) quote).filter
      (·.provision.paragraph.startsWith "1.")
private def rows63 := article63.reviewProjection.sentences
#guard rows63.length == 6
#guard editions63.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    let rows := rows63.filter (·.source.provision.edition == ref.key)
    let items := archivedItems63 ref
    let length := if edition == .amended2018 then 6 else 5
    rows.length == 1 && items.map (·.provision.paragraph) ==
        (List.range length).map (fun i => s!"1.{i+1}") &&
      rows.all fun row =>
        let groups := row.tree.subtrees.map (fun n => n.children.map (String.join ∘ Tree.tokens))
        row.source.provision.paragraph == "1" &&
          (sourceAt? ref 63 1).any (·.quotation == row.source.quotation) &&
          groups.contains ["全国人民代表大会","有权罢免下列人员：" ++ String.join (items.map (·.quotation))] &&
          groups.contains (items.map (·.quotation)) &&
          groups.contains ["中央军事委员会主席","和","中央军事委员会其他组成人员"] &&
          (items.any (·.quotation == "（四）国家监察委员会主任；") == (edition == .amended2018))

private def offices63 : List (List Personnel.Office) :=
  [[.president,.vicePresident],
   [.premier,.vicePremier,.stateCouncillor,.minister,.commissionDirector,.auditorGeneral,.secretaryGeneral],
   [.militaryChair,.militaryMember],[.supervisionDirector],[.courtPresident],[.procuratorGeneral]]

private def expectedRemoval63 :=
  offices63.map (List.map fun office => (⟨npcOrgId,.remove,office,none⟩ : Personnel.Power))

#guard [Personnel.removalItem1.expected,Personnel.removalItem2.expected,Personnel.removalItem3.expected,
    Personnel.removalItem4.expected,Personnel.removalItem5.expected,Personnel.removalItem6.expected] ==
  expectedRemoval63
#guard editions63.all fun edition => (removals.modelAt edition).any fun model =>
  let (actor, mode, action, powers) := model.expected
  let expected := if edition == .amended2018 then expectedRemoval63
    else expectedRemoval63.take 3 ++ expectedRemoval63.drop 4
  actor == npcOrgId && mode == .power && action == .remove && powers == expected &&
    powers.flatten.all (fun power => power.action == .remove && power.nomination.isNone) &&
    ((powers.flatten.any (·.office == .supervisionDirector)) == (edition == .amended2018))
#guard (Personnel.removal .supervisionDirector).action == .remove &&
  (Personnel.selection .supervisionDirector).action == .elect
#guard editions63.all fun requested => editions63.all fun supplied =>
  ((removals.retainedSyntax supplied).join).any fun tree =>
    (removals.retainedSource.evaluate requested tree).isSome ==
      ((requested == .amended2018) == (supplied == .amended2018))
#guard CnLawNational.N.Constitution.S001.i_135.rules.length == 7 &&
  CnLawNational.N.Constitution.S001.i_135.rules.all fun record =>
    record.kind == .power && record.who == "全国人民代表大会"
private def clauseTokens63 (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) : List String :=
  tree.grammar.filterMap fun row =>
    match row.1 with
    | .inl text => some text
    | .inr _ => none

-- 同一原文的「罢免」被误作「有权」的下属修饰，保留词次而改变支配层级。
#guard ((removals.retainedSyntax .amended2018).join).any fun tree =>
  let misbound := tree.fold fun label (members : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) =>
    match members with
    | modal :: verb :: rest =>
      if String.join (clauseTokens63 modal) == "有权" && String.join (clauseTokens63 verb) == "罢免" then
        RoseTree.node label (RoseTree.node modal.value (modal.children ++ [verb]) :: rest)
      else RoseTree.node label members
    | _ => RoseTree.node label members
  (clauseTokens63 tree) == (clauseTokens63 misbound) && ClauseTree.grammar tree != ClauseTree.grammar misbound &&
    (removals.retainedSource.evaluate .amended2018 misbound).isNone

CNLAW-END-TESTS -/
