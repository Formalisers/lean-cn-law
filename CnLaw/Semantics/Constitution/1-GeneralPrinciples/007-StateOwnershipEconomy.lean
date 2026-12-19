import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

/-!
# 宪法总纲：国有经济的地位与保障

1993 年以「国有经济」替换两处「国营经济」，同时把首句关于全民所有制经济
的说明由系词结构改为「即」引导的同位说明。分别记录字面、说明方式与主导地位，
不从改字直接推出国有和国营在全部法律中等义或相斥。
-/
namespace CnLaw.Semantics.Constitution.StateOwnershipEconomy

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

formalized_article article7
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国营经济是社会主义全民所有制经济，是国民经济中的主导力量。
  | S economicRole source
      (open economicRole in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← CnLaw.Generated.Constitution.RetainedParagraphs.fullStopSentenceAt? ref 7 1 0
            return {
              source := source
              methods := [.literal]
              conclusion := "以版内表述说明全民所有制属性及其在国民经济中的主导地位。"
              scopeNote := "不推断国营、国有的跨法同义或主体资产的实际归属。"
            },
         fun _ tree => do
            let old ← stateRunAtNode tree
            let new ← stateOwnedAtNode tree
            let [subject] := [old, new].filterMap id | none
            let oldHead ← stateRunEconomyHeadAtNode tree
            let newHead ← stateOwnedEconomyHeadAtNode tree
            let [head] := [oldHead, newHead].filterMap id | none
            let explained ← (ownershipEconomyHeadAtNode tree).join
            let holder ← (allPeopleHolderAtNode tree).join
            let scope ← (nationalScopeAtNode tree).join
            let character ← (leadingCharacterAtNode tree).join
            unless head == explained && holder == publicOwnershipFoundation.allPeopleOwner &&
                scope == stateNature.subject.id && character == leadingCharacter do none
            let copula ← equalityAtNode tree
            let apposition ← explanationAtNode tree
            let [mode] := [copula, apposition].filterMap id | none
            let ownership ← (ownershipAtNode tree).join
            let context ← (contextAtNode tree).join
            let leading ← (leadingAtNode tree).join
            let leadershipLink ← (leadershipLinkAtNode tree).join
            let within ← (withinEconomyAtNode tree).join
            let relation := within context leading leadershipLink
            return (subject, mode, ownership, (relation.subject, relation.property.1, relation.property.2))⟩)
    | ([node_version retained_from .enacted1982 through .amended1988 =>
          -- AI 层级原文：名词短语｜国营经济
          export_term stateRunEconomyTerm =>
          (| NOUN
            | NOUN "国营" =>
                model_word stateRun : ObjectId := ⟨"cn.constitution.art7.stateRunEconomy"⟩
                  at_slot ⟨`stateRun, .nominal⟩ =>
                  { explanation := "旧版表述。「营」是字面上的经营表述，不能直接推出具体经营者或资产归属。",
                    value := .term stateRun }
            | NOUN "经济" =>
                model_word stateRunEconomyHead : ObjectId := publicOwnershipFoundation.economicDomain at_slot ⟨`stateRunEconomyHead, .nominal⟩ =>
                  { explanation := "中心词指经济领域，经营或所有的限定仍以本版原文为准。", value := .term stateRunEconomyHead }),
        node_version retained_from .amended1993 =>
          -- AI 层级原文：名词短语｜国有经济
          export_term stateOwnedEconomyTerm =>
          (| NOUN
            | NOUN "国有" =>
                model_word stateOwned : ObjectId := ⟨"cn.constitution.art7.stateOwnedEconomy"⟩
                  at_slot ⟨`stateOwned, .nominal⟩ =>
                  { explanation := "改文后使用所有关系的表述，不单凭本词推断具体运营方式。",
                    value := .term stateOwned }
            | NOUN "经济" =>
                model_word stateOwnedEconomyHead : ObjectId := publicOwnershipFoundation.economicDomain
                  at_slot ⟨`stateOwnedEconomyHead, .nominal⟩ =>
                    { explanation := "沿用经济领域的范围，国有是本版所有制表述。",
                      value := .term stateOwnedEconomyHead })])
    -- AI 层级原文：动词短语｜是社会主义全民所有制经济
    | VERB
      | ([node_version retained_from .enacted1982 through .amended1988 =>
            -- AI 层级原文：动词短语｜是
            (| VERB
              | AUX "是" =>
                  model_word equality : ObjectId := ⟨"cn.constitution.art7.ownershipIsPredicated"⟩
                    at_slot ⟨`equality, .predicate⟩ =>
                    { explanation := "旧版以系词「是」说明全民所有制经济的属性。",
                      value := .term equality }),
          node_version retained_from .amended1993 =>
            -- AI 层级原文：动词短语｜，即
            (| VERB
              | PUNCT "，"
              | ADV "即" =>
                  model_word explanation : ObjectId := ⟨"cn.constitution.art7.ownershipApposition"⟩
                    at_slot ⟨`explanation, .predicate⟩ =>
                    { explanation := "「即」引出对国有经济的同位说明，后一句法主干仍是「是……主导力量」。",
                      value := .term explanation })])
      -- AI 层级原文：名词短语｜社会主义全民所有制经济
      | NOUN
        | NOUN "社会主义" =>
            use_term stateNature.socialismTerm =>
              model_word socialist : ObjectId := stateNature.ideology =>
                { explanation := "限定版内所说的全民所有制经济，不推断存量资产的归属。"
                  value := .term socialist }
        -- AI 层级原文：名词短语·修饰｜全民所有制
        | NOUN .adjunction
          | NOUN "全民" =>
              model_word allPeopleHolder : ObjectId := publicOwnershipFoundation.allPeopleOwner
                at_slot ⟨`allPeopleHolder, .modifier⟩ =>
                  { explanation := "复用第六条对全民归属的表达，不确认个人持有份额。",
                    value := .term allPeopleHolder }
          | NOUN "所有制" =>
              model_word ownership : ObjectId := publicOwnershipFoundation.ownershipByAll
                at_slot ⟨`ownership, .modifier⟩ =>
                { explanation := "沿用第六条全民所有制概念；此处限定所说明的经济。",
                  value := .term ownership }
          , { formalization := fun node => use_term publicOwnershipFoundation.ownershipByAllTerm => node }
        | NOUN "经济" =>
            model_word ownershipEconomyHead : ObjectId := publicOwnershipFoundation.economicDomain
              at_slot ⟨`ownershipEconomyHead, .nominal⟩ =>
                { explanation := "经济是被说明其所有制的对象，不替换前面的主体。",
                  value := .term ownershipEconomyHead }
      , { formalization := fun node =>
          if (economicRole.explanationAtNode node).join.isSome then
            (ClauseTree.nativePhrase .NOUN .projection node.children).withDependency .appos
          else node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜是国民经济中的主导力量
    | VERB
      | AUX "是" =>
          model_word leadershipLink : ObjectId := ⟨"cn.constitution.art7.hasLeadingRole"⟩
            at_slot ⟨`leadershipLink, .predicate⟩ =>
              { explanation := "第二个「是」表达在国民经济中的主导地位，不是前面的所有制说明。"
                value := .term leadershipLink }
      -- AI 层级原文：名词短语｜国民经济中的主导力量
      | NOUN
        -- AI 层级原文：介词短语·修饰｜国民经济中的
        | ADP .adjunction
          -- AI 层级原文：名词短语｜国民经济
          | NOUN export_term nationalEconomyTerm
            | NOUN "国民" =>
                model_word nationalScope : OrgId := stateNature.subject.id
                  at_slot ⟨`nationalScope, .nominal⟩ =>
                    { explanation := "限定为全国层面的经济范围，不取作一个行业或具名经济组织。",
                      value := .term nationalScope }
            | NOUN "经济" =>
                model_word context : ObjectId := ⟨"cn.constitution.art7.nationalEconomy"⟩
                  at_slot ⟨`context, .nominal⟩ =>
                  { explanation := "主导地位的整体范围，不等同为某单个行业或单位。",
                    value := .term context }
          | ADP "中" =>
              model_word withinEconomy :
                (ObjectId → ObjectId → ObjectId → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                (fun scope character predicate => ⟨scope, (character, predicate)⟩)
                at_slot ⟨`withinEconomy, .modifier⟩ =>
                  { explanation := "主导地位在国民经济范围内成立，不改换为经济体自身或特定行业。",
                    value := .term withinEconomy }
          | PART "的" []
        -- AI 层级原文：名词短语｜主导力量
        | NOUN
          | ADJ "主导" =>
              model_word leadingCharacter : ObjectId := ⟨"cn.constitution.art7.leadingCharacter"⟩
                at_slot ⟨`leadingCharacter, .nominal⟩ =>
                  { explanation := "「主导」限定地位，不是唯一或排他的力量。",
                    value := .term leadingCharacter }
          | NOUN "力量" =>
              model_word leading : ObjectId := ⟨"cn.constitution.art7.leadingForce"⟩
                at_slot ⟨`leading, .nominal⟩ =>
                { explanation := "规定主导地位；未给出持股比例、市场份额或排他条件。",
                  value := .term leading }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保障国营经济的巩固和发展。
  | S protectEconomy source
      (open protectEconomy in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← CnLaw.Generated.Constitution.RetainedParagraphs.fullStopSentenceAt? ref 7 1 1
            return {
              source := source
              methods := [.literal]
              conclusion := "国家保障当版所指经济的巩固及发展。"
              scopeNote := "保障义务不指派具体机关或措施。"
            },
         fun _ tree => do
            let state ← (stateAtNode tree).join
            let old ← stateRunAtNode tree
            let new ← stateOwnedAtNode tree
            let [subject] := [old, new].filterMap id | none
            let oldHead ← securedRunEconomyHeadAtNode tree
            let newHead ← securedOwnedEconomyHeadAtNode tree
            let [head] := [oldHead, newHead].filterMap id | none
            unless head == publicOwnershipFoundation.economicDomain do none
            let secure ← (secureAtNode tree).join
            let develop ← (developAtNode tree).join
            let guarantee ← (guaranteeAtNode tree).join
            let linked ← (protectedAspectsAtNode tree).join
            let aspects := linked subject secure develop
            return (state, aspects.subject, (aspects.property, guarantee))⟩)
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "国家承担保障义务，不指定个案承担机构。", value := .term state }
    -- AI 层级原文：动词短语｜保障国营经济的巩固和发展
    | VERB
      | VERB "保障" =>
          model_word guarantee : NKind := .duty
            at_slot ⟨`guarantee, .predicate⟩ =>
              { explanation := "国家的保障义务，覆盖巩固和发展；不指定具体机关或措施。"
                value := .term guarantee }
      -- AI 层级原文：名词短语｜国营经济的巩固和发展
      | NOUN
        -- AI 层级原文：名词短语·修饰｜国营经济的
        | NOUN .adjunction
          | ([node_version retained_from .enacted1982 through .amended1988 =>
                -- AI 层级原文：名词短语｜国营经济
                (| NOUN
                  | NOUN "国营" =>
                      model_word stateRun : ObjectId := economicRole.stateRun at_slot ⟨`stateRun, .nominal⟩ =>
                        { explanation := "沿用前句旧版表述。", value := .term stateRun }
                  | NOUN "经济" =>
                      model_word securedRunEconomyHead : ObjectId := economicRole.stateRunEconomyHead at_slot ⟨`securedRunEconomyHead, .nominal⟩ =>
                        { explanation := "中心词指经济领域，经营或所有的限定仍以本版原文为准。", value := .term securedRunEconomyHead }
                  , { formalization := fun node => use_term economicRole.stateRunEconomyTerm => node }),
              node_version retained_from .amended1993 =>
                -- AI 层级原文：名词短语｜国有经济
                (| NOUN
                  | NOUN "国有" =>
                      model_word stateOwned : ObjectId := economicRole.stateOwned at_slot ⟨`stateOwned, .nominal⟩ =>
                        { explanation := "沿用前句改文后的表述。", value := .term stateOwned }
                  | NOUN "经济" =>
                      model_word securedOwnedEconomyHead : ObjectId := economicRole.stateOwnedEconomyHead at_slot ⟨`securedOwnedEconomyHead, .nominal⟩ =>
                        { explanation := "中心词指经济领域，经营或所有的限定仍以本版原文为准。", value := .term securedOwnedEconomyHead }
                  , { formalization := fun node => use_term economicRole.stateOwnedEconomyTerm => node })])
          | PART "的" =>
              model_word protectedAspects :
                (ObjectId → ObjectId → ObjectId → PropertyAttribution ObjectId (List ObjectId)) :=
                (fun economy consolidation development => ⟨economy, [consolidation, development]⟩)
                at_slot ⟨`protectedAspects, .modifier⟩ =>
                  { explanation := "巩固和发展都属于当版所指经济，不仅限定巩固。",
                    value := .term protectedAspects }
        -- AI 层级原文：名词短语｜巩固和发展
        | NOUN
          | NOUN "巩固" =>
              model_word secure : ObjectId := ⟨"cn.constitution.art7.consolidation"⟩
                at_slot ⟨`secure, .coordination⟩ =>
                { explanation := "保障的一个方面，不与「发展」等同。", value := .term secure }
          | CCONJ "和" []
          | NOUN "发展" .conj =>
              model_word develop : ObjectId := ⟨"cn.constitution.art7.development"⟩
                at_slot ⟨`develop, .coordination⟩ =>
                { explanation := "保障的另一方面，不预设政策路径或具体投资。",
                  value := .term develop }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateOwnershipEconomy

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»

open CnLaw CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateOwnershipEconomy
open CnLaw.Generated.Constitution.RetainedParagraphs

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def rows := article7.reviewProjection.sentences

#guard rows.length == 12
#guard editions.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    let selected := rows.filter (·.source.provision.edition == ref.key)
    (sourceAt? ref 7 1).any fun s =>
      selected.length == 2 && String.join (selected.map (·.source.quotation)) == s.quotation

private def matchingModels (e : Edition) (subject linkage : CnLaw.Objects.ObjectId) : Bool :=
  (economicRole.modelAt e).any (fun m =>
    let (current, mode, ownership, (context, leading, leadershipLink)) := m.expected
    current == subject && mode == linkage &&
      ownership == CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.ownershipByAll &&
      context == economicRole.context && leading == economicRole.leading &&
      leadershipLink == economicRole.leadershipLink) &&
  (protectEconomy.modelAt e).any (fun m => m.expected.2.1 == subject &&
    m.expected.2.2 == ([protectEconomy.secure, protectEconomy.develop], .duty))

#guard [Edition.enacted1982,.amended1988].all fun e =>
  matchingModels e economicRole.stateRun economicRole.equality
#guard [Edition.amended1993,.amended1999,.amended2004,.amended2018].all fun e =>
  matchingModels e economicRole.stateOwned economicRole.explanation
#guard !(matchingModels .amended1993 economicRole.stateRun economicRole.equality)
#guard (ArticleSentence.atRetainedTreeWith? `wrongEdition editionFamily economicRole.retainedSyntax
  (fun _ => economicRole.readingAt .enacted1982) economicRole.retainedSource.evaluate .amended1993).isNone


private def oldSyntax := rows.find? (fun row =>
  row.source.provision.edition == "1988-04-12" &&
  row.source.quotation.startsWith "国营经济")
private def newSyntax := rows.find? (fun row =>
  row.source.provision.edition == "1993-03-29" &&
  row.source.quotation.startsWith "国有经济")

#guard oldSyntax.any fun row =>
  !(row.tree.children.any (·.value.cat.dependency == some .appos))
#guard newSyntax.any fun row =>
  (row.tree.children.filter (·.value.cat.dependency == some .appos)).length == 1

private def exportedAt (e : Edition) :=
  (economicRole.termOccurrencesAt e).filter (·.declaresTerm) |>.map (·.spelling)
#guard [Edition.enacted1982, .amended1988].all (fun e =>
  (exportedAt e).contains "国营经济" && !(exportedAt e).contains "国有经济")
#guard [Edition.amended1993, .amended1999, .amended2004, .amended2018].all (fun e =>
  (exportedAt e).contains "国有经济" && !(exportedAt e).contains "国营经济")
#guard editions.all (fun e => (exportedAt e).contains "国民经济")
#guard (economicRole.termOccurrencesAt .amended2018).any (fun e =>
  !e.declaresTerm && e.spelling == "全民所有制" &&
   e.term == CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.ownershipByAllTerm)
#guard (protectEconomy.termOccurrencesAt .enacted1982).any (fun e =>
  !e.declaresTerm && e.term == economicRole.stateRunEconomyTerm)
#guard (protectEconomy.termOccurrencesAt .amended2018).any (fun e =>
  !e.declaresTerm && e.term == economicRole.stateOwnedEconomyTerm)

-- The node that is active as the economic head must follow the printed version.
private def economyHeads (edition : Edition) (isOld : Bool) : Bool :=
  ((economicRole.retainedSyntax edition).join).any fun tree =>
    ((economicRole.stateRunEconomyHeadAtNode tree).join.isSome == isOld) &&
    ((economicRole.stateOwnedEconomyHeadAtNode tree).join.isSome == !isOld) &&
    ((economicRole.nationalScopeAtNode tree).join == some economicRole.nationalScope) &&
    ((economicRole.leadingCharacterAtNode tree).join == some economicRole.leadingCharacter) &&
    ((economicRole.allPeopleHolderAtNode tree).join == some
      CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.allPeopleOwner)

#guard [Edition.enacted1982, .amended1988].all fun edition => economyHeads edition true
#guard [Edition.amended1993, .amended1999, .amended2004, .amended2018].all fun edition =>
  economyHeads edition false

-- The two role functions are bound in, and recovered from, the selected wording.
#guard editions.all (fun edition =>
  ((economicRole.retainedSyntax edition).join).any (fun tree =>
    ((economicRole.withinEconomyAtNode tree).join).any fun scope =>
      let role := scope economicRole.context economicRole.leading economicRole.leadershipLink
      role.subject == economicRole.context && role.property == (economicRole.leading, economicRole.leadershipLink)) &&
  ((protectEconomy.retainedSyntax edition).join).any (fun tree =>
    ((protectEconomy.protectedAspectsAtNode tree).join).any fun link =>
      let ownKind := if edition == .enacted1982 || edition == .amended1988
        then economicRole.stateRun else economicRole.stateOwned
      let relation := link ownKind protectEconomy.secure protectEconomy.develop
      relation.subject == ownKind && relation.property == [protectEconomy.secure, protectEconomy.develop]))
CNLAW-END-TESTS -/
