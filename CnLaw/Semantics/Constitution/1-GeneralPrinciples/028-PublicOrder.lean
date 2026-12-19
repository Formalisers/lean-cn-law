import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«040-CommunicationsProtection»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

/-!
# 宪法总纲：维护社会秩序

1999 年修改句中第一组行为类别，不把旧版类别当成新版犯罪的别名。
本条表达国家职责和规范分工，不认定具体违法犯罪、处罚种类或执行权限。
-/
namespace CnLaw.Semantics.Constitution.PublicOrder

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)
open CnLaw.Semantics.Constitution.CommunicationsProtection
open CnLaw.Generated.Constitution.RetainedParagraphs

formalized_article article28
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家维护社会秩序，镇压叛国和其他反革命的活动，制裁危害社会治安、破坏社会主义经济和其他犯罪的活动，惩办和改造犯罪分子。
  | S maintainPublicOrder source
      (open maintainPublicOrder in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 28 1 0
            return {
              source := source
              methods := [.literal]
              conclusion := "国家维护社会秩序，区分当版列明的行为类别和已认定犯罪主体的处理。"
              scopeNote := "1999 年改变安全活动的分类，本条不能据名称直接确定个案罪责或执法权限。"
            },
         fun edition tree => do
            let state ← (tree.boundWordValueAt ⟨`state, .sentence⟩ "国家" state).join
            let order ← (tree.boundWordValueAt ⟨`order, .nominal⟩ "秩序" order).join
            let maintain ← (tree.boundWordValueAt ⟨`maintain, .predicate⟩ "维护" maintain).join
            let security ← (tree.boundWordValueAt ⟨`security, .predicate⟩ "镇压" security).join
            let modern ← tree.boundWordValueAt ⟨`modernClass, .nominal⟩ "犯罪" modernClass
            let historical ← tree.boundWordValueAt ⟨`historicalClass, .nominal⟩ "反革命" historicalClass
            let treason ← (tree.boundWordValueAt ⟨`treason, .coordination⟩ "叛国" treason).join
            let securityHarm ← tree.boundWordValueAt ⟨`securityHarm, .modifier⟩ "危害" securityHarm
            let sanctions ← (tree.boundWordValueAt ⟨`sanctions, .predicate⟩ "制裁" sanctions).join
            let trafficOrder ← (tree.boundWordValueAt ⟨`publicOrderHarm, .predicate⟩ "危害" publicOrderHarm).join
            let economicHarm ← (tree.boundWordValueAt ⟨`economicHarm, .predicate⟩ "破坏" economicHarm).join
            let separateCrime ← (tree.boundWordValueAt ⟨`separateCrime, .nominal⟩ "犯罪" separateCrime).join
            let subjects ← (tree.boundWordValueAt ⟨`subjects, .nominal⟩ "分子" subjects).join
            let convicted ← (tree.boundWordValueAt ⟨`convicted, .nominal⟩ "犯罪" convicted).join
            let punish ← (tree.boundWordValueAt ⟨`punish, .coordination⟩ "惩办" punish).join
            let rehabilitate ← (tree.boundWordValueAt ⟨`rehabilitate, .coordination⟩ "改造" rehabilitate).join
            let compiled := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1999).contains edition
            guard (modern.isSome == compiled && historical.isSome != compiled && securityHarm.isSome == compiled)
            let securityRule := security compiled
            return (state, securityRule, sanctions, subjects,
              fun (force : FactStatus) (actor : OrgId)
                  (classify : ObjectId → FactStatus) (confirmedCrime : FactStatus) =>
                let applicable := if actor == state then force else .negated
                (securityRule (applicable, classify treason, historical.elim .negated classify,
                               securityHarm.elim .negated classify, modern.elim .negated classify),
                 sanctions (applicable, classify trafficOrder, classify economicHarm,
                            classify separateCrime, confirmedCrime),
                 [punish, rehabilitate].map (fun act => (act, subjects (applicable, classify convicted))),
                 (NKind.duty, maintain, order, applicable)))⟩)
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "本条职责的国家主体，不推出某个机构拥有具体执法措施。",
            value := .term state }
    -- AI 层级原文：动词短语｜维护社会秩序，镇压叛国和其他反革命的活动，制裁危害社会治安、破坏社会主义经济和其他犯罪的活动，惩办和改造犯罪分子
    | VERB
      -- AI 层级原文：动词短语｜维护社会秩序
      | VERB
        | VERB "维护" =>
            model_word maintain : ObjectId := ⟨"cn.constitution.art28.maintainOrder"⟩
              at_slot ⟨`maintain, .predicate⟩ =>
                { explanation := "维护社会秩序是一项独立职责，不以个案有罪为发生条件。"
                  value := .term maintain }
        -- AI 层级原文：名词短语｜社会秩序
        | NOUN
          | NOUN "社会" =>
              model_word publicSphere : ObjectId := ⟨"cn.constitution.art28.publicSphere"⟩ =>
                { explanation := "秩序的社会范围，不是个别机构内部秩序。", value := .term publicSphere }
          | NOUN "秩序" =>
              model_word order : ObjectId := ⟨"cn.constitution.art28.publicOrder"⟩
                at_slot ⟨`order, .nominal⟩ =>
                  { explanation := "维护的社会秩序对象。", value := .term order }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜镇压叛国和其他反革命的活动
      | VERB .conj
        | VERB "镇压" =>
            model_word security :
              (Bool → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun usesModern (inScope, treason, oldClass, harmsSecurity, crime) =>
                if usesModern then inScope.and ((treason.or harmsSecurity).and crime)
                else inScope.and (treason.or oldClass))
              at_slot ⟨`security, .predicate⟩ =>
                { explanation := "查询本组的法定分类范围，不由此推断任何具体处置权或处置手段。",
                  value := .term security }
        -- AI 层级原文：名词短语｜叛国和其他反革命的活动
        | NOUN
          -- AI 层级原文：名词短语·修饰｜叛国和其他反革命的
          | NOUN .adjunction
            | VERB "叛国" =>
                model_word treason : ObjectId := ⟨"cn.constitution.art28.treason"⟩
                  at_slot ⟨`treason, .coordination⟩ =>
                    { explanation := "列举类型，不能用指控代替经认定的犯罪事实。"
                      value := .term treason }
            | CCONJ "和"
            -- AI 层级原文：名词短语｜其他反革命的
            | NOUN .conj
              | ADJ "其他" =>
                  model_word securityResidual : ObjectId := ⟨"cn.constitution.art28.securityResidual"⟩ =>
                    { explanation := "这是第一分支的剩余类别，必须按所选版次核对应适用范围。", value := .term securityResidual }
              | ([node_version retained_from .enacted1982 through .amended1993 =>
                    -- AI 层级原文：名词短语｜反革命的
                    (| NOUN
                      | NOUN "反革命" =>
                          model_word historicalClass : ObjectId := ⟨"cn.constitution.art28.historicalClass"⟩
                            at_slot ⟨`historicalClass, .nominal⟩ =>
                              { explanation := "仅沿用旧版所说的历史分类。", value := .term historicalClass }
                      | PART "的"),
                  node_version retained_from .amended1999 =>
                    -- AI 层级原文：动词短语·修饰｜危害国家安全的
                    (| VERB .adjunction
                      | VERB "危害" =>
                          model_word securityHarm : ObjectId := ⟨"cn.constitution.art28.securityHarm"⟩
                            at_slot ⟨`securityHarm, .modifier⟩ =>
                              { explanation := "危害国家安全只是现代分类的一部分。", value := .term securityHarm }
                      -- AI 层级原文：名词短语｜国家安全
                      | NOUN
                        | NOUN "国家" =>
                            model_word securityCountry : OrgId := stateNature.subject.id =>
                              { explanation := "国家安全中的归属方，并非个案行为主体。", value := .term securityCountry }
                        | NOUN "安全" =>
                            model_word nationalSecurity : ObjectId := noCommunicationInterference.nationalSecurity =>
                              { explanation := "现代分支的安全客体，须另有犯罪证据。", value := .term nationalSecurity }
                        , { formalization := fun node => use_term nationalSecurityTerm => node }
                      | PART "的")])
          | ([node_version retained_from .enacted1982 through .amended1993 =>
                  (ClauseTree.writtenTokenUsing .NOUN "活动" fun spelling =>
                    model_word historicalActivity : ObjectId := ⟨"cn.constitution.art28.historicalSecurityActivity"⟩ =>
                      (let text := spelling
                       { text := text, category := "", explanation := "只指旧版所述活动类别。",
                         value := .term historicalActivity })),
              node_version retained_from .amended1999 =>
                  -- AI 层级原文：名词短语｜犯罪活动
                  (| NOUN
                    | NOUN "犯罪" =>
                        model_word modernClass : ObjectId := ⟨"cn.constitution.art28.modernCrime"⟩
                          at_slot ⟨`modernClass, .nominal⟩ =>
                            { explanation := "新版两项都以犯罪活动为中心；不能仅凭危害描述确认犯罪。"
                              value := .term modernClass }
                    | NOUN "活动" =>
                        model_word modernActivity : ObjectId := ⟨"cn.constitution.art28.modernSecurityActivity"⟩ =>
                          { explanation := "以犯罪活动为中心，原始标签不是依法认定。", value := .term modernActivity })])
      | PUNCT "，"
      -- AI 层级原文：动词短语｜制裁危害社会治安、破坏社会主义经济和其他犯罪的活动
      | VERB .conj
        | VERB "制裁" =>
            model_word sanctions :
              (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inScope, harmsOrder, harmsEconomy, otherCrime, crime) =>
                inScope.and ((harmsOrder.or (harmsEconomy.or otherCrime)).and crime))
              at_slot ⟨`sanctions, .predicate⟩ =>
                { explanation := "按「其他犯罪」作同组犯罪限定来核对；危害描述不直接证明罪责，具体制裁依法另查。",
                  value := .term sanctions }
        -- AI 层级原文：名词短语｜危害社会治安、破坏社会主义经济和其他犯罪的活动
        | NOUN
          -- AI 层级原文：动词短语·修饰｜危害社会治安、破坏社会主义经济和其他犯罪的
          | VERB .adjunction
            -- AI 层级原文：动词短语｜危害社会治安
            | VERB
              | VERB "危害" =>
                  model_word publicOrderHarm : ObjectId := ⟨"cn.constitution.art28.publicOrderHarm"⟩
                    at_slot ⟨`publicOrderHarm, .predicate⟩ =>
                      { explanation := "制裁分支的治安危害；尚须有犯罪证据。", value := .term publicOrderHarm }
              -- AI 层级原文：名词短语｜社会治安
              | NOUN
                | NOUN "社会" =>
                    model_word socialPublicOrder : ObjectId := ⟨"cn.constitution.art28.publicSphere"⟩ =>
                      { explanation := "限定第二分支的治安。", value := .term socialPublicOrder }
                | NOUN "治安" =>
                    model_word publicSecurity : ObjectId := ⟨"cn.constitution.art28.publicSecurity"⟩ =>
                      { explanation := "与维护一般社会秩序有所区分。", value := .term publicSecurity }
            | PUNCT "、"
            -- AI 层级原文：动词短语｜破坏社会主义经济
            | VERB .conj
              | VERB "破坏" =>
                  model_word economicHarm : ObjectId := ⟨"cn.constitution.art28.economicHarm"⟩
                    at_slot ⟨`economicHarm, .predicate⟩ =>
                      { explanation := "制裁分支的社会经济破坏；尚须核犯罪。", value := .term economicHarm }
              -- AI 层级原文：名词短语｜社会主义经济
              | NOUN
                | NOUN "社会主义" =>
                    model_word socialistEconomyCharacter : ObjectId := stateNature.ideology =>
                      { explanation := "限定被破坏的经济类型。", value := .term socialistEconomyCharacter }
                | NOUN "经济" =>
                    model_word economicDomain : ObjectId := publicOwnershipFoundation.economicDomain =>
                      { explanation := "在依法认定外，还须核对是否指向该类经济。", value := .term economicDomain }
            | CCONJ "和"
            -- AI 层级原文：名词短语｜其他犯罪
            | NOUN .conj
              | ADJ "其他" =>
                  model_word sanctionResidual : ObjectId := ⟨"cn.constitution.art28.otherCriminalActivity"⟩ =>
                    { explanation := "开放列举不意味着可以未经认定制裁。", value := .term sanctionResidual }
              | NOUN "犯罪" =>
                  model_word separateCrime : ObjectId := ⟨"cn.constitution.art28.separateCrime"⟩
                    at_slot ⟨`separateCrime, .nominal⟩ =>
                      { explanation := "其他犯罪类别，不把此标签当作个案有罪。", value := .term separateCrime }
            | PART "的"
          | NOUN "活动" =>
              model_word sanctionActivity : ObjectId := ⟨"cn.constitution.art28.sanctionClassifiedActivity"⟩ =>
                { explanation := "此处须核同一活动的分类和犯罪证据。", value := .term sanctionActivity }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜惩办和改造犯罪分子
      | VERB .conj
        -- AI 层级原文：动词短语｜惩办和改造
        | VERB
          | VERB "惩办" =>
              model_word punish : ObjectId := ⟨"cn.constitution.art28.punish"⟩
                at_slot ⟨`punish, .coordination⟩ =>
                  { explanation := "只绑定行动类别，不给出处罚或权限。", value := .term punish }
          | CCONJ "和"
          | VERB "改造" .conj =>
              model_word rehabilitate : ObjectId := ⟨"cn.constitution.art28.rehabilitate"⟩
                at_slot ⟨`rehabilitate, .coordination⟩ =>
                  { explanation := "与惩办分开，不认定任何具体措施。", value := .term rehabilitate }
        -- AI 层级原文：名词短语｜犯罪分子
        | NOUN
          | NOUN "犯罪" =>
              model_word convicted : ObjectId := ⟨"cn.constitution.art28.convicted"⟩
                at_slot ⟨`convicted, .nominal⟩ =>
                  { explanation := "犯罪分子须已有相应依法认定，不能把被指控者当作罪犯。", value := .term convicted }
          | NOUN "分子" =>
              model_word subjects :
                (FactStatus × FactStatus → FactStatus) :=
                (fun (inScope, establishedOffenderStatus) => inScope.and establishedOffenderStatus)
                at_slot ⟨`subjects, .nominal⟩ =>
                  { explanation := "这两项的共同对象是依法认定的犯罪主体，不把被指控者当作罪犯。",
                    value := .term subjects }
    | PUNCT "。"

open maintainPublicOrder in
/-- Class and legal-status evidence concern the same conduct record. Outcome
does not confer enforcement authority or determine any specific measure. -/
def orderDutiesOn (edition : Edition) (scope : FactStatus) (who : OrgId) (incident person : ObjectId)
    (classify : ObjectId → ObjectId → FactStatus)
    (object : ObjectId → ObjectId → ObjectId → FactStatus)
    (recognizedCrime : ObjectId → FactStatus)
    (recognizedStatus : ObjectId → ObjectId → FactStatus) :=
  (modelAt edition).map fun m =>
    let evidence := fun key =>
      if key == convicted then recognizedStatus person incident
      else if key == modernClass then (classify incident modernActivity).and (recognizedCrime incident)
      else if key == historicalClass then (classify incident historicalActivity).and
        (object incident key securityResidual)
      else if key == securityHarm then (classify incident key).and
        (object incident key nationalSecurity)
      else if key == publicOrderHarm then (classify incident key).and
        (object incident key publicSecurity)
      else if key == economicHarm then (classify incident key).and
        ((object incident key economicDomain).and (object incident key socialistEconomyCharacter))
      else if key == separateCrime then (classify incident sanctionActivity).and
        (object incident key sanctionResidual)
      else classify incident key
    m.expected.2.2.2.2 scope who evidence (recognizedCrime incident)

end CnLaw.Semantics.Constitution.PublicOrder

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«028-PublicOrder»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.PublicOrder

private def sentences := article28.reviewProjection.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

#guard (maintainPublicOrder.modelAt .amended1993).any (fun m =>
  m.expected.2.1 (.established, .negated, .established, .negated, .negated) == .established)
#guard (maintainPublicOrder.modelAt .amended1999).any (fun m =>
  m.expected.2.1 (.established, .negated, .established, .negated, .established) == .negated)
#guard (maintainPublicOrder.modelAt .amended2018).any (fun m =>
  m.expected.2.1 (.established, .negated, .negated, .established, .undetermined) == .undetermined)
#guard (maintainPublicOrder.modelAt .amended2018).any (fun m =>
  m.expected.2.1 (.established, .negated, .negated, .established, .established) == .established)
#guard (maintainPublicOrder.modelAt .amended2018).any (fun m =>
  m.expected.2.2.1 (.established, .established, .negated, .negated, .undetermined) == .undetermined &&
  m.expected.2.2.2.1 (.established, .undetermined) == .undetermined)

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    let rs := sentences.filter (fun row => row.source.provision.edition == ref.key)
    (sourceAt? ref 28 1).any fun src =>
      !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

#guard (sentences.filter fun row => ["1999-03-15", "2004-03-14", "2018-03-11"].contains
  row.source.provision.edition).all fun row =>
  row.tree.subtrees.any (fun node => node.children.map (String.join ∘ Tree.tokens) ==
    ["叛国和其他危害国家安全的", "犯罪活动"])

private def securityQuery (e : Edition) (named : ObjectId) (criminalStatus sanctionCrime : FactStatus) :=
  (maintainPublicOrder.modelAt e).map fun m =>
    m.expected.2.2.2.2 .established maintainPublicOrder.state (fun id =>
      if id == maintainPublicOrder.modernClass then criminalStatus
      else if id == named then .established else .negated) sanctionCrime

#guard (securityQuery .amended1993 maintainPublicOrder.historicalClass .negated .negated).any
  (fun r => r.1 == .established)
#guard (securityQuery .amended1999 maintainPublicOrder.historicalClass .established .negated).any
  (fun r => r.1 == .negated)
#guard (securityQuery .amended2018 maintainPublicOrder.treason .undetermined .negated).any
  (fun r => r.1 == .undetermined)
#guard (securityQuery .amended2018 maintainPublicOrder.publicOrderHarm .negated .undetermined).any
  (fun r => r.2.1 == .undetermined && r.2.2.1.all (·.2 == .negated))
#guard (securityQuery .amended2018 maintainPublicOrder.convicted .negated .undetermined).any
  (fun r => r.2.2.1 == [(maintainPublicOrder.punish, .established),
                     (maintainPublicOrder.rehabilitate, .established)])

#guard (securityQuery .amended2018 maintainPublicOrder.publicOrderHarm .negated .undetermined).any
  (fun r => r.2.2.2 == (.duty, maintainPublicOrder.maintain, maintainPublicOrder.order, .established))

private def eraseCrimeModel (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal cat token =>
        if cat.anchor.any (·.slot == `modernClass) then
          .terminal { cat with tokenLayout := .token, anchor := none } token else label
      | _ => label
    RoseTree.node result children
#guard ((maintainPublicOrder.retainedSyntax .amended1999).join).any fun tree =>
  let bad := eraseCrimeModel tree
  (tree.components.map (·.text)) == (bad.components.map (·.text)) &&
  (maintainPublicOrder.retainedSource.evaluate .amended1999 bad).isNone
#guard !(maintainPublicOrder.termOccurrencesAt .amended1993).any (·.spelling == "国家安全")
#guard (maintainPublicOrder.termOccurrencesAt .amended1999).any (fun t =>
  !t.declaresTerm && t.spelling == "国家安全")

private def caseId : ObjectId := ⟨"case.reviewed-record"⟩
private def misalignedCase : ObjectId := ⟨"case.other-record"⟩
private def namedPerson : ObjectId := ⟨"case.person"⟩

private def reviewedCase (classified : ObjectId) (conviction : FactStatus) :=
  orderDutiesOn .amended2018 .established maintainPublicOrder.state caseId namedPerson
    (fun incident cls => if incident == caseId &&
      [maintainPublicOrder.publicOrderHarm, maintainPublicOrder.securityHarm, maintainPublicOrder.modernActivity].contains cls
      then .established else .negated)
    (fun incident act target =>
      if incident == classified &&
        ((act == maintainPublicOrder.publicOrderHarm && target == maintainPublicOrder.publicSecurity) ||
         (act == maintainPublicOrder.securityHarm && target == maintainPublicOrder.nationalSecurity))
      then .established else .negated)
    (fun incident => if incident == caseId then conviction else .negated)
    (fun _ _ => .undetermined)

#guard (reviewedCase caseId .established).any (fun row =>
  row.1 == .established && row.2.1 == .established && row.2.2.1.all (·.2 == .undetermined))
#guard (reviewedCase caseId .undetermined).any (fun row =>
  row.1 == .undetermined && row.2.1 == .undetermined)
#guard (reviewedCase misalignedCase .established).any (fun row =>
  row.1 == .negated && row.2.1 == .negated)
CNLAW-END-TESTS -/
