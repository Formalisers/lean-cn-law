import CnLaw.Kernel.LegalModel.NormProjection
import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»

/-!
# 宪法总纲：土地归属、征收征用与利用

1988 年变更第四款并增设使用权转让句；2004 年变更第三款并明定补偿。
区分所有权、使用权和行使征收征用权；不凭条文名称或法源版别确认个案权属、批准或处罚。
-/
namespace CnLaw.Semantics.Constitution.Land

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature prohibitUndermine)
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.CollectiveEconomy (boundedRuralRights)

formalized_article article10
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜城市的土地属于国家所有。
  | S urbanLand source 10 "1"
    -- AI 层级原文：名词短语｜城市的土地
    | NOUN
      -- AI 层级原文：名词短语·修饰｜城市的
      | NOUN .adjunction
        | NOUN "城市" =>
            model_word root_field city : ObjectId := ⟨"cn.constitution.art10.urbanArea"⟩ =>
              { explanation := "限制本款所指土地的地域类别，实际区位另核。"
                value := .term city }
        | PART "的" []
      | NOUN "土地" export_term landTerm =>
          model_word root_field land : ObjectId := ⟨"cn.constitution.art10.land"⟩ =>
            { explanation := "土地为所有权的客体；不是所有权本身，也不是使用权。", value := .term land }
    -- AI 层级原文：动词短语｜属于国家所有
    | VERB
      | VERB "属于" =>
          model_word root_field holdingRelation : ObjectId := ⟨"cn.constitution.art10.urbanLandHolding"⟩ =>
            { explanation := "表达城市土地的一般归属，不把土地使用权当作所有权。", value := .term holdingRelation }
      -- AI 层级原文：名词短语｜国家所有
      | NOUN
        | NOUN "国家" =>
            model_word root_field state : OrgId := stateNature.subject.id =>
              { explanation := "该类土地的所有者；城市类别的个案事实另核。", value := .term state }
        | NOUN "所有" =>
            model_word root_field holdingMode : ObjectId := ⟨"cn.constitution.art10.stateLandOwnership"⟩ =>
              { explanation := "中心词是所有权，而非管理或利用。", value := .term holdingMode }
      , { formalization := fun node =>
            model_phrase root_field applies : (FactStatus → FactStatus → FactStatus) :=
              FactStatus.and =>
            model_phrase normEffect : CnLaw.LegalModel.RelationalNormEffect := ⟨.definition, none⟩ =>
            model_phrase urbanHoldingCharacter :
              (PropertyAttribution OrgId (ObjectId × ObjectId)) :=
              ⟨urbanLand.state, (urbanLand.holdingRelation, urbanLand.holdingMode)⟩ =>
            model_phrase ownershipFor :
              (FactStatus → (ObjectId → FactStatus) → FactStatus × Option OrgId) :=
              (fun force classify =>
                let status := applies force ((classify urbanLand.land).and (classify urbanLand.city))
                (status, if status == .established then some urbanLand.state else none)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜农村和城市郊区的土地，除由法律规定属于国家所有的以外，属于集体所有；宅基地和自留地、自留山，也属于集体所有。
  | S collectiveLand source 10 "2"
    -- AI 层级原文：从句｜农村和城市郊区的土地，除由法律规定属于国家所有的以外，属于集体所有
    | S
      -- AI 层级原文：名词短语｜农村和城市郊区的土地
      | NOUN
        -- AI 层级原文：名词短语·修饰｜农村和城市郊区的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜农村和城市郊区
          | NOUN
            | NOUN "农村" =>
                model_word root_field ruralArea : ObjectId := ⟨"cn.constitution.art10.ruralArea"⟩ =>
                  { explanation := "与城市郊区并列；两类同受依法国家所有的例外限制。"
                    value := .term ruralArea }
            | CCONJ "和" []
            -- AI 层级原文：名词短语｜城市郊区
            | NOUN .conj export_term suburbTerm
              | NOUN "城市" =>
                  model_word cityForSuburb : ObjectId := urbanLand.city =>
                    { explanation := "说明与城市的地理联系；不是把郊区当作城市本身。", value := .term cityForSuburb }
              | NOUN "郊区" =>
                  model_word suburbHead : ObjectId := ⟨"cn.constitution.art10.suburbanArea"⟩ =>
                    { explanation := "中心词与农村并列，仍须另外证实具体区位。", value := .term suburbHead }
              , { description := "城市郊区是与农村并列的地域类别，不等同于城市全部土地。"
                  formalization := fun node =>
                    model_phrase root_field suburbanArea : ObjectId := collectiveLand.suburbHead =>
                    model_phrase suburbIdentity :
                      (PropertyAttribution ObjectId ObjectId) :=
                      ⟨suburbanArea, collectiveLand.cityForSuburb⟩ => node }
          | PART "的" []
        | NOUN "土地" =>
            use_term urbanLand.landTerm =>
              model_word root_field ruralLand : ObjectId := urbanLand.land =>
                { explanation := "复用前款的土地客体；此处另有相应的地域和权属条件。"
                  value := .term ruralLand }
      | PUNCT "，"
      -- AI 层级原文：介词短语·修饰｜除由法律规定属于国家所有的以外
      | ADP .adjunction
        | ADP "除"
        -- AI 层级原文：从句｜由法律规定属于国家所有的
        | S
          -- AI 层级原文：介词短语·修饰｜由法律
          | ADP .adjunction
            | ADP "由"
            | NOUN "法律" =>
                model_word exceptionLaw : ObjectId := ⟨"cn.constitution.art10.stateLandExceptionLaw"⟩ =>
                  { explanation := "该宗地的例外须有对其适用的法律依据。", value := .term exceptionLaw }
          | VERB "规定" =>
              model_word exceptionProvision : ObjectId := ⟨"cn.constitution.art10.stateLandExceptionPrescription"⟩ =>
                { explanation := "须有明确的法律规定，不以管理行为推定国家所有。", value := .term exceptionProvision }
          -- AI 层级原文：动词短语｜属于国家所有
          | VERB
            | VERB "属于" =>
                model_word exceptionOwnership : ObjectId := urbanLand.holdingRelation =>
                  { explanation := "明确例外指所有权，不是土地用途改变。", value := .term exceptionOwnership }
            -- AI 层级原文：名词短语｜国家所有
            | NOUN
              | NOUN "国家" =>
                  model_word exceptionOwner : OrgId := urbanLand.state =>
                    { explanation := "同一国家是法定例外可能的权属主体，不从区位推断。", value := .term exceptionOwner }
              | NOUN "所有" =>
                  model_word stateOwnershipHead : ObjectId := ⟨"cn.constitution.art10.stateOwnershipByLaw"⟩ =>
                    { explanation := "该国家所有须在本例外明确有法律规定。", value := .term stateOwnershipHead }
              , { description := "依法国家所有是例外，不从土地名称直接认定权属。"
                  formalization := fun node =>
                    model_phrase root_field stateOwnershipException : ObjectId := collectiveLand.stateOwnershipHead =>
                    model_phrase stateExceptionCharacter :
                      (PropertyAttribution OrgId (ObjectId × ObjectId × ObjectId)) :=
                      ⟨collectiveLand.exceptionOwner, (collectiveLand.exceptionOwnership,
                        collectiveLand.exceptionLaw, collectiveLand.exceptionProvision)⟩ => node }
          | PART "的"
        | ADP "以外"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜属于集体所有
      | VERB
        | VERB "属于" =>
            model_word ruralCollectiveRelation : ObjectId := ⟨"cn.constitution.art10.collectiveLandHolding"⟩ =>
              { explanation := "表示集体所有的默认归属，不覆盖已证的国家例外。", value := .term ruralCollectiveRelation }
        -- AI 层级原文：名词短语｜集体所有
        | NOUN
          | NOUN "集体" =>
              model_word ruralCollectiveHolder : ObjectId := ⟨"cn.constitution.art10.collectiveHolder"⟩ =>
                { explanation := "表示所有者类别，个案是哪一集体另行核实。", value := .term ruralCollectiveHolder }
          | NOUN "所有" =>
              model_word collectiveOwnerHead : ObjectId := ⟨"cn.constitution.art10.collectiveLandOwner"⟩ =>
                { explanation := "权利类型为所有权，不同于使用权。", value := .term collectiveOwnerHead }
          , { description := "集体是所有者类别，不据此认定一个具体集体。"
              formalization := fun node =>
                model_phrase root_field collectiveOwner : ObjectId := collectiveLand.collectiveOwnerHead =>
                model_phrase ruralHoldingCharacter :
                  (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  ⟨collectiveLand.ruralCollectiveHolder, (collectiveLand.ruralCollectiveRelation,
                    collectiveOwner)⟩ => node }
        , { description := "依法国家所有是农村与城市郊区两类的例外；不知道是否有此例外时，不推定集体所有。",
            formalization := fun node =>
              model_phrase root_field rural :
                (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
                (fun (inScope, rural, suburban, stateByLaw) =>
                  inScope.and ((rural.or suburban).and stateByLaw.not)) =>
              model_phrase ruralOwnershipFor :
                (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus) :=
                (fun force classify rights =>
                  rural (force.and (classify collectiveLand.ruralLand), classify collectiveLand.ruralArea,
                    classify collectiveLand.suburbanArea, rights collectiveLand.stateOwnershipException)) =>
              model_phrase ruralOwnershipFromLegalEvidence :
                (FactStatus → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                  (ObjectId → FactStatus) → FactStatus) :=
                (fun force classify proveLaw rights =>
                  ruralOwnershipFor force classify fun kind =>
                    (proveLaw collectiveLand.exceptionLaw collectiveLand.exceptionProvision).and (rights kind)) =>
              model_phrase ruralHolding :
                (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                  FactStatus × Option ObjectId) :=
                (fun force classify rights =>
                  let status := ruralOwnershipFor force classify rights
                  (status, if status == .established then some collectiveLand.collectiveOwner else none)) => node }
    | PUNCT "；"
    -- AI 层级原文：从句｜宅基地和自留地、自留山，也属于集体所有
    | S
      -- AI 层级原文：名词短语｜宅基地和自留地、自留山
      | NOUN
        | NOUN "宅基地" export_term homesteadTerm =>
            model_word root_field homestead : ObjectId := ⟨"cn.constitution.art10.homestead"⟩ =>
              { explanation := "独立列示的土地类别，不从本句确认个案资格或使用范围。"
                value := .term homestead }
        | CCONJ "和" []
        -- AI 层级原文：名词短语｜自留地、自留山
        | NOUN .conj
          | NOUN "自留地" =>
              use_term boundedRuralRights.retainedPlotTerm =>
                model_word root_field reservedPlot : ObjectId := boundedRuralRights.land =>
                  { explanation := "复用第八条的资源术语；这里说明归属而非经营权。"
                    value := .term reservedPlot }
          | PUNCT "、"
          | NOUN "自留山" .conj =>
              use_term boundedRuralRights.retainedHillTerm =>
                model_word root_field reservedHill : ObjectId := boundedRuralRights.hill =>
                  { explanation := "复用第八条的资源术语；这里说明归属而非经营权。"
                    value := .term reservedHill }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜也属于集体所有
      | VERB
        | ADV "也"
        | VERB "属于" =>
            model_word reservedCollectiveRelation : ObjectId := collectiveLand.ruralCollectiveRelation =>
              { explanation := "依据后分句，另列土地也属于集体所有。", value := .term reservedCollectiveRelation }
        -- AI 层级原文：名词短语｜集体所有
        | NOUN
          | NOUN "集体" =>
              model_word reservedCollectiveHolder : ObjectId := collectiveLand.ruralCollectiveHolder =>
                { explanation := "沿用前句所有者类别，不指定一个实际集体。", value := .term reservedCollectiveHolder }
          | NOUN "所有" =>
              model_word reservedOwnershipMode : ObjectId := collectiveLand.collectiveOwner =>
                { explanation := "沿用集体土地所有权，不把使用、承包视作所有。", value := .term reservedOwnershipMode }
          , { description := "沿用前一分句的所有者类别，不搬来前一分句的除外条件。"
              formalization := fun node =>
                model_phrase root_field listedOwner : ObjectId := collectiveLand.reservedOwnershipMode =>
                model_phrase listedHoldingCharacter :
                  (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  ⟨collectiveLand.reservedCollectiveHolder, (collectiveLand.reservedCollectiveRelation, listedOwner)⟩ =>
                  node }
        , { description := "分号后明确列出的三类；不把前一分句的除外状语自动带到这三个词上。",
            formalization := fun node =>
              model_phrase root_field listed :
                (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
                (fun (inScope, homestead, reservedPlot, reservedHill) =>
                  inScope.and (homestead.or (reservedPlot.or reservedHill))) =>
              model_phrase listedOwnershipFor :
                (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
                (fun force classify =>
                  listed (force, classify collectiveLand.homestead, classify collectiveLand.reservedPlot,
                    classify collectiveLand.reservedHill)) =>
              model_phrase listedHolding :
                (FactStatus → (ObjectId → FactStatus) → FactStatus × Option ObjectId) :=
                (fun force classify =>
                  let status := listedOwnershipFor force classify
                  (status, if status == .established then some collectiveLand.listedOwner else none)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家为了公共利益的需要，可以依照法律规定对土地实行征用。
  | S acquireLand source
      (open acquireLand in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 10 3 0
            return {
              source := source
              methods := [.literal]
              conclusion := "国家为公共利益需要，可以依法对土地实行当版列明的取得方式。"
              scopeNote := "2004 年版起须给予补偿；不从本款推断具体主管机关、程序完成或补偿数额。"
            },
         fun _ tree => do
            let evaluate ← (tree.boundWordValueAt ⟨`exercise, .predicate⟩ "实行" exercise).join
            let _ ← (tree.boundWordValueAt ⟨`state, .sentence⟩ "国家" state).join
            let _ ← (tree.boundWordValueAt ⟨`publicQualifier, .nominal⟩ "公共" publicQualifier).join
            let _ ← (tree.boundWordValueAt ⟨`interestHead, .nominal⟩ "利益" interestHead).join
            let _ ← (tree.boundWordValueAt ⟨`acquisitionLaw, .nominal⟩ "法律" acquisitionLaw).join
            let _ ← (tree.boundWordValueAt ⟨`publicInterestNeed, .nominal⟩ "需要" publicInterestNeed).join
            let _ ← (tree.boundWordValueAt ⟨`legalBasis, .nominal⟩ "规定" legalBasis).join
            let _ ← (tree.boundWordValueAt ⟨`land, .modifier⟩ "土地" land).join
            let modality ← (tree.boundWordValueAt ⟨`power, .predicate⟩ "可以" power).join
            guard (modality == .power)
            let take ← tree.boundWordValueAt ⟨`taking, .coordination⟩ "征收" taking
            let old ← tree.boundWordValueAt ⟨`earlierRequisition, .predicate⟩ "征用" earlierRequisition
            let new ← tree.boundWordValueAt ⟨`requisition, .coordination⟩ "征用" requisition
            let compensate ← tree.boundWordValueAt ⟨`compensation, .predicate⟩ "补偿" compensation
            let provision ← tree.boundWordValueAt ⟨`provideCompensation, .predicate⟩ "给予" provideCompensation
            let [_] := [old, new].filterMap id | none
            guard (take.isSome == new.isSome && compensate.isSome == new.isSome &&
              provision.isSome == compensate.isSome)
            let purpose ← (tree.boundWordValueAt ⟨`acquisitionPurpose, .modifier⟩ "为了" acquisitionPurpose).join
            let law ← (tree.boundWordValueAt ⟨`governedBy, .modifier⟩ "依照" governedBy).join
            return evaluate purpose law take.isSome compensate.isSome⟩)
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "本款的权力主体，不等同于已确定具体执行机关。", value := .term state }
    -- AI 层级原文：动词短语｜为了公共利益的需要，可以依照法律规定对土地实行征用
    | VERB
      -- AI 层级原文：介词短语·修饰｜为了公共利益的需要
      | ADP .adjunction
        | ADP "为了" =>
            model_word acquisitionPurpose : (FactStatus → FactStatus → FactStatus) :=
              (fun applicable publicNeed => applicable.and publicNeed)
              at_slot ⟨`acquisitionPurpose, .modifier⟩ =>
                { explanation := "公共利益需要是两种取得方式共同的目的要件，不能由法律依据或补偿事实替代。",
                  value := .term acquisitionPurpose }
        -- AI 层级原文：名词短语｜公共利益的需要
        | NOUN
          -- AI 层级原文：名词短语·修饰｜公共利益的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜公共利益
            | NOUN export_term publicInterestTerm
              | ADJ "公共" =>
                  model_word publicQualifier : ObjectId := ⟨"cn.constitution.art10.publicCharacter"⟩ at_slot ⟨`publicQualifier, .nominal⟩ =>
                    { explanation := "限定利益为公共利益，不能以单方利益代替。", value := .term publicQualifier }
              | NOUN "利益" =>
                  model_word interestHead : ObjectId := ⟨"cn.constitution.art10.publicInterest"⟩ at_slot ⟨`interestHead, .nominal⟩ =>
                    { explanation := "利益与对该利益的实际需要分开核对。", value := .term interestHead }
            | PART "的" []
          | NOUN "需要" =>
              model_word publicInterestNeed : ObjectId := ⟨"cn.constitution.art10.publicInterestNeed"⟩
                at_slot ⟨`publicInterestNeed, .nominal⟩ =>
                  { explanation := "共同限定征收或征用的目的，不以公共利益抽象表述代替实际需要。"
                    value := .term publicInterestNeed }
      | PUNCT "，"
      | AUX "可以" =>
          model_word power : NKind := .power at_slot ⟨`power, .predicate⟩ =>
            { explanation := "在条件成立时的权力，不是个案批准或已行使事实。"
              value := .term power }
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照" =>
            model_word governedBy : (FactStatus → FactStatus → FactStatus) :=
              (fun legalBasis authorizedMode => legalBasis.and authorizedMode)
              at_slot ⟨`governedBy, .modifier⟩ =>
                { explanation := "征收或征用都必须有相应的法律依据；仅有目的或列举名称均不够。",
                  value := .term governedBy }
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律" =>
              model_word acquisitionLaw : ObjectId := ⟨"cn.constitution.art10.applicableAcquisitionLaw"⟩ at_slot ⟨`acquisitionLaw, .nominal⟩ =>
                { explanation := "法律须适用于具体征收或征用，不等同于政策目的。", value := .term acquisitionLaw }
          | NOUN "规定" =>
              model_word legalBasis : ObjectId := ⟨"cn.constitution.art10.acquisitionLegalBasis"⟩
                at_slot ⟨`legalBasis, .nominal⟩ =>
                  { explanation := "对两种取得方式都要求有实际法律依据。"
                    value := .term legalBasis }
      -- AI 层级原文：介词短语·修饰｜对土地
      | ADP .adjunction
        | ADP "对"
        | NOUN "土地" =>
            use_term urbanLand.landTerm =>
              model_word land : ObjectId := urbanLand.land at_slot ⟨`land, .modifier⟩ =>
                { explanation := "征收或征用的客体是土地，不把客体身份本身当成权力依据。"
                  value := .term land }
      -- AI 层级原文：动词短语｜实行征用
      | VERB
        | VERB "实行" =>
            model_word exercise :
              ((FactStatus → FactStatus → FactStatus) → (FactStatus → FactStatus → FactStatus) →
                Bool → Bool →
                FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus →
                FactStatus × FactStatus) :=
              (fun purpose law hasTaking hasCompensation (inScope, publicNeed, legalBasis, take, requisition, occurred) =>
                let action := (if hasTaking then take else .negated).or requisition
                let authority := (purpose inScope publicNeed).and (law legalBasis action)
                (authority, if hasCompensation then authority.and occurred else .negated))
              at_slot ⟨`exercise, .predicate⟩ =>
                { explanation := "依范围、公共利益和法律依据判断权力；依法行使后另判断本版列明的补偿义务。",
                  value := .term exercise }
        | ([node_version retained_from .enacted1982 through .amended1999 =>
              -- AI 层级原文：动词短语｜征用
              (| VERB
                | VERB "征用" =>
                    model_word earlierRequisition : ObjectId := ⟨"cn.constitution.art10.requisition"⟩
                      at_slot ⟨`earlierRequisition, .predicate⟩ =>
                        { explanation := "2004 年以前本款只列征用；不把另一版新增的征收或补偿倒填。"
                          value := .term earlierRequisition }),
            node_version retained_from .amended2004 =>
              -- AI 层级原文：动词短语｜征收或者征用并给予补偿
              (| VERB
                -- AI 层级原文：动词短语｜征收或者征用
                | VERB
                  | VERB "征收" =>
                      model_word taking : ObjectId := ⟨"cn.constitution.art10.expropriation"⟩
                        at_slot ⟨`taking, .coordination⟩ =>
                          { explanation := "2004 年进入本款的独立方式，不与「征用」同一建模。",
                            value := .term taking }
                  | CCONJ "或者" []
                  | VERB "征用" .conj =>
                      model_word requisition : ObjectId := acquireLand.earlierRequisition
                        at_slot ⟨`requisition, .coordination⟩ =>
                          { explanation := "沿用此前的征用；2004 年起与征收为两个独立选项。"
                            value := .term requisition }
                | ADV "并"
                -- AI 层级原文：动词短语｜给予补偿
                | VERB
                  | VERB "给予" =>
                      model_word provideCompensation : ObjectId := ⟨"cn.constitution.art10.provideCompensation"⟩ at_slot ⟨`provideCompensation, .predicate⟩ =>
                        { explanation := "是取得后并列附随的动作，不把给付事实视为征收或征用权力本身。", value := .term provideCompensation }
                  | NOUN "补偿" =>
                      model_word compensation : ObjectId := ⟨"cn.constitution.art10.compensation"⟩
                        at_slot ⟨`compensation, .predicate⟩ =>
                          { explanation := "补偿附随于前面的整个析取，不只配最近的「征用」。",
                            value := .term compensation })])
    | PUNCT "。"

  -- AI 层级原文：句子｜任何组织或者个人不得侵占、买卖、出租或者以其他形式非法转让土地。
  | S prohibitLandTransfer source
      (open prohibitLandTransfer in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let source ← fullStopSentenceAt? ref 10 4 0
            return {
              source := source
              methods := [.literal]
              conclusion := "禁止侵占、买卖及其他形式的非法土地转让；1982 年版另列出租。"
              scopeNote := "删去单列出租不等于授权所有出租；使用权转让与土地出售有别。"
            },
         fun _ tree => do
            let evaluate ← (tree.boundWordValueAt ⟨`rule, .predicate⟩ "不得" rule).join
            let subject ← (tree.boundWordValueAt ⟨`anyone, .nominal⟩ "任何" anyone).join
            guard (subject == .universal)
            let _ ← (tree.boundWordValueAt ⟨`organization, .coordination⟩ "组织" organization).join
            let _ ← (tree.boundWordValueAt ⟨`person, .coordination⟩ "个人" person).join
            let _ ← (tree.boundWordValueAt ⟨`encroach, .coordination⟩ "侵占" encroach).join
            let _ ← (tree.boundWordValueAt ⟨`sell, .coordination⟩ "买卖" sell).join
            let _ ← (tree.boundWordValueAt ⟨`alternativeManner, .nominal⟩ "其他" alternativeManner).join
            let _ ← (tree.boundWordValueAt ⟨`mannerHead, .nominal⟩ "形式" mannerHead).join
            let _ ← (tree.boundWordValueAt ⟨`transfer, .predicate⟩ "转让" transfer).join
            let _ ← (tree.boundWordValueAt ⟨`unlawful, .predicate⟩ "非法" unlawful).join
            let _ ← (tree.boundWordValueAt ⟨`objectLand, .predicate⟩ "土地" objectLand).join
            let rent ← tree.boundWordValueAt ⟨`rental, .predicate⟩ "出租" rental
            return evaluate rent.isSome⟩)
    -- AI 层级原文：名词短语｜任何组织或者个人
    | NOUN
      | DET "任何" .det =>
          model_word anyone : CnLaw.LegalModel.ScopeQuantifier := .universal
            at_slot ⟨`anyone, .nominal⟩ =>
              { explanation := "两类主体均不预先排除。", value := .term anyone }
      -- AI 层级原文：名词短语｜组织或者个人
      | NOUN
        | NOUN "组织" =>
            use_term prohibitUndermine.organizationTerm =>
              model_word organization : ObjectId := ⟨"cn.constitution.art10.organizationTransferActor"⟩
                at_slot ⟨`organization, .coordination⟩ =>
                  { explanation := "组织是一个独立主体分支，不以个人条件代替。"
                    value := .term organization }
        | CCONJ "或者" []
        | NOUN "个人" .conj =>
            use_term prohibitUndermine.personTerm =>
              model_word person : ObjectId := ⟨"cn.constitution.art10.personTransferActor"⟩
                at_slot ⟨`person, .coordination⟩ =>
                  { explanation := "个人是另一个独立分支，不复制第一条的个案判断。"
                    value := .term person }
    -- AI 层级原文：动词短语｜不得侵占、买卖、出租或者以其他形式非法转让土地
    | VERB
      | AUX "不得" =>
          model_word rule :
            (Bool → CnLaw.RulePair.Rule
              (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus ×
                FactStatus × FactStatus × FactStatus × FactStatus)
              NKind FactStatus) :=
            (fun hasRental =>
              { applies := fun (inScope, organization, person, encroaches, trades, rents, transfers, unlawful, land) =>
                  let acts := encroaches.or (trades.or ((if hasRental then rents else .negated).or
                    (transfers.and unlawful)))
                  inScope.and ((organization.or person).and (acts.and land))
                blocked := fun _ => .negated
                effect := .prohibition })
            at_slot ⟨`rule, .predicate⟩ =>
              { explanation := "非法限定末项转让；主体、行为、土地对象和法源范围分别用已核证据。",
                value := .term rule }
      -- AI 层级原文：动词短语｜侵占、买卖、出租或者以其他形式非法转让
      | VERB
        | VERB "侵占" =>
            model_word encroach : ObjectId := ⟨"cn.constitution.art10.encroachLand"⟩
              at_slot ⟨`encroach, .coordination⟩ =>
                { explanation := "这是一条独立的行为分支，不用其它违法行为代替。"
                  value := .term encroach }
        | PUNCT "、"
          , { explanation := "分隔同一并列中的侵占与买卖。", value := .fromSyntax }
        | VERB "买卖" .conj =>
            model_word sell : ObjectId := ⟨"cn.constitution.art10.tradeLand"⟩
              at_slot ⟨`sell, .coordination⟩ =>
                { explanation := "对象是土地，不把下一句有条件的使用权转让并入此项。"
                  value := .term sell }
        | ([node_version retained_from .enacted1982 through .enacted1982 =>
              -- AI 层级原文：动词短语｜、出租
              (| VERB .conj
                | PUNCT "、"
                | VERB "出租" =>
                    model_word rental : ObjectId := ⟨"cn.constitution.art10.rental"⟩
                      at_slot ⟨`rental, .predicate⟩ =>
                        { explanation := "旧版在禁止动作中另列出租；新版不在此单列。", value := .term rental }),
            node_version retained_from .amended1988 absent])
        | CCONJ "或者"
        -- AI 层级原文：动词短语｜以其他形式非法转让
        | VERB .conj
          -- AI 层级原文：介词短语·修饰｜以其他形式
          | ADP .adjunction
            | ADP "以"
            -- AI 层级原文：名词短语｜其他形式
            | NOUN
              | ADJ "其他" =>
                  model_word alternativeManner : ObjectId := ⟨"cn.constitution.art10.otherTransferManner"⟩ at_slot ⟨`alternativeManner, .nominal⟩ =>
                    { explanation := "表示其他方式的开放限定，不另加出租禁令。", value := .term alternativeManner }
              | NOUN "形式" =>
                  model_word mannerHead : ObjectId := ⟨"cn.constitution.art10.transferManner"⟩ at_slot ⟨`mannerHead, .nominal⟩ =>
                    { explanation := "中心词只限定「非法转让」分支，不约束前面的侵占和买卖。", value := .term mannerHead }
          | ADV "非法" .advmod =>
              model_word unlawful : ObjectId := ⟨"cn.constitution.art10.unlawfulTransfer"⟩
                at_slot ⟨`unlawful, .predicate⟩ =>
                  { explanation := "只限定末项转让；不从转让本身推定违法。"
                    value := .term unlawful }
          | VERB "转让" =>
              model_word transfer : ObjectId := ⟨"cn.constitution.art10.transferLand"⟩
                at_slot ⟨`transfer, .predicate⟩ =>
                  { explanation := "须与同层违法限定一起核对。", value := .term transfer }
      | NOUN "土地" =>
          use_term urbanLand.landTerm =>
            model_word objectLand : ObjectId := urbanLand.land
              at_slot ⟨`objectLand, .predicate⟩ =>
                { explanation := "上述行为共同指向土地；不把所有权、使用权和土地本体混为一谈。"
                  value := .term objectLand }
    | PUNCT "。"

  -- AI 层级原文：句子｜土地的使用权可以依照法律的规定转让。
  | S transferLandUse source 10 "4" retained_from .amended1988
    -- AI 层级原文：名词短语｜土地的使用权
    | NOUN export_term landUseRightTerm
      -- AI 层级原文：名词短语·修饰｜土地的
      | NOUN .adjunction
        | NOUN "土地" =>
            use_term urbanLand.landTerm =>
              model_word landObject : ObjectId := urbanLand.land =>
                { explanation := "复用土地术语，但在这里限定使用权的客体。", value := .term landObject }
        | PART "的" []
      -- AI 层级原文：名词短语｜使用权
      | NOUN
        | VERB "使用" =>
            model_word landUseAction : ObjectId := ⟨"cn.constitution.art10.landUse"⟩ =>
              { explanation := "是被赋权的使用行为，并非获得土地所有权。", value := .term landUseAction }
        | NOUN "权" =>
            model_word landUseHead : ObjectId := ⟨"cn.constitution.art10.landUseRight"⟩ =>
              { explanation := "权利客体是使用权本身，不能替换成土地。", value := .term landUseHead }
      , { description := "依法可转让的是土地使用权，不是土地本体或所有权。"
          formalization := fun node =>
            model_phrase root_field landUse : ObjectId := transferLandUse.landUseHead =>
            model_phrase landUseCharacter : (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
              ⟨landUse, (transferLandUse.landObject, transferLandUse.landUseAction)⟩ => node }
    -- AI 层级原文：动词短语｜可以依照法律的规定转让
    | VERB
      | AUX "可以" =>
          model_word root_field modality : NKind := .permission =>
            { explanation := "有法律依据时的允许，并非所有转让都已获批准。"
              value := .term modality }
      -- AI 层级原文：介词短语·修饰｜依照法律的规定
      | ADP .adjunction
        | ADP "依照" =>
            model_word conformingTo :
              ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → FactStatus) :=
              (fun evidence law provision => evidence law provision) =>
              { explanation := "查明适用的法律及该项规定对所问使用权转让的约束，不以土地权属事实替代。",
                value := .term conformingTo }
        -- AI 层级原文：名词短语｜法律的规定
        | NOUN
          -- AI 层级原文：名词短语·修饰｜法律的
          | NOUN .adjunction
            | NOUN "法律" =>
                model_word transferLaw : ObjectId := ⟨"cn.constitution.art10.applicableLandUseTransferLaw"⟩ =>
                  { explanation := "指对使用权转让适用的法源，不以已有使用权代替。", value := .term transferLaw }
            | PART "的" []
          | NOUN "规定" =>
              model_word root_field legalBasis : ObjectId := ⟨"cn.constitution.art10.landUseTransferLegalBasis"⟩ =>
                { explanation := "对使用权转让适用的法律依据，不能用存在使用权代替。"
                  value := .term legalBasis }
          , { formalization := fun node =>
                model_phrase transferBasisCharacter : (PropertyAttribution ObjectId ObjectId) :=
                  ⟨transferLandUse.legalBasis, transferLandUse.transferLaw⟩ => node }
      | VERB "转让" =>
          model_word root_field action : ObjectId := ⟨"cn.constitution.art10.transferLandUseRight"⟩ =>
            { explanation := "区别于前句对土地本身的非法转让。", value := .term action }
      , { formalization := fun node =>
            model_phrase root_field rule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, landUseRight, legalBasis) =>
                  inScope.and (landUseRight.and legalBasis)
                blocked := fun _ => .negated
                effect := .permission } =>
            model_phrase transferStatus :
              (FactStatus → (ObjectId → ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus) :=
              (fun force action basis =>
                if transferLandUse.modality == .permission then
                  rule.activeStatus (force, action transferLandUse.action transferLandUse.landUse,
                    basis transferLandUse.legalBasis)
                else .undetermined) =>
            model_phrase transferStatusFromSource :
              (FactStatus → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force action sourced =>
                transferStatus force action (fun provision =>
                  transferLandUse.conformingTo sourced transferLandUse.transferLaw provision)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜一切使用土地的组织和个人必须合理地利用土地。
  | S useLandReasonably source 10 "5"
    -- AI 层级原文：名词短语｜一切使用土地的组织和个人
    | NOUN
      | DET "一切" .det =>
          model_word root_field anyone : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "对所有经核实的土地使用者适用。", value := .term anyone }
      -- AI 层级原文：动词短语·修饰｜使用土地的
      | VERB .adjunction
        | VERB "使用" =>
            model_word root_field uses : ObjectId := ⟨"cn.constitution.art10.usesLand"⟩ =>
              { explanation := "先核实际使用关系，不以土地所有权代替。", value := .term uses }
        | NOUN "土地" =>
            use_term urbanLand.landTerm =>
              model_word root_field parcel : ObjectId := urbanLand.land =>
                { explanation := "使用活动所指客体沿用本条土地对象。", value := .term parcel }
        | PART "的" []
      -- AI 层级原文：名词短语｜组织和个人
      | NOUN
        | NOUN "组织" =>
            use_term prohibitUndermine.organizationTerm =>
              model_word root_field organization : ObjectId := ⟨"cn.constitution.art10.organizationLandUser"⟩ =>
                { explanation := "属于组织的使用者照样受义务约束。", value := .term organization }
        | CCONJ "和" []
        | NOUN "个人" .conj =>
            use_term prohibitUndermine.personTerm =>
              model_word root_field person : ObjectId := ⟨"cn.constitution.art10.personLandUser"⟩ =>
                { explanation := "个人使用者独立适用，不要求组织共同使用。", value := .term person }
    -- AI 层级原文：动词短语｜必须合理地利用土地
    | VERB
      | AUX "必须" =>
          model_word root_field modality : NKind := .duty =>
            { explanation := "依法定条件触发现行义务，不预断用地已合理。", value := .term modality }
      -- AI 层级原文：ADV·修饰｜合理地
      | ADV .adjunction
        | ADV "合理" =>
            model_word root_field reasonable : ObjectId := ⟨"cn.constitution.art10.reasonableLandUse"⟩ =>
              { explanation := "限定利用方式，是义务内容而不是对实际行为合规的判断。"
                value := .term reasonable }
        | PART "地" []
      | VERB "利用" =>
          model_word root_field useAction : ObjectId := ⟨"cn.constitution.art10.utilizeLand"⟩ =>
            { explanation := "义务所约束的是实际利用行为，不改变土地归属。"
              value := .term useAction }
      | NOUN "土地" =>
          use_term urbanLand.landTerm =>
            model_word root_field dutyParcel : ObjectId := urbanLand.land =>
              { explanation := "合理利用的对象是前面的同一类土地。", value := .term dutyParcel }
      , { description := "土地使用者负有合理利用义务；并非要求组织和个人共同使用才受约束。",
          formalization := fun node =>
            model_phrase root_field rule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, organization, person, usesLand) =>
                  inScope.and ((organization.or person).and usesLand)
                blocked := fun _ => .negated
                effect := .duty } =>
            model_phrase dutyFor :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) →
                FactStatus × Option (NKind × ObjectId × ObjectId × ObjectId)) :=
              (fun force classified used =>
                let status :=
                  if useLandReasonably.anyone == .universal && useLandReasonably.parcel == useLandReasonably.dutyParcel &&
                     useLandReasonably.modality == .duty then
                    rule.activeStatus (force, classified useLandReasonably.organization,
                      classified useLandReasonably.person, used useLandReasonably.uses useLandReasonably.parcel)
                  else .undetermined
                (status, if status == .established then
                  some (useLandReasonably.modality, useLandReasonably.useAction,
                    useLandReasonably.reasonable, useLandReasonably.dutyParcel)
                else none)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Land

/- CNLAW-EMBEDDED-TESTS
import CnLawNormVerify.ArticleAlignment
import CnLawNational.N.Constitution.S001
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Generated.Constitution.RetainedParagraphs
open CnLaw.Semantics.Constitution.Land

private def rows := article10.reviewProjection.sentences
#guard rows.length == 35
#guard (rows.filter (·.source.provision.paragraph == "4")).length == 11
#guard (rows.filter (·.legacyDeclarationKey == `transferLandUse)).length == 5
#guard (rows.filter (·.legacyDeclarationKey == `transferLandUse)).all
  (·.source.provision.paragraph == "4")

#guard urbanLand.model.expected.applies .established .undetermined == .undetermined
#guard collectiveLand.model.expected.rural (.established, .negated, .established, .negated) == .established
#guard collectiveLand.model.expected.rural (.established, .negated, .established, .established) == .negated
#guard collectiveLand.model.expected.rural (.established, .established, .negated, .undetermined) == .undetermined
#guard collectiveLand.model.expected.listed (.established, .negated, .established, .negated) == .established

-- The returned statuses are power under this paragraph and the accompanying
-- compensation duty stated here, not actual compensation or duties under other laws.
#guard (acquireLand.modelAt .amended1999).any (fun m =>
  m.expected (.established, .established, .established, .established, .negated, .established)
    == (.negated, .negated))
#guard (acquireLand.modelAt .amended1999).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .established)
    == (.established, .negated))
#guard (acquireLand.modelAt .amended2004).any (fun m =>
  m.expected (.established, .established, .established, .established, .negated, .established)
    == (.established, .established))
#guard (acquireLand.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .established)
    == (.established, .established))
#guard (acquireLand.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .undetermined, .negated, .established, .established)
    == (.undetermined, .undetermined))
#guard (acquireLand.modelAt .amended2018).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .negated)
    == (.established, .negated))

private def rentalOnly : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus ×
    FactStatus × FactStatus × FactStatus × FactStatus :=
  (.established, .negated, .established, .negated, .negated, .established, .negated, .undetermined, .established)
#guard (prohibitLandTransfer.modelAt .enacted1982).any
  (fun m => m.expected.activeStatus rentalOnly == .established)
#guard (prohibitLandTransfer.modelAt .amended1988).any
  (fun m => m.expected.activeStatus rentalOnly == .negated)
#guard (prohibitLandTransfer.modelAt .amended2018).any (fun m =>
  m.expected.activeStatus
    (.established, .established, .negated, .negated, .negated, .negated, .established, .undetermined, .established)
    == .undetermined)

#guard transferLandUse.model.expected.rule.effect == .permission
#guard transferLandUse.model.expected.rule.activeStatus (.established, .negated, .established) == .negated
#guard transferLandUse.model.expected.rule.activeStatus (.established, .established, .undetermined) == .undetermined
#guard useLandReasonably.model.expected.rule.effect == .duty
#guard useLandReasonably.model.expected.rule.activeStatus (.established, .negated, .established, .established)
  == .established

#guard [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018].all
  (fun e => (editionFamily.reference? e).any fun ref =>
    [1, 2, 3, 4, 5].all fun p =>
      let rs := rows.filter (fun row =>
        row.source.provision.edition == ref.key && row.source.provision.paragraph == toString p)
      (sourceAt? ref 10 p).any fun src =>
        !rs.isEmpty && String.join (rs.map (·.source.quotation)) == src.quotation)

private def rewriteRequisition (tree : ClauseTree ReviewTypeBinding) (move : Bool) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let label := match tag with
      | .terminal category token =>
        if token.text == "征用" then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else if move && token.text == "征收" then
          let wrong : Anchor := ⟨`requisition, .coordination⟩
          .terminal { category with tokenLayout := .anchored wrong, anchor := some wrong } token
        else tag
      | _ => tag
    RoseTree.node label children

private def rejectsMissingOrMovedRequisition (e : Edition) (move : Bool) : Bool :=
  ((acquireLand.retainedSyntax e).join).any fun input =>
    let bad := rewriteRequisition input move
    (bad.components.map (·.text)) == (input.components.map (·.text)) &&
    (acquireLand.retainedSource.evaluate e bad).isNone

#guard rejectsMissingOrMovedRequisition .amended1999 false
#guard rejectsMissingOrMovedRequisition .amended2004 false
#guard rejectsMissingOrMovedRequisition .amended2004 true
#guard ((acquireLand.retainedSyntax .amended2004).join).any fun tree =>
  ((rewriteRequisition tree true).boundWordValueAt ⟨`requisition, .coordination⟩
    "征用" acquireLand.requisition).isNone
#guard acquireLand.requisition == acquireLand.earlierRequisition

#guard urbanLand.ownershipFor .established
  (fun key => if key == urbanLand.city || key == urbanLand.land then .established else .negated) ==
  (.established, some urbanLand.state)
#guard urbanLand.ownershipFor .established
  (fun key => if key == urbanLand.land then .established else .undetermined) == (.undetermined, none)
#guard [collectiveLand.ruralArea, collectiveLand.suburbanArea].all fun area =>
  let classify := fun key =>
    if key == collectiveLand.ruralLand || key == area then .established else .negated
  collectiveLand.ruralOwnershipFor .established classify (fun _ => .negated) == .established &&
  collectiveLand.ruralOwnershipFor .established classify (fun _ => .established) == .negated &&
  collectiveLand.ruralOwnershipFor .established classify (fun _ => .undetermined) == .undetermined
#guard [collectiveLand.homestead, collectiveLand.reservedPlot, collectiveLand.reservedHill].all fun kind =>
  collectiveLand.listedOwnershipFor .established
    (fun key => if key == kind then .established else .negated) == .established
#guard (acquireLand.modelAt .amended2004).any (fun m =>
  m.expected (.established, .established, .established, .established, .negated, .negated)
    == (.established, .negated))
#guard (acquireLand.modelAt .amended2004).any (fun m =>
  m.expected (.established, .established, .established, .negated, .established, .undetermined)
    == (.established, .undetermined))

#guard transferLandUse.landUse != urbanLand.land
#guard transferLandUse.transferStatus .established
  (fun action target =>
    if action == transferLandUse.action && target == transferLandUse.landUse
    then .established else .negated)
  (fun key => if key == transferLandUse.legalBasis then .established else .undetermined)
  == .established
#guard transferLandUse.transferStatus .established
  (fun _ target => if target == urbanLand.land then .established else .negated)
  (fun _ => .established) == .negated
#guard transferLandUse.transferStatus .established
  (fun _ _ => .established) (fun _ => .undetermined) == .undetermined

#guard [useLandReasonably.organization, useLandReasonably.person].all fun subject =>
  useLandReasonably.dutyFor .established
    (fun key => if key == subject then .established else .negated)
    (fun action target => if action == useLandReasonably.uses && target == urbanLand.land
      then .established else .undetermined) ==
    (.established, some (.duty, useLandReasonably.useAction, useLandReasonably.reasonable, urbanLand.land))
#guard useLandReasonably.dutyFor .established (fun _ => .established)
  (fun _ _ => .undetermined) == (.undetermined, none)

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  let spell := fun node => String.join ((PhraseStructure.Tree.terminals node).map (·.2))
  row.tree.subtrees.any (fun node => spell node == whole &&
    parts.all (fun part => node.children.any (fun child => spell child == part)))

#guard (rows.filter (·.legacyDeclarationKey == `prohibitLandTransfer)).all fun row =>
  childrenHave row "以其他形式非法转让" ["以其他形式", "非法", "转让"]
#guard (rows.filter (fun row => row.legacyDeclarationKey == `acquireLand &&
  row.source.quotation.endsWith "并给予补偿。")).all fun row =>
  childrenHave row "征收或者征用并给予补偿" ["征收或者征用", "并", "给予补偿"]
#guard transferLandUse.termEntries.any (fun occurrence =>
  occurrence.declaresTerm && occurrence.spelling == "土地的使用权" &&
    occurrence.source.provision.edition == "1988-04-12" &&
    !(occurrence.recordedWindows.any (fun window => window.1 == "1982-12-04")))

#guard collectiveLand.ruralHolding .established
  (fun key => if key == collectiveLand.ruralLand || key == collectiveLand.ruralArea
    then .established else .negated) (fun _ => .undetermined) == (.undetermined, none)
#guard collectiveLand.listedHolding .established
  (fun key => if key == collectiveLand.homestead then .established else .negated) ==
    (.established, some collectiveLand.collectiveOwner)

private def suburbanLandEvidence (id : CnLaw.Objects.ObjectId) : FactStatus :=
  if id == collectiveLand.ruralLand || id == collectiveLand.suburbanArea then .established else .negated

#guard urbanLand.urbanHoldingCharacter.subject == urbanLand.state
#guard collectiveLand.suburbIdentity.subject == collectiveLand.suburbanArea
#guard collectiveLand.suburbIdentity.property == urbanLand.city
#guard collectiveLand.suburbanArea != urbanLand.city
#guard collectiveLand.ruralOwnershipFromLegalEvidence .established suburbanLandEvidence
  (fun _ _ => .undetermined) (fun _ => .established) == .undetermined
#guard collectiveLand.ruralOwnershipFromLegalEvidence .established suburbanLandEvidence
  (fun statute rule =>
    if statute == collectiveLand.exceptionLaw && rule == collectiveLand.exceptionProvision
    then .established else .negated)
  (fun id => if id == collectiveLand.stateOwnershipException then .established else .negated) == .negated
#guard collectiveLand.listedHoldingCharacter == collectiveLand.ruralHoldingCharacter

private def hasCompensationAction (edition : Edition) : Bool :=
  ((acquireLand.retainedSyntax edition).join).any fun tree =>
    ((tree.boundWordValueAt ⟨`provideCompensation, .predicate⟩ "给予" acquireLand.provideCompensation).join).isSome

#guard [Edition.enacted1982, .amended1988, .amended1993, .amended1999].all
  (fun e => !hasCompensationAction e)
#guard [Edition.amended2004, .amended2018].all hasCompensationAction
#guard transferLandUse.landUseCharacter.subject == transferLandUse.landUse
#guard transferLandUse.landUseCharacter.property.1 == urbanLand.land
#guard transferLandUse.landUse != urbanLand.land
#guard transferLandUse.transferBasisCharacter.subject == transferLandUse.legalBasis

private def transferWithSource (object law provision : CnLaw.Objects.ObjectId)
    (effect : Organization.FactStatus) :=
  transferLandUse.transferStatusFromSource .established
    (fun action target =>
      if action == transferLandUse.action && target == object then .established else .negated)
    (fun statute rule =>
      if statute == law && rule == provision then effect else .undetermined)

#guard transferWithSource transferLandUse.landUse transferLandUse.transferLaw
  transferLandUse.legalBasis .established == .established
#guard transferWithSource transferLandUse.landUse transferLandUse.transferLaw
  transferLandUse.legalBasis .negated == .negated
#guard transferWithSource transferLandUse.landUse transferLandUse.transferLaw
  transferLandUse.legalBasis .undetermined == .undetermined
#guard transferWithSource transferLandUse.landUse ⟨"case.unrelated-statute"⟩
  transferLandUse.legalBasis .established == .undetermined
#guard transferWithSource transferLandUse.landUse transferLandUse.transferLaw
  ⟨"case.unrelated-provision"⟩ .established == .undetermined
#guard transferWithSource urbanLand.land transferLandUse.transferLaw
  transferLandUse.legalBasis .established == .negated

#guard [Edition.amended2004, .amended2018].all (fun edition =>
  (acquireLand.modelAt edition).any fun m =>
    [(FactStatus.established, FactStatus.negated), (.negated, .established)].all fun (taking, requisition) =>
      m.expected (.established, .negated, .established, taking, requisition, .established) ==
        (.negated, .negated) &&
      m.expected (.established, .established, .established, taking, requisition, .undetermined) ==
        (.established, .undetermined))

namespace UrbanOwnershipChecks
open CnLawNormVerify.ArticleAlignment CnLaw.Objects NormSemanticsPilot
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

private def current := urbanLandHistory.ruleAt ⟨.amended2018, by decide⟩
private def statute := CnLawNational.S.Constitution.S001.statute
private def snapshot : Snapshot :=
  ⟨statute.id, statute.effectiveDate, CnLawNational.N.Constitution.S001.items, []⟩
#guard snapshotMatchesSource snapshot statute current.provision.edition

private def articles : List CompiledArticle := normverify_compiled_articles
private def effects : List CompiledRelation := normverify_relational_effects

private abbrev OwnershipQuery :=
  FactStatus → (ObjectId → FactStatus) → FactStatus × Option OrgId

-- The independent record describes ownership. The three-valued evidence
-- policy is a separate check of the executable model, including missing facts.
private def validOwnership (query : OwnershipQuery) : Bool :=
  let m := current.expected
  let holding := urbanLand.urbanHoldingCharacter
  let statuses : List FactStatus := [.established, .negated, .undetermined]
  m.city.key == "cn.constitution.art10.urbanArea" && m.land.key == "cn.constitution.art10.land" &&
  m.state == stateNature.subject.id && holding.subject == m.state &&
  holding.property == (m.holdingRelation, m.holdingMode) &&
  m.holdingRelation.key == "cn.constitution.art10.urbanLandHolding" &&
  m.holdingMode.key == "cn.constitution.art10.stateLandOwnership" &&
  statuses.all fun force => statuses.all fun land => statuses.all fun city =>
    let facts := fun key => if key == m.land then land else if key == m.city then city else .undetermined
    let status := FactStatus.all [force, land, city]
    m.applies force (land.and city) == status &&
    query force facts == (status, if status == .established then some stateNature.subject.id else none)

-- Select by the model's versioned source and discovered declaration. The
-- snapshot supplies no input to the model or the subject/predicate split.
private def compareOwnership (base : Snapshot) (bindings : List CompiledRelation)
    (query : OwnershipQuery := urbanLand.ownershipFor) :=
  let results := comparePayloads base articles bindings fun name sentence effect => do
    guard (sentence.source == current.reading.source &&
      name == (``urbanLand.ownershipFor).getPrefix && effect.distribution.isNone &&
      validOwnership query)
    simplePredication sentence effect.kind
  results.filter fun (source, _) => source.provision.article == current.provision.article

private def verdict (base : Snapshot) (bindings : List CompiledRelation)
    (query : OwnershipQuery := urbanLand.ownershipFor) :=
  (compareOwnership base bindings query).filterMap fun (source, result) =>
    if source == current.reading.source then some result else none

#guard verdict snapshot effects == [.agrees]
#guard (compareOwnership snapshot effects) ==
  (rows.filter (·.source.provision.edition == snapshot.edition)).map fun row =>
    (row.source, if row.source == current.reading.source then .agrees else .unavailable)
#guard verdict snapshot [] == [.unavailable]
#guard verdict snapshot (effects ++ effects) == [.unavailable]
#guard verdict { snapshot with items := [] } effects == [.unavailable]
#guard verdict { snapshot with items := snapshot.items ++ snapshot.items } effects == [.unavailable]
#guard
  let earlier := compareOwnership { snapshot with edition := "2004-03-14" } effects
  !earlier.isEmpty && earlier.all (·.2 == .unavailable)
#guard verdict { snapshot with items := snapshot.items.map fun item =>
    { item with rules := item.rules.map fun r => { r with who := r.what, what := r.who } } }
  effects == [.differs]
#guard verdict snapshot (effects.map fun row =>
  { row with effect := { row.effect with kind := .power } }) == [.differs]

-- A query that substitutes parcel evidence for location incorrectly awards
-- ownership outside the city. Its wording and modality are unchanged.
#guard verdict snapshot effects (fun force classify =>
  urbanLand.ownershipFor force fun key =>
    classify (if key == urbanLand.city then urbanLand.land else key)) == [.unavailable]

end UrbanOwnershipChecks
CNLAW-END-TESTS -/
