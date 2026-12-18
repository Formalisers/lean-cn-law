import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：土地归属、征收征用与利用

1988 年变更第四款并增设使用权转让句；2004 年变更第三款并明定补偿。
区分所有权、使用权和行使征收征用权；不凭条文名称或法源版别确认个案权属、批准或处罚。
-/
namespace CnLaw.Semantics.Constitution.Land

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature prohibitUndermine)
open CnLaw.Generated.Constitution.RetainedParagraphs

formalized_article article10
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜城市的土地属于国家所有。
  | S urbanLand source 10 "1"
    -- AI 层级原文：名词短语｜城市的土地
    | NOUN
      -- AI 层级原文：名词短语·修饰｜城市的
      | NOUN .adjunction
        | NOUN "城市"
        | PART "的"
      | NOUN "土地" =>
          model_word root_field land : ObjectId := ⟨"cn.constitution.art10.land"⟩ =>
            { explanation := "土地为所有权的客体；不是所有权本身，也不是使用权。", value := .term land }
    -- AI 层级原文：动词短语｜属于国家所有
    | VERB
      | VERB "属于"
      -- AI 层级原文：名词短语｜国家所有
      | NOUN
        | NOUN "国家" =>
            model_word root_field state : OrgId := stateNature.subject.id =>
              { explanation := "该类土地的所有者；城市类别的个案事实另核。", value := .term state }
        | NOUN "所有"
      , { formalization := fun node =>
            model_phrase root_field applies : (FactStatus → FactStatus → FactStatus) :=
              FactStatus.and => node }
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
            | NOUN "农村"
            | CCONJ "和" []
            -- AI 层级原文：名词短语｜城市郊区
            | NOUN .conj
              | NOUN "城市"
              | NOUN "郊区"
          | PART "的"
        | NOUN "土地"
      | PUNCT "，"
      -- AI 层级原文：介词短语·修饰｜除由法律规定属于国家所有的以外
      | ADP .adjunction
        | ADP "除"
        -- AI 层级原文：从句｜由法律规定属于国家所有的
        | S
          -- AI 层级原文：介词短语·修饰｜由法律
          | ADP .adjunction
            | ADP "由"
            | NOUN "法律"
          | VERB "规定"
          -- AI 层级原文：动词短语｜属于国家所有
          | VERB
            | VERB "属于"
            -- AI 层级原文：名词短语｜国家所有
            | NOUN
              | NOUN "国家"
              | NOUN "所有"
          | PART "的"
        | ADP "以外"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜属于集体所有
      | VERB
        | VERB "属于"
        | NOUN "集体"
        | NOUN "所有"
        , { description := "依法国家所有是农村与城市郊区两类的例外；不知道是否有此例外时，不推定集体所有。",
            formalization := fun node =>
              model_phrase root_field rural :
                (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
                (fun (inScope, rural, suburban, stateByLaw) =>
                  inScope.and ((rural.or suburban).and stateByLaw.not)) => node }
    | PUNCT "；"
    -- AI 层级原文：从句｜宅基地和自留地、自留山，也属于集体所有
    | S
      -- AI 层级原文：名词短语｜宅基地和自留地、自留山
      | NOUN
        | NOUN "宅基地"
        | CCONJ "和" []
        -- AI 层级原文：名词短语｜自留地、自留山
        | NOUN .conj
          | NOUN "自留地"
          | PUNCT "、"
          | NOUN "自留山" .conj
      | PUNCT "，"
      -- AI 层级原文：动词短语｜也属于集体所有
      | VERB
        | ADV "也"
        | VERB "属于"
        | NOUN "集体"
        | NOUN "所有"
        , { description := "分号后明确列出的三类；不把前一分句的除外状语自动带到这三个词上。",
            formalization := fun node =>
              model_phrase root_field listed :
                (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
                (fun (inScope, homestead, reservedPlot, reservedHill) =>
                  inScope.and (homestead.or (reservedPlot.or reservedHill))) => node }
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
            let evaluate ← (exerciseAtNode tree).join
            let take ← takingAtNode tree
            let compensate ← compensationAtNode tree
            return evaluate take.isSome compensate.isSome⟩)
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "本款的权力主体，不等同于已确定具体执行机关。", value := .term state }
    -- AI 层级原文：动词短语｜为了公共利益的需要，可以依照法律规定对土地实行征用
    | VERB
      -- AI 层级原文：介词短语·修饰｜为了公共利益的需要
      | ADP .adjunction
        | ADP "为了"
        -- AI 层级原文：名词短语｜公共利益的需要
        | NOUN
          -- AI 层级原文：名词短语·修饰｜公共利益的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜公共利益
            | NOUN
              | ADJ "公共"
              | NOUN "利益"
            | PART "的"
          | NOUN "需要"
      | PUNCT "，"
      | AUX "可以"
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照"
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律"
          | NOUN "规定"
      -- AI 层级原文：介词短语·修饰｜对土地
      | ADP .adjunction
        | ADP "对"
        | NOUN "土地"
      -- AI 层级原文：动词短语｜实行征用
      | VERB
        | VERB "实行" =>
            model_word exercise :
              (Bool → Bool → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus →
                FactStatus × FactStatus) :=
              (fun hasTaking hasCompensation (inScope, publicNeed, legalBasis, take, requisition, occurred) =>
                let action := (if hasTaking then take else .negated).or requisition
                let power := inScope.and (publicNeed.and (legalBasis.and action))
                (power, if hasCompensation then power.and occurred else .negated))
              at_slot ⟨`exercise, .predicate⟩ =>
                { explanation := "依范围、公共利益和法律依据判断权力；依法行使后另判断本版列明的补偿义务。",
                  value := .term exercise }
        | ([node_version retained_from .enacted1982 through .amended1999 =>
              ClauseTree.writtenToken .VERB "征用",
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
                  | CCONJ "或者"
                  | VERB "征用" .conj
                | ADV "并"
                -- AI 层级原文：动词短语｜给予补偿
                | VERB
                  | VERB "给予"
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
            let evaluate ← (ruleAtNode tree).join
            let rent ← rentalAtNode tree
            return evaluate rent.isSome⟩)
    -- AI 层级原文：名词短语｜任何组织或者个人
    | NOUN
      | DET "任何" .det
      -- AI 层级原文：名词短语｜组织或者个人
      | NOUN
        | NOUN "组织" =>
            use_term prohibitUndermine.organizationTerm => ClauseTree.writtenToken .NOUN spelling
        | CCONJ "或者"
        | NOUN "个人" .conj =>
            use_term prohibitUndermine.personTerm => ClauseTree.writtenToken .NOUN spelling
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
        | VERB "侵占"
        | PUNCT "、"
        | VERB "买卖" .conj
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
              | ADJ "其他"
              | NOUN "形式"
          | ADV "非法" .advmod
          | VERB "转让"
      | NOUN "土地"
    | PUNCT "。"

  -- AI 层级原文：句子｜土地的使用权可以依照法律的规定转让。
  | S transferLandUse source 10 "4" retained_from .amended1988
    -- AI 层级原文：名词短语｜土地的使用权
    | NOUN
      -- AI 层级原文：名词短语·修饰｜土地的
      | NOUN .adjunction
        | NOUN "土地"
        | PART "的"
      -- AI 层级原文：名词短语｜使用权
      | NOUN
        | VERB "使用"
        | NOUN "权" =>
            model_word root_field landUse : ObjectId := ⟨"cn.constitution.art10.landUseRight"⟩ =>
              { explanation := "依法可转让的是土地使用权，不是该土地的所有权。", value := .term landUse }
    -- AI 层级原文：动词短语｜可以依照法律的规定转让
    | VERB
      | AUX "可以"
      -- AI 层级原文：介词短语·修饰｜依照法律的规定
      | ADP .adjunction
        | ADP "依照"
        -- AI 层级原文：名词短语｜法律的规定
        | NOUN
          -- AI 层级原文：名词短语·修饰｜法律的
          | NOUN .adjunction
            | NOUN "法律"
            | PART "的"
          | NOUN "规定"
      | VERB "转让"
      , { formalization := fun node =>
            model_phrase root_field rule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, landUseRight, legalBasis) =>
                  inScope.and (landUseRight.and legalBasis)
                blocked := fun _ => .negated
                effect := .permission } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜一切使用土地的组织和个人必须合理地利用土地。
  | S useLandReasonably source 10 "5"
    -- AI 层级原文：名词短语｜一切使用土地的组织和个人
    | NOUN
      | DET "一切" .det
      -- AI 层级原文：动词短语·修饰｜使用土地的
      | VERB .adjunction
        | VERB "使用"
        | NOUN "土地"
        | PART "的"
      -- AI 层级原文：名词短语｜组织和个人
      | NOUN
        | NOUN "组织" =>
            use_term prohibitUndermine.organizationTerm => ClauseTree.writtenToken .NOUN spelling
        | CCONJ "和" []
        | NOUN "个人" .conj =>
            use_term prohibitUndermine.personTerm => ClauseTree.writtenToken .NOUN spelling
    -- AI 层级原文：动词短语｜必须合理地利用土地
    | VERB
      | AUX "必须"
      -- AI 层级原文：ADV·修饰｜合理地
      | ADV .adjunction
        | ADV "合理"
        | PART "地"
      | VERB "利用"
      | NOUN "土地"
      , { description := "土地使用者负有合理利用义务；并非要求组织和个人共同使用才受约束。",
          formalization := fun node =>
            model_phrase root_field rule :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, organization, person, usesLand) =>
                  inScope.and ((organization.or person).and usesLand)
                blocked := fun _ => .negated
                effect := .duty } => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Land
