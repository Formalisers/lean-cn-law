import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-!
# 宪法总纲：个体、私营和其他非公有制经济

1988 年增加私营经济条款，1999 年改写经济地位，2004 年扩展保障并明示依法监管。
经济地位、允许存在发展、保护合法权益、促进发展和监督管理分别建模。
-/
namespace CnLaw.Semantics.Constitution.NonPublicEconomy

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.LegalModel CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)
open CnLaw.Generated.Constitution.RetainedParagraphs

formalized_article article11
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜在法律规定范围内的城乡劳动者个体经济，是社会主义公有制经济的补充。
  | S individualSupplement source 11 "1" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：名词短语｜在法律规定范围内的城乡劳动者个体经济
    | NOUN
      -- AI 层级原文：介词短语·修饰｜在法律规定范围内的
      | ADP .adjunction
        | ADP "在"
        -- AI 层级原文：名词短语｜法律规定范围
        | NOUN
          | NOUN "法律"
          | NOUN "规定"
          | NOUN "范围"
        | ADP "内"
        | PART "的"
      -- AI 层级原文：名词短语｜城乡劳动者个体经济
      | NOUN
        -- AI 层级原文：名词短语·修饰｜城乡劳动者
        | NOUN .adjunction
          | NOUN "城乡"
          | NOUN "劳动者"
        -- AI 层级原文：名词短语｜个体经济
        | NOUN export_term individualEconomyTerm
          | ADJ "个体"
          | NOUN "经济"
          , { formalization := fun node =>
                model_phrase root_field individualEconomy : ObjectId :=
                  ⟨"cn.constitution.art11.individualEconomy"⟩ => node }
      , { description := "在法律规定范围内的限制作用于所说的城乡劳动者个体经济。",
          formalization := fun node =>
            model_phrase root_field supplement :
              (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inScope, individualWorkersEconomy, withinLaw) =>
                inScope.and (individualWorkersEconomy.and withinLaw)) => node }
    | PUNCT "，"
    | AUX "是"
    -- AI 层级原文：名词短语｜社会主义公有制经济的补充
    | NOUN
      -- AI 层级原文：名词短语·修饰｜社会主义公有制经济的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜社会主义公有制经济
        | NOUN
          | NOUN "社会主义"
          | NOUN "公有制"
          | NOUN "经济"
        | PART "的"
      | NOUN "补充"
    | PUNCT "。"

  -- AI 层级原文：句子｜国家允许私营经济在法律规定的范围内存在和发展。
  | S permitPrivateEconomy source 11 "3" retained_from .amended1988 through .amended1993
    | NOUN "国家"
    -- AI 层级原文：动词短语｜允许私营经济在法律规定的范围内存在和发展
    | VERB
      | VERB "允许"
      -- AI 层级原文：从句｜私营经济在法律规定的范围内存在和发展
      | S
        -- AI 层级原文：名词短语｜私营经济
        | NOUN export_term privateEconomyTerm
          | ADJ "私营"
          | NOUN "经济"
          , { formalization := fun node =>
                model_phrase root_field privateEconomy : ObjectId :=
                  ⟨"cn.constitution.art11.privateEconomy"⟩ => node }
        -- AI 层级原文：动词短语｜在法律规定的范围内存在和发展
        | VERB
          -- AI 层级原文：介词短语·修饰｜在法律规定的范围内
          | ADP .adjunction
            | ADP "在"
            -- AI 层级原文：名词短语｜法律规定的范围
            | NOUN
              -- AI 层级原文：名词短语·修饰｜法律规定的
              | NOUN .adjunction
                -- AI 层级原文：名词短语｜法律规定
                | NOUN
                  | NOUN "法律"
                  | NOUN "规定"
                | PART "的"
              | NOUN "范围"
            | ADP "内"
          -- AI 层级原文：动词短语｜存在和发展
          | VERB
            | VERB "存在"
            | CCONJ "和"
            | VERB "发展" .conj
      , { description := "存在、发展共受法律范围限制，不替代经营许可或个案审批。",
          formalization := fun node =>
            model_phrase root_field permission :
              (CnLaw.RulePair.Rule
                (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, privateEconomy, withinLaw, exist, develop) =>
                  inScope.and ((privateEconomy.and withinLaw).and (exist.or develop))
                blocked := fun _ => .negated
                effect := .permission } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜在法律规定范围内的个体经济、私营经济等非公有制经济，是社会主义市场经济的重要组成部分。
  | S marketComponent source 11 "1" retained_from .amended1999
    -- AI 层级原文：名词短语｜在法律规定范围内的个体经济、私营经济等非公有制经济
    | NOUN
      -- AI 层级原文：介词短语·修饰｜在法律规定范围内的
      | ADP .adjunction
        | ADP "在"
        -- AI 层级原文：名词短语｜法律规定范围
        | NOUN
          | NOUN "法律"
          | NOUN "规定"
          | NOUN "范围"
        | ADP "内"
        | PART "的"
      -- AI 层级原文：名词短语｜个体经济、私营经济等非公有制经济
      | NOUN
        -- AI 层级原文：名词短语·修饰｜个体经济、私营经济等
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜个体经济
          | NOUN
            | ADJ "个体"
            | NOUN "经济"
            , { formalization := fun node => use_term individualSupplement.individualEconomyTerm => node }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜私营经济
          | NOUN .conj
            | ADJ "私营"
            | NOUN "经济"
            , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
          | PART "等"
        -- AI 层级原文：名词短语｜非公有制经济
        | NOUN export_term nonPublicEconomyTerm
          | ADJ "非公有制"
          | NOUN "经济"
          , { formalization := fun node =>
                model_phrase root_field nonPublicEconomy : ObjectId :=
                  ⟨"cn.constitution.art11.nonPublicEconomy"⟩ => node }
      , { description := "「等」不封闭非公有制经济的范围；其他类别仍须有证据，法律范围限定整个类目。",
          formalization := fun node =>
            model_phrase root_field component :
              (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inScope, individual, privateEconomy, otherNonPublic, withinLaw) =>
                inScope.and ((individual.or (privateEconomy.or otherNonPublic)).and withinLaw)) => node }
    | PUNCT "，"
    | AUX "是"
    -- AI 层级原文：名词短语｜社会主义市场经济的重要组成部分
    | NOUN
      -- AI 层级原文：名词短语·修饰｜社会主义市场经济的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜社会主义市场经济
        | NOUN export_term marketEconomyTerm
          | NOUN "社会主义"
          | NOUN "市场"
          | NOUN "经济"
          , { formalization := fun node =>
                model_phrase root_field marketEconomy : ObjectId :=
                  ⟨"cn.constitution.art11.socialistMarketEconomy"⟩ => node }
        | PART "的"
      | ADJ "重要" .amod
      | VERB "组成"
      | NOUN "部分"
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护个体经济的合法的权利和利益。
  | S protectRights source
      (open protectRights in
        ⟨fun edition => do
            let ref ← editionFamily.reference? edition
            let newer := (editionFamily.recordedFrom articleEditionDefaults.windows .amended1999).contains edition
            let source ← if newer then fullStopSentenceAt? ref 11 2 0
              else fullStopSentenceAt? ref 11 1 1
            return {
              source := source
              methods := [.literal]
              conclusion := "保护当版所列经济的合法权利和利益。"
              scopeNote := "旧版首款第二句仅列个体；1999 年移到第二款并列私营，2004 年扩至其他非公有制经济。"
            },
         fun _ tree => do
            let protect ← (protectionAtNode tree).join
            let privateEconomy ← privateScopeAtNode tree
            let other ← otherScopeAtNode tree
            let owner ← (tree.boundWordValueAt ⟨`state, .sentence⟩ "国家" state).join
            let right ← (tree.boundWordValueAt ⟨`right, .coordination⟩ "权利" right).join
            let interest ← (tree.boundWordValueAt ⟨`interest, .coordination⟩ "利益" interest).join
            let lawful ← (tree.boundWordValueAt ⟨`lawfulness, .modifier⟩ "合法" lawfulness).join
            let rule := protect privateEconomy.isSome other.isSome
            return (rule, fun (inScope : FactStatus) (actor : OrgId)
                (classify : ObjectId → FactStatus) (legal : ObjectId → ObjectId → FactStatus) =>
              [right, interest].map fun target =>
                (rule.effect, target,
                  rule.activeStatus
                    (if actor == owner then inScope else .negated,
                     classify individualSupplement.individualEconomy,
                     privateEconomy.elim .negated classify,
                     other.elim .negated classify,
                     legal lawful target)))⟩)
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "国家负有保障职责，不直接指定负责处理个案的机关。", value := .term state }
    -- AI 层级原文：动词短语｜保护个体经济的合法的权利和利益
    | VERB
      | VERB "保护" =>
          model_word protection :
            (Bool → Bool → CnLaw.RulePair.Rule
              (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
            (fun hasPrivate hasOther =>
              { applies := fun (inScope, individual, privateEconomy, other, lawfulInterest) =>
                  let covered := individual.or
                    ((if hasPrivate then privateEconomy else .negated).or (if hasOther then other else .negated))
                  inScope.and (covered.and lawfulInterest)
                blocked := fun _ => .negated
                effect := .duty })
            at_slot ⟨`protection, .predicate⟩ =>
              { explanation := "主体类别之外，还须有权利或利益合法的证据。", value := .term protection }
      -- AI 层级原文：名词短语｜个体经济的合法的权利和利益
      | NOUN
        -- AI 层级原文：名词短语·修饰｜个体经济的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜个体经济
          | NOUN
            | ADJ "个体"
            | NOUN "经济"
            , { formalization := fun node => use_term individualSupplement.individualEconomyTerm => node }
          | ([node_version retained_from .enacted1982 through .amended1993 absent,
              node_version retained_from .amended1999 =>
                -- AI 层级原文：名词短语｜、私营经济
                (| NOUN
                  | PUNCT "、"
                  | ADJ "私营" =>
                      model_word privateScope : ObjectId := permitPrivateEconomy.privateEconomy
                        at_slot ⟨`privateScope, .nominal⟩ =>
                        { explanation := "此句自 1999 年起另列私营经济。", value := .term privateScope }
                  | NOUN "经济")])
          | ([node_version retained_from .enacted1982 through .amended1999 absent,
              node_version retained_from .amended2004 =>
                -- AI 层级原文：名词短语｜等非公有制经济
                (| NOUN
                  | PART "等"
                  | ADJ "非公有制" =>
                      model_word otherScope : ObjectId := marketComponent.nonPublicEconomy
                        at_slot ⟨`otherScope, .nominal⟩ =>
                        { explanation := "2004 年本句扩到其他经查属非公有制的经济。", value := .term otherScope }
                  | NOUN "经济")])
          | PART "的"
        -- AI 层级原文：形容词短语·修饰｜合法的
        | ADJ .adjunction
          | ADJ "合法" =>
              model_word lawfulness : ObjectId := ⟨"cn.constitution.art11.lawfulProtectionObject"⟩
                at_slot ⟨`lawfulness, .modifier⟩ =>
                  { explanation := "权利与利益各自需要合法性证据。", value := .term lawfulness }
          | PART "的"
        -- AI 层级原文：名词短语｜权利和利益
        | NOUN
          | NOUN "权利" =>
              model_word right : ObjectId := ⟨"cn.constitution.art11.protectedRight"⟩
                at_slot ⟨`right, .coordination⟩ =>
                  { explanation := "保护客体之一，与利益分别取证。", value := .term right }
          | CCONJ "和"
          | NOUN "利益" .conj =>
              model_word interest : ObjectId := ⟨"cn.constitution.art11.protectedInterest"⟩
                at_slot ⟨`interest, .coordination⟩ =>
                  { explanation := "不从权利合法直接推出利益合法。", value := .term interest }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家通过行政管理，指导、帮助和监督个体经济。
  | S administerIndividual source 11 "2" retained_from .enacted1982 through .amended1993
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id =>
          { explanation := "国家是本句三项行为的主体。", value := .term state }
    -- AI 层级原文：动词短语｜通过行政管理，指导、帮助和监督个体经济
    | VERB
      -- AI 层级原文：介词短语·修饰｜通过行政管理
      | ADP .adjunction
        | ADP "通过"
        -- AI 层级原文：名词短语｜行政管理
        | NOUN export_term administrativeMeansTerm
          | NOUN "行政"
          | NOUN "管理" =>
              model_word administrativeMeans : ObjectId := ⟨"cn.constitution.art11.administrativeMeans"⟩ =>
                { explanation := "三项行为共用的途径是整个行政管理，不是任意管理。"
                  value := .term administrativeMeans }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜指导、帮助和监督
      | VERB
        | VERB "指导" =>
            model_word guideIndividual : ObjectId := ⟨"cn.constitution.art11.guideIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。", value := .term guideIndividual }
        | PUNCT "、"
        | VERB "帮助" .conj =>
            model_word helpIndividual : ObjectId := ⟨"cn.constitution.art11.helpIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。", value := .term helpIndividual }
        | CCONJ "和"
        | VERB "监督" .conj =>
            model_word superviseIndividual : ObjectId := ⟨"cn.constitution.art11.superviseIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。", value := .term superviseIndividual }
      -- AI 层级原文：名词短语｜个体经济
      | NOUN
        | ADJ "个体"
        | NOUN "经济"
        , { formalization := fun node => use_term individualSupplement.individualEconomyTerm => node }
      , { description := "指导、帮助和监督共享对象和途径；不据此赋予任意措施。"
          formalization := fun node =>
            model_phrase root_field actions :
              (FactStatus → OrgId → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → List (ObjectId × FactStatus)) :=
              (fun inScope actor classify means =>
                let covered := if actor == administerIndividual.state then
                  inScope.and (classify individualSupplement.individualEconomy) else .negated
                [administerIndividual.guideIndividual, administerIndividual.helpIndividual,
                 administerIndividual.superviseIndividual].map fun action =>
                  (action, covered.and (means action administerIndividual.administrativeMeans))) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜私营经济是社会主义公有制经济的补充。
  | S privateSupplement source 11 "3" retained_from .amended1988 through .amended1993
    -- AI 层级原文：名词短语｜私营经济
    | NOUN
      | ADJ "私营"
      | NOUN "经济"
      , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
    | AUX "是"
    -- AI 层级原文：名词短语｜社会主义公有制经济的补充
    | NOUN
      -- AI 层级原文：名词短语·修饰｜社会主义公有制经济的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜社会主义公有制经济
        | NOUN
          | NOUN "社会主义"
          | NOUN "公有制"
          | NOUN "经济"
        | PART "的"
      | NOUN "补充" =>
          model_word root_field supplement :
            (FactStatus × FactStatus → FactStatus) :=
            (fun (inScope, privateEconomy) => inScope.and privateEconomy) =>
              { explanation := "旧第三款定性为补充，不与 1999 年的市场经济组成部分混同。", value := .term supplement }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家保护私营经济的合法的权利和利益，对私营经济实行引导、监督和管理。
  | S protectAndAdministerPrivate source 11 "3" retained_from .amended1988 through .amended1993
    | NOUN "国家"
    -- AI 层级原文：动词短语｜保护私营经济的合法的权利和利益，对私营经济实行引导、监督和管理
    | VERB
      -- AI 层级原文：动词短语｜保护私营经济的合法的权利和利益
      | VERB
        | VERB "保护"
        -- AI 层级原文：名词短语｜私营经济的合法的权利和利益
        | NOUN
          -- AI 层级原文：名词短语·修饰｜私营经济的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜私营经济
            | NOUN
              | ADJ "私营"
              | NOUN "经济"
              , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
            | PART "的"
          -- AI 层级原文：形容词短语·修饰｜合法的
          | ADJ .adjunction
            | ADJ "合法"
            | PART "的"
          -- AI 层级原文：名词短语｜权利和利益
          | NOUN
            | NOUN "权利"
            | CCONJ "和"
            | NOUN "利益" .conj
        , { formalization := fun node =>
              model_phrase root_field protection :
                (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
                { applies := fun (inScope, privateEconomy, lawfulInterest) =>
                    inScope.and (privateEconomy.and lawfulInterest)
                  blocked := fun _ => .negated
                  effect := .duty } => node }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜对私营经济实行引导、监督和管理
      | VERB .conj
        -- AI 层级原文：介词短语·修饰｜对私营经济
        | ADP .adjunction
          | ADP "对"
          -- AI 层级原文：名词短语｜私营经济
          | NOUN
            | ADJ "私营"
            | NOUN "经济"
            , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
        | VERB "实行"
        -- AI 层级原文：动词短语｜引导、监督和管理
        | VERB
          | VERB "引导"
          | PUNCT "、"
          | VERB "监督" .conj
          | CCONJ "和"
          | VERB "管理" .conj
        , { description := "此分支共同适用于私营经济，不以前项个案权益的合法性作为监管条件。",
            formalization := fun node =>
              model_phrase root_field administration : (FactStatus → FactStatus → FactStatus) :=
                FactStatus.and => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家对个体经济、私营经济实行引导、监督和管理。
  | S administerIndividualAndPrivate source 11 "2" retained_from .amended1999 through .amended1999
    | NOUN "国家"
    -- AI 层级原文：动词短语｜对个体经济、私营经济实行引导、监督和管理
    | VERB
      -- AI 层级原文：介词短语·修饰｜对个体经济、私营经济
      | ADP .adjunction
        | ADP "对"
        -- AI 层级原文：名词短语｜个体经济、私营经济
        | NOUN
          -- AI 层级原文：名词短语｜个体经济
          | NOUN
            | ADJ "个体"
            | NOUN "经济"
            , { formalization := fun node => use_term individualSupplement.individualEconomyTerm => node }
          | PUNCT "、"
          -- AI 层级原文：名词短语｜私营经济
          | NOUN .conj
            | ADJ "私营"
            | NOUN "经济"
            , { formalization := fun node => use_term permitPrivateEconomy.privateEconomyTerm => node }
      | VERB "实行"
      -- AI 层级原文：动词短语｜引导、监督和管理
      | VERB
        | VERB "引导"
        | PUNCT "、"
        | VERB "监督" .conj
        | CCONJ "和"
        | VERB "管理" .conj
      , { description := "三项行为共用两个所列对象；不把 2004 年才采用的对象表述带回这一版。",
          formalization := fun node =>
            model_phrase root_field administration :
              (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inScope, individual, privateEconomy) => inScope.and (individual.or privateEconomy)) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家鼓励、支持和引导非公有制经济的发展，并对非公有制经济依法实行监督和管理。
  | S promoteAndSupervise source 11 "2" retained_from .amended2004
    | NOUN "国家" =>
        model_word state : OrgId := stateNature.subject.id at_slot ⟨`state, .sentence⟩ =>
          { explanation := "国家是两支的主体；本句不指定具体机关。", value := .term state }
    -- AI 层级原文：动词短语｜鼓励、支持和引导非公有制经济的发展，并对非公有制经济依法实行监督和管理
    | VERB
      -- AI 层级原文：动词短语｜鼓励、支持和引导非公有制经济的发展
      | VERB
        -- AI 层级原文：动词短语｜鼓励、支持和引导
        | VERB
          | VERB "鼓励" =>
              model_word encourage : ObjectId := ⟨"cn.constitution.art11.encourage"⟩
                at_slot ⟨`encourage, .coordination⟩ =>
                  { explanation := "促进发展，并不决定具体资助。", value := .term encourage }
          | PUNCT "、"
          | VERB "支持" .conj =>
              model_word support : ObjectId := ⟨"cn.constitution.art11.support"⟩
                at_slot ⟨`support, .coordination⟩ =>
                  { explanation := "与鼓励、引导共用发展对象。", value := .term support }
          | CCONJ "和"
          | VERB "引导" .conj =>
              model_word guide : ObjectId := ⟨"cn.constitution.art11.guide"⟩
                at_slot ⟨`guide, .coordination⟩ =>
                  { explanation := "此处是促进发展，不是依法监管。", value := .term guide }
        -- AI 层级原文：名词短语｜非公有制经济的发展
        | NOUN
          -- AI 层级原文：名词短语·修饰｜非公有制经济的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜非公有制经济
            | NOUN
              | ADJ "非公有制"
              | NOUN "经济"
              , { formalization := fun node => use_term marketComponent.nonPublicEconomyTerm => node }
            | PART "的"
          | NOUN "发展"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜并对非公有制经济依法实行监督和管理
      | VERB .conj
        | ADV "并"
        -- AI 层级原文：介词短语·修饰｜对非公有制经济
        | ADP .adjunction
          | ADP "对"
          -- AI 层级原文：名词短语｜非公有制经济
          | NOUN
            | ADJ "非公有制"
            | NOUN "经济"
            , { formalization := fun node => use_term marketComponent.nonPublicEconomyTerm => node }
        -- AI 层级原文：介词短语·修饰｜依法
        | ADP .adjunction
          | ADP "依"
          | NOUN "法" =>
              model_word legalBasis : ObjectId := ⟨"cn.constitution.art11.legalBasis"⟩
                at_slot ⟨`legalBasis, .modifier⟩ =>
                  { explanation := "依法限定监督和管理；由实际法律依据取证。", value := .term legalBasis }
        | VERB "实行"
        -- AI 层级原文：动词短语｜监督和管理
        | VERB
          | VERB "监督" =>
              model_word supervise : ObjectId := ⟨"cn.constitution.art11.supervise"⟩
                at_slot ⟨`supervise, .coordination⟩ =>
                  { explanation := "对非公有制经济依法实施监督。", value := .term supervise }
          | CCONJ "和"
          | VERB "管理" .conj =>
              model_word manage : ObjectId := ⟨"cn.constitution.art11.manage"⟩
                at_slot ⟨`manage, .coordination⟩ =>
                  { explanation := "对非公有制经济依法实施管理。", value := .term manage }
      , { description := "五个动作按原文分成促进和监管；法定依据只进入监管判断，且两项分别取证。"
          formalization := fun node =>
            model_phrase root_field evaluate :
              (Tree → FactStatus → OrgId → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) →
                Option (List (NKind × ObjectId × FactStatus) × List (NKind × ObjectId × FactStatus))) :=
              (fun tree inScope who nonPublic byLaw => do
                let checked {V : Type} (scope : Tree) (anchor : Anchor) (spelling : String) (value : V) : Option V := do
                  guard (scope.anchors.filter (·.slot == anchor.slot) == [anchor])
                  let [(_, word)] := (PhraseStructure.Tree.terminals scope).filter
                    (fun (cat, _) => cat.slot == some anchor.slot) | none
                  guard (word == spelling)
                  return value
                let stateId ← (checked tree ⟨`state, .sentence⟩ "国家" promoteAndSupervise.state)
                let encourageId ← (checked tree ⟨`encourage, .coordination⟩ "鼓励" promoteAndSupervise.encourage)
                let supportId ← (checked tree ⟨`support, .coordination⟩ "支持" promoteAndSupervise.support)
                let guideId ← (checked tree ⟨`guide, .coordination⟩ "引导" promoteAndSupervise.guide)
                let actions := tree.subtrees.filter (fun branch =>
                  String.join (Tree.tokens branch)
                    == "并对非公有制经济依法实行监督和管理")
                let [branch] := actions | none
                let basis ← (checked branch ⟨`legalBasis, .modifier⟩ "法" promoteAndSupervise.legalBasis)
                let superviseId ← (checked branch ⟨`supervise, .coordination⟩ "监督" promoteAndSupervise.supervise)
                let manageId ← (checked branch ⟨`manage, .coordination⟩ "管理" promoteAndSupervise.manage)
                let covered := if who == stateId then
                  inScope.and (nonPublic marketComponent.nonPublicEconomy) else .negated
                return ([(.duty, encourageId, covered), (.duty, supportId, covered), (.duty, guideId, covered)],
                   [(.duty, superviseId, covered.and (byLaw superviseId basis)),
                    (.duty, manageId, covered.and (byLaw manageId basis))])
              ) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NonPublicEconomy
