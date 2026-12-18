import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

/-!
# 宪法第二章：选举权和被选举权

年满十八周岁限定主体；不分各项属性修饰两种权利的享有。
分号后的依法剥夺政治权利是例外，不是另一项授权。
-/
namespace CnLaw.Semantics.Constitution.ElectoralRights

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.CitizenshipAndRights
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

formalized_article article34
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜中华人民共和国年满十八周岁的公民，不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限，都有选举权和被选举权；但是依照法律被剥夺政治权利的人除外。
  | S votingAndCandidacy source 34 "1"
    -- AI 层级原文：从句｜中华人民共和国年满十八周岁的公民，不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限，都有选举权和被选举权
    | S
      -- AI 层级原文：名词短语｜中华人民共和国年满十八周岁的公民
      | NOUN
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm => ClauseTree.writtenToken .PROPN spelling
        -- AI 层级原文：动词短语·修饰｜年满十八周岁的
        | VERB .adjunction
          | VERB "年满"
          -- AI 层级原文：名词短语｜十八周岁
          | NOUN
            | NUM "十八" =>
                model_word minimumAge : Nat := 18 =>
                  { explanation := "最低年龄为十八周岁；不把居住期限当作年龄条件。", value := .term minimumAge }
            | NOUN "周岁"
          | PART "的"
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model_word citizen : ObjectId := defineCitizenship.citizenClass =>
                { explanation := "身份类别复用前文；国籍定义在第三十三条。", value := .term citizen }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限，都有选举权和被选举权
      | VERB
        -- AI 层级原文：动词短语·修饰｜不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限
        | VERB .adjunction
          | ADV "不"
          | VERB "分"
          -- AI 层级原文：名词短语｜民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限
          | NOUN
            | NOUN "民族" =>
                model_word ethnicity : ObjectId := ⟨"cn.constitution.art34.ethnicity"⟩ =>
                  { explanation := "不得据此区别本条两个权利的资格。", value := .term ethnicity }
            | PUNCT "、"
            | NOUN "种族" .conj =>
                model_word race : ObjectId := ⟨"cn.constitution.art34.race"⟩ =>
                  { explanation := "不得据此区别本条两个权利的资格。", value := .term race }
            | PUNCT "、"
            | NOUN "性别" .conj =>
                model_word sex : ObjectId := ⟨"cn.constitution.art34.sex"⟩ =>
                  { explanation := "不得据此区别本条两个权利的资格。", value := .term sex }
            | PUNCT "、"
            | NOUN "职业" .conj =>
                model_word occupation : ObjectId := ⟨"cn.constitution.art34.occupation"⟩ =>
                  { explanation := "不得据此区别本条两个权利的资格。", value := .term occupation }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜家庭出身
            | NOUN .conj
              | NOUN "家庭"
              | NOUN "出身" =>
                  model_word familyOrigin : ObjectId := ⟨"cn.constitution.art34.familyOrigin"⟩ =>
                    { explanation := "不得据此区别本条两个权利的资格。", value := .term familyOrigin }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜宗教信仰
            | NOUN .conj export_term religiousBeliefTerm
              | NOUN "宗教"
              | NOUN "信仰" =>
                  model_word religiousBelief : ObjectId := ⟨"cn.constitution.religiousBelief"⟩ =>
                    { explanation := "宗教信仰是本条不应区分的属性，不是取得选举资格的条件。", value := .term religiousBelief }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜教育程度
            | NOUN .conj
              | NOUN "教育"
              | NOUN "程度" =>
                  model_word educationLevel : ObjectId := ⟨"cn.constitution.art34.educationLevel"⟩ =>
                    { explanation := "不得据此区别本条两个权利的资格。", value := .term educationLevel }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜财产状况
            | NOUN .conj
              | NOUN "财产"
              | NOUN "状况" =>
                  model_word propertyStatus : ObjectId := ⟨"cn.constitution.art34.propertyStatus"⟩ =>
                    { explanation := "不得据此区别本条两个权利的资格。", value := .term propertyStatus }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜居住期限
            | NOUN .conj
              | VERB "居住"
              | NOUN "期限" =>
                  model_word residenceLength : ObjectId := ⟨"cn.constitution.art34.residenceLength"⟩ =>
                    { explanation := "不得据此区别本条两个权利的资格。", value := .term residenceLength }
        | PUNCT "，"
        | ADV "都"
        | VERB "有"
        -- AI 层级原文：名词短语｜选举权和被选举权
        | NOUN
          -- AI 层级原文：名词短语｜选举权
          | NOUN export_term votingRightTerm
            | VERB "选举"
            | NOUN "权" =>
                model_word voteRight : ObjectId := ⟨"cn.constitution.rightToVote"⟩ =>
                  { explanation := "与被选举权是不同权利。", value := .term voteRight }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜被选举权
          | NOUN .conj export_term candidacyRightTerm
            | AUX "被"
            | VERB "选举"
            | NOUN "权" =>
                model_word candidacyRight : ObjectId := ⟨"cn.constitution.rightToStandForElection"⟩ =>
                  { explanation := "与选举权共用身份、周岁和法定例外条件。", value := .term candidacyRight }
      , { description := "两个权利适用同一年龄、身份和法定例外。列举的九项属性不属于资格条件；剥夺政治权利证据不明，不当作不存在例外。",
          formalization := fun node =>
            model_phrase root_field entitlement :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus)
                (CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId) FactStatus) :=
              { applies := fun (inScope, citizen, adult, _) => inScope.and (citizen.and adult)
                blocked := fun (_, _, _, lawfulDeprivation) => lawfulDeprivation
                effect := (votingAndCandidacy.voteRight, votingAndCandidacy.candidacyRight) } =>
            model_phrase root_field disregardedFacets : (List ObjectId) :=
              [votingAndCandidacy.ethnicity, votingAndCandidacy.race, votingAndCandidacy.sex,
                votingAndCandidacy.occupation, votingAndCandidacy.familyOrigin, votingAndCandidacy.religiousBelief,
                votingAndCandidacy.educationLevel, votingAndCandidacy.propertyStatus,
                votingAndCandidacy.residenceLength] => node }
    | PUNCT "；"
    -- AI 层级原文：从句｜但是依照法律被剥夺政治权利的人除外
    | S
      | CCONJ "但是"
      -- AI 层级原文：名词短语｜依照法律被剥夺政治权利的人
      | NOUN
        -- AI 层级原文：动词短语·修饰｜依照法律被剥夺政治权利的
        | VERB .adjunction
          -- AI 层级原文：介词短语·修饰｜依照法律
          | ADP .adjunction
            | ADP "依照"
            | NOUN "法律" =>
                use_term constitutionalSupremacy.nationalLawTerm =>
                  model_word deprivationBasis : ObjectId := ⟨"cn.constitution.art34.lawfulDeprivationBasis"⟩ =>
                    { explanation := "核对具体剥夺具有法律依据，并非证明某条法律存在即可。", value := .term deprivationBasis }
          | AUX "被"
          | VERB "剥夺" =>
              model_word deprivationAct : ObjectId := ⟨"cn.constitution.art34.actualDeprivation"⟩ =>
                { explanation := "应核实实际剥夺且仍适用，不能仅凭受到调查或处罚。", value := .term deprivationAct }
          -- AI 层级原文：名词短语｜政治权利
          | NOUN export_term politicalRightsTerm
            | NOUN "政治"
            | NOUN "权利" =>
                model_word politicalRights : ObjectId := ⟨"cn.constitution.politicalRights"⟩ =>
                  { explanation := "例外的剥夺对象是政治权利，而非任何权利。", value := .term politicalRights }
          | PART "的"
        | NOUN "人"
      | VERB "除外" =>
          model_word exception : (FactStatus → FactStatus → FactStatus → FactStatus) :=
            (fun basis actual target => basis.and (actual.and target)) =>
            { explanation := "法定、实际剥夺及其对象必须同时成立。", value := .term exception }
      , { formalization := fun node =>
            model_phrase root_field entitlementFor :
              (ObjectId → FactStatus → Option Nat → (ObjectId → FactStatus) → FactStatus) :=
              (fun right inScope years evidence =>
                if right == votingAndCandidacy.voteRight || right == votingAndCandidacy.candidacyRight then
                  votingAndCandidacy.entitlement.activeStatus
                    (inScope, evidence votingAndCandidacy.citizen,
                      (years.map (fun age => .ofBool (decide (votingAndCandidacy.minimumAge ≤ age)))).getD .undetermined,
                      votingAndCandidacy.exception (evidence votingAndCandidacy.deprivationBasis)
                        (evidence votingAndCandidacy.deprivationAct) (evidence votingAndCandidacy.politicalRights))
                else .negated) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ElectoralRights
