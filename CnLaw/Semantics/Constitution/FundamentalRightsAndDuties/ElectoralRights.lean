import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法第二章：选举权和被选举权

年满十八周岁限定主体；不分各项属性修饰两种权利的享有。
分号后的依法剥夺政治权利是例外，不是另一项授权。
-/
namespace CnLaw.Semantics.Constitution.ElectoralRights

open CnLaw CnLaw.Syntax CnLaw.Organization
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
            | NUM "十八"
            | NOUN "周岁"
          | PART "的"
        | NOUN "公民"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限，都有选举权和被选举权
      | VERB
        -- AI 层级原文：动词短语·修饰｜不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限
        | VERB .adjunction
          | ADV "不"
          | VERB "分"
          -- AI 层级原文：名词短语｜民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限
          | NOUN
            | NOUN "民族"
            | PUNCT "、"
            | NOUN "种族" .conj
            | PUNCT "、"
            | NOUN "性别" .conj
            | PUNCT "、"
            | NOUN "职业" .conj
            | PUNCT "、"
            -- AI 层级原文：名词短语｜家庭出身
            | NOUN .conj
              | NOUN "家庭"
              | NOUN "出身"
            | PUNCT "、"
            -- AI 层级原文：名词短语｜宗教信仰
            | NOUN .conj
              | NOUN "宗教"
              | NOUN "信仰"
            | PUNCT "、"
            -- AI 层级原文：名词短语｜教育程度
            | NOUN .conj
              | NOUN "教育"
              | NOUN "程度"
            | PUNCT "、"
            -- AI 层级原文：名词短语｜财产状况
            | NOUN .conj
              | NOUN "财产"
              | NOUN "状况"
            | PUNCT "、"
            -- AI 层级原文：名词短语｜居住期限
            | NOUN .conj
              | VERB "居住"
              | NOUN "期限"
        | PUNCT "，"
        | ADV "都"
        | VERB "有"
        -- AI 层级原文：名词短语｜选举权和被选举权
        | NOUN
          -- AI 层级原文：名词短语｜选举权
          | NOUN
            | VERB "选举"
            | NOUN "权"
          | CCONJ "和"
          -- AI 层级原文：名词短语｜被选举权
          | NOUN .conj
            | AUX "被"
            | VERB "选举"
            | NOUN "权"
      , { description := "两个权利适用同一年龄、身份和法定例外。列举的九项属性不属于资格条件；剥夺政治权利证据不明，不当作不存在例外。",
          formalization := fun node =>
            model_phrase root_field entitlement :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus × FactStatus)
                (CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId) FactStatus) :=
              { applies := fun (inScope, citizen, adult, _) => inScope.and (citizen.and adult)
                blocked := fun (_, _, _, lawfulDeprivation) => lawfulDeprivation
                effect := (⟨"cn.constitution.rightToVote"⟩, ⟨"cn.constitution.rightToStandForElection"⟩) } => node }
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
            | NOUN "法律"
          | AUX "被"
          | VERB "剥夺"
          -- AI 层级原文：名词短语｜政治权利
          | NOUN
            | NOUN "政治"
            | NOUN "权利"
          | PART "的"
        | NOUN "人"
      | VERB "除外"
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ElectoralRights
