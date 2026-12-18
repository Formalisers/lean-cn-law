import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：特别行政区的设立和制度

设立的必要性与区内制度依具体情况由全国人大以法律规定，是两个不同的问题。
本条不将普通地方区划规则直接套用至特别行政区，也不推定个案中的设立事实或制度内容。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans

open CnLaw CnLaw.Syntax CnLaw.Organization
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature powerOrgans)

formalized_article article31
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜国家在必要时得设立特别行政区。
  | S establishSpecialRegion source 31 "1"
    | NOUN "国家" =>
        model_word root_field state : OrgId := stateNature.subject.id =>
          { explanation := "设立主体的国家层面表述；本句不直接指明具体作出设立决定的机关。",
            value := .term state }
    -- AI 层级原文：动词短语｜在必要时得设立特别行政区
    | VERB
      -- AI 层级原文：介词短语·修饰｜在必要时
      | ADP .adjunction
        | ADP "在"
        -- AI 层级原文：名词短语｜必要时
        | NOUN
          | ADJ "必要"
          | NOUN "时" =>
              model_word root_field necessity : (FactStatus → FactStatus) := id =>
                { explanation := "必要性须就具体设立事项核实，法条规定条件不等于该条件已满足。",
                  value := .term necessity }
      | AUX "得"
      | VERB "设立"
      -- AI 层级原文：名词短语｜特别行政区
      | NOUN
        | ADJ "特别"
        | NOUN "行政区" =>
            model_word root_field region : Unit := .specialAdministrativeRegion =>
              { explanation := "特别行政区类别，不是某个具体地区的设立决定。",
                value := .term region }
      , { formalization := fun node => model_phrase root_field modality : NKind := .power => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜在特别行政区内实行的制度按照具体情况由全国人民代表大会以法律规定。
  | S prescribeSpecialRegionSystem source 31 "1"
    -- AI 层级原文：名词短语｜在特别行政区内实行的制度
    | NOUN
      -- AI 层级原文：动词短语·修饰｜在特别行政区内实行的
      | VERB .adjunction
        -- AI 层级原文：介词短语·修饰｜在特别行政区内
        | ADP .adjunction
          | ADP "在"
          -- AI 层级原文：名词短语｜特别行政区
          | NOUN
            | ADJ "特别"
            | NOUN "行政区" =>
                model_word root_field region : Unit := establishSpecialRegion.region =>
                  { explanation := "复用首句类别；这里限定区内实行的制度。", value := .term region }
          | ADP "内"
        | VERB "实行"
        | PART "的"
      | NOUN "制度"
    -- AI 层级原文：动词短语｜按照具体情况由全国人民代表大会以法律规定
    | VERB
      -- AI 层级原文：介词短语·修饰｜按照具体情况
      | ADP .adjunction
        | ADP "按照"
        -- AI 层级原文：名词短语｜具体情况
        | NOUN
          | ADJ "具体"
          | NOUN "情况"
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
      | ADP .adjunction
        | ADP "由"
        | PROPN "全国人民代表大会" =>
            use_term powerOrgans.npcTerm =>
              model_word root_field legislator : OrgRef := powerOrgans.npc =>
                { explanation := "全国人大是此句明文指定的立法主体；不扩为其他机关。",
                  value := .term legislator }
      -- AI 层级原文：介词短语·修饰｜以法律
      | ADP .adjunction
        | ADP "以"
        | NOUN "法律"
      | VERB "规定"
      , { description := "具体情况、立法主体及法律形式分别核证；不由本条直接确定某特别行政区应实行的具体制度。",
          formalization := fun node =>
            model_phrase root_field path :
              (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (npc, law, circumstances) => (npc.and law).and circumstances) => node }
    | PUNCT "。"

/-- 旧投影所用首款读法由两个已核实的原文句子组成。 -/
@[legal_model] def specialRegion : LegalModel (List Unit) :=
  ⟨{ source := editionFamily.source .amended2018 31 "1"
       (establishSpecialRegion.model.quotation ++ prescribeSpecialRegionSystem.model.quotation)
     methods := [.literal]
     conclusion := "可在必要时设立特别行政区，区内制度由全国人大以法律规定。"
     scopeNote := "不将普通行政区的层级和权限默认适用于特别行政区。" },
   [establishSpecialRegion.region]⟩

@[legal_model] def specialRegionMapping : LegalModel.EnumerationMapping specialRegion :=
  { entries := [("特别行政区",[establishSpecialRegion.region])] }

end CnLaw.Semantics.Constitution.LocalOrgans
