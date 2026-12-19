import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

/-!
# 宪法总纲：特别行政区的设立和制度

设立的必要性与区内制度依具体情况由全国人大以法律规定，是两个不同的问题。
本条不将普通地方区划规则直接套用至特别行政区，也不推定个案中的设立事实或制度内容。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature powerOrgans)
open CnLaw.Semantics.Constitution.RuleOfLaw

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
        | ADP "在" []
        -- AI 层级原文：名词短语｜必要时
        | NOUN
          | ADJ "必要" =>
              model_word requirement : ObjectId := ⟨"cn.constitution.art31.necessityToEstablish"⟩ =>
                { explanation := "是否必要须就拟设立事项提供证据。", value := .term requirement }
          | NOUN "时" =>
              model_word necessity : (FactStatus → FactStatus) := id =>
                { explanation := "必要性须就具体设立事项核实，法条规定条件不等于该条件已满足。",
                  value := .term necessity }
      | AUX "得" =>
          model_word power : NKind := .power =>
            { explanation := "设立权力以必要为条件，不是必须设立或已经设立。", value := .term power }
      | VERB "设立" =>
          model_word establish : ObjectId := ⟨"cn.constitution.art31.establishRegion"⟩ =>
            { explanation := "设立不同于规定区内制度。", value := .term establish }
      -- AI 层级原文：名词短语｜特别行政区
      | NOUN export_term specialRegionTerm
        | ADJ "特别" =>
            model_word root_field specialCategory : ObjectId := ⟨"cn.constitution.art31.specialCharacter"⟩ =>
              { explanation := "特区的类别性质，不适用一般行政分类的当然推定。", value := .term specialCategory }
        | NOUN "行政区" =>
            model_word region : Unit := .specialAdministrativeRegion =>
              { explanation := "特别行政区类别，不是某个具体地区的设立决定。",
                value := .term region }
      , { formalization := fun node =>
            model_phrase root_field modality : NKind := establishSpecialRegion.power =>
            model_phrase root_field establishment :
              (OrgId → Unit → (ObjectId → FactStatus) → FactStatus) :=
              (fun who region evidence =>
                if who == establishSpecialRegion.state && region == establishSpecialRegion.region
                then establishSpecialRegion.necessity (evidence establishSpecialRegion.requirement) else .negated) =>
            model_phrase establishmentOn :
              (OrgId → Unit → ObjectId → (ObjectId → Unit → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun who category proposed qualify necessary =>
                (qualify proposed category establishSpecialRegion.specialCategory).and
                  (establishment who category (fun need => necessary proposed establishSpecialRegion.establish need))) =>
              node }
    | PUNCT "。"

  -- AI 层级原文：句子｜在特别行政区内实行的制度按照具体情况由全国人民代表大会以法律规定。
  | S prescribeSpecialRegionSystem source 31 "1"
    -- AI 层级原文：名词短语｜在特别行政区内实行的制度
    | NOUN
      -- AI 层级原文：动词短语·修饰｜在特别行政区内实行的
      | VERB .adjunction
        -- AI 层级原文：介词短语·修饰｜在特别行政区内
        | ADP .adjunction
          | ADP "在" []
          -- AI 层级原文：名词短语｜特别行政区
          | NOUN
            | ADJ "特别" =>
                model_word specialCategory : ObjectId := establishSpecialRegion.specialCategory =>
                  { explanation := "沿用首句的特区类别性质，不确认制度已经实施。", value := .term specialCategory }
            | NOUN "行政区" =>
                model_word root_field region : Unit := establishSpecialRegion.region =>
                  { explanation := "复用首句类别；这里限定区内实行的制度。", value := .term region }
            , { formalization := fun node => use_term establishSpecialRegion.specialRegionTerm => node }
          | ADP "内" []
        | VERB "实行" =>
            model_word implementedRegime : ObjectId := ⟨"cn.constitution.art31.regionImplementation"⟩ =>
              { explanation := "制度在本区实行是客体限定，不表示立法已经完成。", value := .term implementedRegime }
        | PART "的" []
      | NOUN "制度" =>
          model_word regime : ObjectId := ⟨"cn.constitution.art31.regionRegime"⟩ =>
            { explanation := "在特别行政区内实行的制度；本句不指定具体制度。"
              value := .term regime }
    -- AI 层级原文：动词短语｜按照具体情况由全国人民代表大会以法律规定
    | VERB
      -- AI 层级原文：介词短语·修饰｜按照具体情况
      | ADP .adjunction
        | ADP "按照" =>
            model_word accordingTo : ((ObjectId → FactStatus) → ObjectId → FactStatus) := (fun evidence condition => evidence condition) =>
              { explanation := "查询拟定该区制度的具体情况，不把设立必要性当作此项证据。", value := .term accordingTo }
        -- AI 层级原文：名词短语｜具体情况
        | NOUN
          | ADJ "具体" =>
              model_word particular : ObjectId := ⟨"cn.constitution.art31.particularCircumstances"⟩ =>
                { explanation := "针对该特区及其制度方案的具体情况。", value := .term particular }
          | NOUN "情况" =>
              model_word circumstances : ObjectId := ⟨"cn.constitution.art31.specificCircumstances"⟩ =>
                { explanation := "只限定后句规定区内制度，不与前句必要性混同。"
                  value := .term circumstances }
      -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
      | ADP .adjunction
        | ADP "由" =>
            model_word legislatedBy : (OrgRef → OrgRef → FactStatus) := (fun actor authorized => .ofBool (actor == authorized)) =>
              { explanation := "对照原文明定的全国人大，而不是一切国家机关。", value := .term legislatedBy }
        | PROPN "全国人民代表大会" =>
            use_term powerOrgans.npcTerm =>
              model_word legislator : OrgRef := powerOrgans.npc =>
                { explanation := "全国人大是此句明文指定的立法主体；不扩为其他机关。",
                  value := .term legislator }
      -- AI 层级原文：介词短语·修饰｜以法律
      | ADP .adjunction
        | ADP "以" =>
            model_word inLegislativeForm : (ObjectId → ObjectId → FactStatus) := (fun instrument expected => .ofBool (instrument == expected)) =>
              { explanation := "分别核对立法形式，不以立法机关正确替代法律形式。", value := .term inLegislativeForm }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm =>
              model_word law : ObjectId := constitutionalSupremacy.nationalLaw =>
                { explanation := "形式限于法律，不能以某机关的其他文件替代。", value := .term law }
      | VERB "规定" =>
          model_word prescribe : ObjectId := ⟨"cn.constitution.art31.prescribeRegime"⟩ =>
            { explanation := "本句规定立法途径，既不设立具体特区，也不直接决定已制定的制度。"
              value := .term prescribe }
      , { description := "具体情况、立法主体及法律形式分别核证；不由本条直接确定某特别行政区应实行的具体制度。",
          formalization := fun node =>
            model_phrase root_field path :
              (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (npc, law, circumstances) => (npc.and law).and circumstances) =>
            model_phrase root_field legislativePath :
              (OrgRef → Unit → ObjectId → (ObjectId → FactStatus) → FactStatus) :=
              (fun who region form evidence =>
                if region == prescribeSpecialRegionSystem.region then
                  prescribeSpecialRegionSystem.path
                    (prescribeSpecialRegionSystem.legislatedBy who prescribeSpecialRegionSystem.legislator,
                     prescribeSpecialRegionSystem.inLegislativeForm form prescribeSpecialRegionSystem.law,
                     prescribeSpecialRegionSystem.accordingTo evidence prescribeSpecialRegionSystem.circumstances)
                else .negated) =>
            model_phrase legislationOn :
              (OrgRef → Unit → ObjectId → ObjectId → ObjectId →
               (ObjectId → Unit → ObjectId → FactStatus) →
               (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
               FactStatus) :=
              (fun who region form regionId proposal classify context =>
                let target := classify regionId region prescribeSpecialRegionSystem.specialCategory
                let specific := fun circumstances => context regionId proposal circumstances
                  prescribeSpecialRegionSystem.particular
                target.and (legislativePath who region form specific)) =>
            model_phrase actualImplementationOn :
              (ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun regionId proposal evidence =>
                evidence regionId proposal prescribeSpecialRegionSystem.regime
                  prescribeSpecialRegionSystem.implementedRegime) => node }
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
