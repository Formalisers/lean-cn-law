import CnLaw.Generated.Constitution.RetainedParagraphs
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»

/-!
# 宪法总纲：国家机关、人民监督和宪法宣誓

前两款涵盖机构运行、服务和监督；2018 年另增就职公开宣誓的宪法义务。
宣誓义务、依法适用的具体程序、履行事实和任职效力分别处理。
-/
namespace CnLaw.Semantics.Constitution.PublicService

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.StateInstitutions (popularSovereignty)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.Education

formalized_article article27
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜一切国家机关实行精简的原则，实行工作责任制，实行工作人员的培训和考核制度，不断提高工作质量和工作效率，反对官僚主义。
  | S accountableAdministration source 27 "1"
    -- AI 层级原文：名词短语｜一切国家机关
    | NOUN
      | DET "一切" =>
          model_word allOrgans : ScopeQuantifier := .universal =>
            { explanation := "各国家机关均适用，不把培训对象当作机构职责主体。"
              value := .term allOrgans }
      -- AI 层级原文：名词短语｜国家机关
      | NOUN
        | NOUN "国家"
        | NOUN "机关"
        , { formalization := fun node => use_term complianceDuty.stateAuthorityTerm => node }
    -- AI 层级原文：动词短语｜实行精简的原则，实行工作责任制，实行工作人员的培训和考核制度，不断提高工作质量和工作效率，反对官僚主义
    | VERB
      -- AI 层级原文：动词短语｜实行精简的原则
      | VERB
        | VERB "实行"
        -- AI 层级原文：名词短语｜精简的原则
        | NOUN
          -- AI 层级原文：形容词短语·修饰｜精简的
          | ADJ .adjunction
            | ADJ "精简"
            | PART "的"
          | NOUN "原则" =>
              model_word streamlining : ObjectId := ⟨"cn.constitution.art27.streamlining"⟩ =>
                { explanation := "精简原则，与其他制度独立。", value := .term streamlining }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜实行工作责任制
      | VERB .conj
        | VERB "实行"
        -- AI 层级原文：名词短语｜工作责任制
        | NOUN
          | NOUN "工作"
          | NOUN "责任制" =>
              model_word responsibility : ObjectId := ⟨"cn.constitution.art27.responsibility"⟩ =>
                { explanation := "实行工作责任制，并非个案问责。", value := .term responsibility }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜实行工作人员的培训和考核制度
      | VERB .conj
        | VERB "实行"
        -- AI 层级原文：名词短语｜工作人员的培训和考核制度
        | NOUN
          -- AI 层级原文：名词短语·修饰｜工作人员的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜工作人员
            | NOUN
              | NOUN "工作"
              | NOUN "人员"
            | PART "的"
          -- AI 层级原文：名词短语｜培训和考核制度
          | NOUN
            -- AI 层级原文：名词短语·修饰｜培训和考核
            | NOUN .adjunction
              | NOUN "培训" =>
                  model_word training : ObjectId := ⟨"cn.constitution.art27.training"⟩ =>
                    { explanation := "制度对工作人员的培训方面。", value := .term training }
              | CCONJ "和"
              | NOUN "考核" .conj =>
                  model_word evaluation : ObjectId := ⟨"cn.constitution.art27.evaluation"⟩ =>
                    { explanation := "同一制度还涵盖考核方面。", value := .term evaluation }
            | NOUN "制度"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜不断提高工作质量和工作效率
      | VERB .conj
        | ADV "不断"
        | VERB "提高"
        -- AI 层级原文：名词短语｜工作质量和工作效率
        | NOUN
          -- AI 层级原文：名词短语｜工作质量
          | NOUN
            | NOUN "工作"
            | NOUN "质量" =>
                model_word quality : ObjectId := ⟨"cn.constitution.art27.quality"⟩ =>
                  { explanation := "提高工作质量，不以效率证据替代。", value := .term quality }
          | CCONJ "和"
          -- AI 层级原文：名词短语｜工作效率
          | NOUN .conj
            | NOUN "工作"
            | NOUN "效率" =>
                model_word efficiency : ObjectId := ⟨"cn.constitution.art27.efficiency"⟩ =>
                  { explanation := "另外核工作效率。", value := .term efficiency }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜反对官僚主义
      | VERB .conj
        | VERB "反对" =>
            model_word opposition : NKind := .purpose =>
              { explanation := "反对官僚主义是机构运行的导向，不是对个人直接设定处罚。",
                value := .term opposition }
        | NOUN "官僚主义" =>
            model_word bureaucracy : ObjectId := ⟨"cn.constitution.art27.bureaucracy"⟩ =>
              { explanation := "反对官僚主义是导向，不直接产生处罚。", value := .term bureaucracy }
      , { description := "主体是国家机关；工作人员是培训考核的对象，不是本款统辖各项制度的主体。",
          formalization := fun node =>
            model_phrase root_field governance :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, stateOrgan) => inScope.and stateOrgan
                blocked := fun _ => .negated
                effect := .duty } =>
            model_phrase root_field responsibilities :
              (FactStatus → (ObjectId → FactStatus) → List (NKind × ObjectId × FactStatus)) :=
              (fun force classify =>
                let applies := if accountableAdministration.allOrgans == .universal then
                  accountableAdministration.governance.activeStatus (force, classify complianceDuty.stateOrgans)
                  else .negated
                [accountableAdministration.streamlining, accountableAdministration.responsibility,
                 accountableAdministration.training, accountableAdministration.evaluation,
                 accountableAdministration.quality, accountableAdministration.efficiency].map
                  (fun subject => (.duty, subject, applies)) ++
                [(accountableAdministration.opposition, accountableAdministration.bureaucracy, applies)]) =>
              node }
    | PUNCT "。"

  -- AI 层级原文：句子｜一切国家机关和国家工作人员必须依靠人民的支持，经常保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，努力为人民服务。
  | S serveAndAnswer source 27 "2"
    -- AI 层级原文：名词短语｜一切国家机关和国家工作人员
    | NOUN
      | DET "一切" =>
          model_word allServiceActors : ScopeQuantifier := .universal =>
            { explanation := "对国家机关和国家工作人员均适用，不是两类身份必须同时成立。"
              value := .term allServiceActors }
      -- AI 层级原文：名词短语｜国家机关和国家工作人员
      | NOUN
        -- AI 层级原文：名词短语｜国家机关
        | NOUN
          | NOUN "国家"
          | NOUN "机关"
          , { formalization := fun node => use_term complianceDuty.stateAuthorityTerm => node }
        | CCONJ "和"
        -- AI 层级原文：名词短语｜国家工作人员
        | NOUN .conj
          | NOUN "国家"
          | NOUN "工作"
          | NOUN "人员"
          , { formalization := fun node => use_term widerEducation.stateWorkerTerm => node }
      , { description := "列举机关和工作人员两类；对任一类别均适用，不要求同一个主体兼具二者。" }
    -- AI 层级原文：动词短语｜必须依靠人民的支持，经常保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，努力为人民服务
    | VERB
      | AUX "必须" =>
          model_word obligatory : NKind := .duty =>
            { explanation := "统辖后续五组义务。", value := .term obligatory }
      -- AI 层级原文：动词短语｜依靠人民的支持，经常保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，努力为人民服务
      | VERB
        -- AI 层级原文：动词短语｜依靠人民的支持
        | VERB
          | VERB "依靠" =>
              model_word relyOnPeople : ObjectId := ⟨"cn.constitution.art27.relyOnPeople"⟩ =>
                { explanation := "依靠人民支持是义务，不断言人民已做出具体支持。", value := .term relyOnPeople }
          -- AI 层级原文：名词短语｜人民的支持
          | NOUN
            -- AI 层级原文：名词短语·修饰｜人民的
            | NOUN .adjunction
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm => ClauseTree.writtenToken .NOUN spelling
              | PART "的"
            | NOUN "支持"
        | PUNCT "，"
        -- AI 层级原文：动词短语｜经常保持同人民的密切联系
        | VERB .conj
          | ADV "经常" =>
              model_word regularly : ObjectId := ⟨"cn.constitution.art27.regularContact"⟩ =>
                { explanation := "只限定保持联系，不自行确定次数。", value := .term regularly }
          | VERB "保持" =>
              model_word maintainContact : ObjectId := ⟨"cn.constitution.art27.maintainContact"⟩ =>
                { explanation := "经常保持密切联系，定性要求不自定频率。", value := .term maintainContact }
          -- AI 层级原文：名词短语｜同人民的密切联系
          | NOUN
            -- AI 层级原文：介词短语·修饰｜同人民的
            | ADP .adjunction
              | ADP "同"
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm => ClauseTree.writtenToken .NOUN spelling
              | PART "的"
            | ADJ "密切"
            | NOUN "联系"
        | PUNCT "，"
        -- AI 层级原文：动词短语｜倾听人民的意见和建议
        | VERB .conj
          | VERB "倾听"
          -- AI 层级原文：名词短语｜人民的意见和建议
          | NOUN
            -- AI 层级原文：名词短语·修饰｜人民的
            | NOUN .adjunction
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm => ClauseTree.writtenToken .NOUN spelling
              | PART "的"
            -- AI 层级原文：名词短语｜意见和建议
            | NOUN
              | NOUN "意见" =>
                  model_word opinions : ObjectId := ⟨"cn.constitution.art27.opinions"⟩ =>
                    { explanation := "倾听的对象之一。", value := .term opinions }
              | CCONJ "和"
              | NOUN "建议" .conj =>
                  model_word suggestions : ObjectId := ⟨"cn.constitution.art27.suggestions"⟩ =>
                    { explanation := "倾听的另一对象，不从中推定采纳义务。", value := .term suggestions }
        | PUNCT "，"
        -- AI 层级原文：动词短语｜接受人民的监督
        | VERB .conj
          | VERB "接受" =>
              model_word acceptOversight : ObjectId := ⟨"cn.constitution.art27.acceptOversight"⟩ =>
                { explanation := "接受人民监督，不在本款设每一种程序。", value := .term acceptOversight }
          -- AI 层级原文：名词短语｜人民的监督
          | NOUN
            -- AI 层级原文：名词短语·修饰｜人民的
            | NOUN .adjunction
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm => ClauseTree.writtenToken .NOUN spelling
              | PART "的"
            | NOUN "监督"
        | PUNCT "，"
        -- AI 层级原文：动词短语｜努力为人民服务
        | VERB .conj
          | ADV "努力" =>
              model_word effort : ObjectId := ⟨"cn.constitution.art27.effortToServe"⟩ =>
                { explanation := "只限定服务，不能据此判断结果已经实现。", value := .term effort }
          -- AI 层级原文：介词短语·修饰｜为人民
          | ADP .adjunction
            | ADP "为"
            | NOUN "人民" =>
                use_term popularSovereignty.peopleTerm => ClauseTree.writtenToken .NOUN spelling
          | VERB "服务" =>
              model_word servePeople : ObjectId := ⟨"cn.constitution.art27.servePeople"⟩ =>
                { explanation := "努力限定服务方式，不预断结果。", value := .term servePeople }
      , { description := "五项动作共享两类主体；「经常」限定联系，「努力」限定服务，不当成已完成的事实。",
          formalization := fun node =>
            model_phrase root_field service :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, stateOrgan, stateWorker) => inScope.and (stateOrgan.or stateWorker)
                blocked := fun _ => .negated
                effect := .duty } =>
            model_phrase root_field responsibilities :
              (FactStatus → (ObjectId → FactStatus) → List (NKind × ObjectId × FactStatus)) :=
              (fun force classify =>
                let responsible := if serveAndAnswer.allServiceActors == .universal then
                  serveAndAnswer.service.activeStatus
                    (force, classify complianceDuty.stateOrgans, classify widerEducation.stateStaff)
                  else .negated
                [serveAndAnswer.relyOnPeople, serveAndAnswer.maintainContact,
                 serveAndAnswer.opinions, serveAndAnswer.suggestions, serveAndAnswer.acceptOversight,
                 serveAndAnswer.servePeople].map (fun action => (serveAndAnswer.obligatory, action, responsible))) =>
            model_phrase root_field localQualifications : (List (ObjectId × ObjectId)) :=
              [(serveAndAnswer.maintainContact, serveAndAnswer.regularly),
               (serveAndAnswer.servePeople, serveAndAnswer.effort)] => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家工作人员就职时应当依照法律规定公开进行宪法宣誓。
  | S constitutionalOath source 27 "3" retained_from .amended2018
    -- AI 层级原文：名词短语｜国家工作人员
    | NOUN
      | NOUN "国家"
      | NOUN "工作"
      | NOUN "人员"
      , { formalization := fun node => use_term widerEducation.stateWorkerTerm => node }
    -- AI 层级原文：动词短语｜就职时应当依照法律规定公开进行宪法宣誓
    | VERB
      -- AI 层级原文：名词短语·修饰｜就职时
      | NOUN .adjunction
        | VERB "就职" =>
            model_word takingOffice : ObjectId := ⟨"cn.constitution.art27.takingOffice"⟩ =>
              { explanation := "宪法义务的时点条件，不是全体在职者每一时刻都宣誓。", value := .term takingOffice }
        | NOUN "时"
        , { description := "明确时间条件是就职时，不把任何在职期间都当作发生了新的宣誓义务。" }
      | AUX "应当"
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照" =>
            model_word procedureEvidence : (FactStatus × FactStatus → FactStatus) :=
              (fun (applicableStatutorySource, coveredAppointmentRoute) =>
                applicableStatutorySource.and coveredAppointmentRoute) =>
              { explanation := "按当时有效的程序依据和适用任命途径办理。"
                value := .term procedureEvidence }
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律"
          | NOUN "规定" =>
              model_word procedureSource : ObjectId := ⟨"cn.constitution.art27.procedureSource"⟩ =>
                { explanation := "依法适用的程序依据与任命途径分别核定。", value := .term procedureSource }
        , { description := "办理程序及适用的任命途径取决于当时有效的具体法源；此款不直接补齐程序。" }
      | ADV "公开" =>
          model_word publicly : ObjectId := ⟨"cn.constitution.art27.publicly"⟩ =>
            { explanation := "履行方式，不是义务发生的前提。", value := .term publicly }
      | VERB "进行"
      -- AI 层级原文：名词短语｜宪法宣誓
      | NOUN export_term constitutionalOathTerm
        | NOUN "宪法"
        | VERB "宣誓" =>
            model_word swearOath : ObjectId := ⟨"cn.constitution.art27.swearOath"⟩ =>
              { explanation := "依法公开完成的宣誓事实，另于义务判断。", value := .term swearOath }
      , { description := "公开是履行要求，不是义务成立的条件；未证公开不等同于宣誓或任职无效。",
          formalization := fun node =>
            model_phrase root_field oath :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (constitutionalInForce, stateWorker, takingOffice) =>
                  constitutionalInForce.and (stateWorker.and takingOffice)
                blocked := fun _ => .negated
                effect := .duty } =>
            model_phrase root_field assessment :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                FactStatus → (ObjectId → FactStatus) → FactStatus × FactStatus × FactStatus) :=
              (fun inForce who event route act =>
                let duty := constitutionalOath.oath.activeStatus
                  (inForce, who widerEducation.stateStaff, event constitutionalOath.takingOffice)
                let procedure := constitutionalOath.procedureEvidence
                  (act constitutionalOath.procedureSource, route)
                let publicOath := (act constitutionalOath.swearOath).and (act constitutionalOath.publicly)
                (duty, procedure, duty.and (procedure.and publicOath))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PublicService
