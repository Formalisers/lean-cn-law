import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 宪法总纲：国家机关、人民监督和宪法宣誓

前两款涵盖机构运行、服务和监督；2018 年另增就职公开宣誓的宪法义务。
宣誓义务、依法适用的具体程序、履行事实和任职效力分别处理。
-/
namespace CnLaw.Semantics.Constitution.PublicService

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects

formalized_article article27
  retained_from .enacted1982
  where
  -- AI 层级原文：句子｜一切国家机关实行精简的原则，实行工作责任制，实行工作人员的培训和考核制度，不断提高工作质量和工作效率，反对官僚主义。
  | S accountableAdministration source 27 "1"
    -- AI 层级原文：名词短语｜一切国家机关
    | NOUN
      | DET "一切"
      -- AI 层级原文：名词短语｜国家机关
      | NOUN
        | NOUN "国家"
        | NOUN "机关"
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
          | NOUN "原则"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜实行工作责任制
      | VERB .conj
        | VERB "实行"
        -- AI 层级原文：名词短语｜工作责任制
        | NOUN
          | NOUN "工作"
          | NOUN "责任制"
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
              | NOUN "培训"
              | CCONJ "和"
              | NOUN "考核" .conj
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
            | NOUN "质量"
          | CCONJ "和"
          -- AI 层级原文：名词短语｜工作效率
          | NOUN .conj
            | NOUN "工作"
            | NOUN "效率"
      | PUNCT "，"
      -- AI 层级原文：动词短语｜反对官僚主义
      | VERB .conj
        | VERB "反对" =>
            model_word root_field opposition : NKind := .purpose =>
              { explanation := "反对官僚主义是机构运行的导向，不是对个人直接设定处罚。",
                value := .term opposition }
        | NOUN "官僚主义"
      , { description := "主体是国家机关；工作人员是培训考核的对象，不是本款统辖各项制度的主体。",
          formalization := fun node =>
            model_phrase root_field governance :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, stateOrgan) => inScope.and stateOrgan
                blocked := fun _ => .negated
                effect := .duty } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜一切国家机关和国家工作人员必须依靠人民的支持，经常保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，努力为人民服务。
  | S serveAndAnswer source 27 "2"
    -- AI 层级原文：名词短语｜一切国家机关和国家工作人员
    | NOUN
      | DET "一切"
      -- AI 层级原文：名词短语｜国家机关和国家工作人员
      | NOUN
        -- AI 层级原文：名词短语｜国家机关
        | NOUN
          | NOUN "国家"
          | NOUN "机关"
        | CCONJ "和"
        -- AI 层级原文：名词短语｜国家工作人员
        | NOUN .conj
          | NOUN "国家"
          | NOUN "工作"
          | NOUN "人员"
      , { description := "列举机关和工作人员两类；对任一类别均适用，不要求同一个主体兼具二者。" }
    -- AI 层级原文：动词短语｜必须依靠人民的支持，经常保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，努力为人民服务
    | VERB
      | AUX "必须"
      -- AI 层级原文：动词短语｜依靠人民的支持，经常保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，努力为人民服务
      | VERB
        -- AI 层级原文：动词短语｜依靠人民的支持
        | VERB
          | VERB "依靠"
          -- AI 层级原文：名词短语｜人民的支持
          | NOUN
            -- AI 层级原文：名词短语·修饰｜人民的
            | NOUN .adjunction
              | NOUN "人民"
              | PART "的"
            | NOUN "支持"
        | PUNCT "，"
        -- AI 层级原文：动词短语｜经常保持同人民的密切联系
        | VERB .conj
          | ADV "经常"
          | VERB "保持"
          -- AI 层级原文：名词短语｜同人民的密切联系
          | NOUN
            -- AI 层级原文：介词短语·修饰｜同人民的
            | ADP .adjunction
              | ADP "同"
              | NOUN "人民"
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
              | NOUN "人民"
              | PART "的"
            -- AI 层级原文：名词短语｜意见和建议
            | NOUN
              | NOUN "意见"
              | CCONJ "和"
              | NOUN "建议" .conj
        | PUNCT "，"
        -- AI 层级原文：动词短语｜接受人民的监督
        | VERB .conj
          | VERB "接受"
          -- AI 层级原文：名词短语｜人民的监督
          | NOUN
            -- AI 层级原文：名词短语·修饰｜人民的
            | NOUN .adjunction
              | NOUN "人民"
              | PART "的"
            | NOUN "监督"
        | PUNCT "，"
        -- AI 层级原文：动词短语｜努力为人民服务
        | VERB .conj
          | ADV "努力"
          -- AI 层级原文：介词短语·修饰｜为人民
          | ADP .adjunction
            | ADP "为"
            | NOUN "人民"
          | VERB "服务"
      , { description := "五项动作共享两类主体；「经常」限定联系，「努力」限定服务，不当成已完成的事实。",
          formalization := fun node =>
            model_phrase root_field service :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (inScope, stateOrgan, stateWorker) => inScope.and (stateOrgan.or stateWorker)
                blocked := fun _ => .negated
                effect := .duty } => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜国家工作人员就职时应当依照法律规定公开进行宪法宣誓。
  | S constitutionalOath source 27 "3" retained_from .amended2018
    -- AI 层级原文：名词短语｜国家工作人员
    | NOUN
      | NOUN "国家"
      | NOUN "工作"
      | NOUN "人员"
    -- AI 层级原文：动词短语｜就职时应当依照法律规定公开进行宪法宣誓
    | VERB
      -- AI 层级原文：名词短语·修饰｜就职时
      | NOUN .adjunction
        | VERB "就职"
        | NOUN "时"
        , { description := "明确时间条件是就职时，不把任何在职期间都当作发生了新的宣誓义务。" }
      | AUX "应当"
      -- AI 层级原文：介词短语·修饰｜依照法律规定
      | ADP .adjunction
        | ADP "依照"
        -- AI 层级原文：名词短语｜法律规定
        | NOUN
          | NOUN "法律"
          | NOUN "规定"
        , { description := "办理程序及适用的任命途径取决于当时有效的具体法源；此款不直接补齐程序。",
            formalization := fun node =>
              model_phrase root_field procedureEvidence :
                (FactStatus × FactStatus → FactStatus) :=
                (fun (applicableStatutorySource, coveredAppointmentRoute) =>
                  applicableStatutorySource.and coveredAppointmentRoute) => node }
      | ADV "公开"
      | VERB "进行"
      -- AI 层级原文：名词短语｜宪法宣誓
      | NOUN
        | NOUN "宪法"
        | VERB "宣誓"
      , { description := "公开是履行要求，不是义务成立的条件；未证公开不等同于宣誓或任职无效。",
          formalization := fun node =>
            model_phrase root_field oath :
              (CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) NKind FactStatus) :=
              { applies := fun (constitutionalInForce, stateWorker, takingOffice) =>
                  constitutionalInForce.and (stateWorker.and takingOffice)
                blocked := fun _ => .negated
                effect := .duty } => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PublicService
