-- @audit-tag pilot-provenance
import CnLaw.Semantics.Shared.Tests.Norm.PilotRecord
import CnLaw.Semantics.Shared.LookupProvisionGenerated

namespace CnLaw.OfflineNormBatch

def record_1 : Record TextPosition := {
  rule := { kind := .duty, who := "居民个人", what := "就其从中国境内和境外取得的所得缴纳个人所得税", quote := "在中国境内有住所，或者无住所而一个纳税年度内在中国境内居住累计满一百八十三天的个人，为居民个人。居民个人从中国境内和境外取得的所得，依照本法规定缴纳个人所得税。", when := "", amt := "", scope := "从中国境内和境外取得的所得", cond := ["在中国境内有住所，或者无住所而一个纳税年度内在中国境内居住累计满一百八十三天"], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨1, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_1 [⟨⟨Generated.IncomeTaxLaw.sec_1, "1", some 0⟩, [record_1.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_1 [1] = some record_1.source := by decide
example : (match CorpusPosition.resolveAt record_1.source record_1.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_2 : Record TextPosition := {
  rule := { kind := .duty, who := "非居民个人", what := "就其从中国境内取得的所得缴纳个人所得税", quote := "在中国境内无住所又不居住，或者无住所而一个纳税年度内在中国境内居住累计不满一百八十三天的个人，为非居民个人。非居民个人从中国境内取得的所得，依照本法规定缴纳个人所得税。", when := "", amt := "", scope := "从中国境内取得的所得", cond := ["在中国境内无住所又不居住，或者无住所而一个纳税年度内在中国境内居住累计不满一百八十三天"], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨1, 0⟩, [2]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_1 [⟨⟨Generated.IncomeTaxLaw.sec_1, "2", some 1⟩, [record_2.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_1 [2] = some record_2.source := by decide
example : (match CorpusPosition.resolveAt record_2.source record_2.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_3 : Record TextPosition := {
  rule := { kind := .definition, who := "纳税人", what := "界定纳税年度的起止时间", quote := "纳税年度，自公历一月一日起至十二月三十一日止。", when := "自公历一月一日起至十二月三十一日止", amt := "", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨1, 0⟩, [3]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_1 [⟨⟨Generated.IncomeTaxLaw.sec_1, "3", some 2⟩, [record_3.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_1 [3] = some record_3.source := by decide
example : (match CorpusPosition.resolveAt record_3.source record_3.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_4 : Record TextPosition := {
  rule := { kind := .duty, who := "个人", what := "就工资薪金、劳务报酬、稿酬、特许权使用费、经营、利息股息红利、财产租赁、财产转让及偶然等九项所得缴纳个人所得税", quote := "下列各项个人所得，应当缴纳个人所得税：", when := "", amt := "", scope := "工资、薪金所得，劳务报酬所得，稿酬所得，特许权使用费所得，经营所得，利息、股息、红利所得，财产租赁所得，财产转让所得，偶然所得", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨2, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_2 [⟨⟨Generated.IncomeTaxLaw.sec_2, "1", some 0⟩, [record_4.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_2 [1] = some record_4.source := by decide
example : (match CorpusPosition.resolveAt record_4.source record_4.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_5 : Record TextPosition := {
  rule := { kind := .other, who := "纳税人", what := "适用综合所得百分之三至百分之四十五、经营所得百分之五至百分之三十五超额累进税率，以及比例税率百分之二十", quote := "综合所得，适用百分之三至百分之四十五的超额累进税率（税率表附后）；", when := "", amt := "百分之三至百分之四十五", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨3, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_3 [⟨⟨Generated.IncomeTaxLaw.sec_3, "1", some 0⟩, [record_5.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_3 [1] = some record_5.source := by decide
example : (match CorpusPosition.resolveAt record_5.source record_5.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_6 : Record TextPosition := {
  rule := { kind := .exemption, who := "个人", what := "对省级以上奖金、国债和国家发行的金融债券利息、国家统一规定补贴津贴等十项个人所得免征个人所得税", quote := "下列各项个人所得，免征个人所得税：", when := "", amt := "", scope := "科学教育等奖金、国债和国家发行金融债券利息、国家统一规定补贴津贴、福利费等法定十项所得", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨4, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_4 [⟨⟨Generated.IncomeTaxLaw.sec_4, "1", some 0⟩, [record_6.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_4 [1] = some record_6.source := by decide
example : (match CorpusPosition.resolveAt record_6.source record_6.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_7 : Record TextPosition := {
  rule := { kind := .permission, who := "省、自治区、直辖市人民政府", what := "对残疾、孤老人员、烈属所得或因自然灾害遭受重大损失的，规定减征个人所得税的具体幅度和期限并报同级人大常委会备案", quote := "有下列情形之一的，可以减征个人所得税，具体幅度和期限，由省、自治区、直辖市人民政府规定，并报同级人民代表大会常务委员会备案：", when := "", amt := "", scope := "", cond := ["残疾、孤老人员和烈属的所得", "因自然灾害遭受重大损失的"], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨5, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_5 [⟨⟨Generated.IncomeTaxLaw.sec_5, "1", some 0⟩, [record_7.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_5 [1] = some record_7.source := by decide
example : (match CorpusPosition.resolveAt record_7.source record_7.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_8 : Record TextPosition := {
  rule := { kind := .definition, who := "居民个人", what := "综合所得以每一纳税年度的收入额减除费用六万元以及专项扣除、专项附加扣除和依法确定的其他扣除后的余额为应纳税所得额", quote := "居民个人的综合所得，以每一纳税年度的收入额减除费用六万元以及专项扣除、专项附加扣除和依法确定的其他扣除后的余额，为应纳税所得额。", when := "每一纳税年度", amt := "费用六万元及专项扣除、专项附加扣除和其他扣除", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨6, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_6 [⟨⟨Generated.IncomeTaxLaw.sec_6, "1", some 0⟩, [record_8.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_6 [1] = some record_8.source := by decide
example : (match CorpusPosition.resolveAt record_8.source record_8.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_9 : Record TextPosition := {
  rule := { kind := .definition, who := "纳税人", what := "劳务报酬所得、稿酬所得、特许权使用费所得以收入减除百分之二十费用后的余额为收入额，稿酬所得收入额减按百分之七十计算", quote := "劳务报酬所得、稿酬所得、特许权使用费所得以收入减除百分之二十的费用后的余额为收入额。稿酬所得的收入额减按百分之七十计算。", when := "", amt := "减除百分之二十的费用；稿酬所得收入额减按百分之七十计算", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨6, 0⟩, [2]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_6 [⟨⟨Generated.IncomeTaxLaw.sec_6, "2", some 1⟩, [record_9.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_6 [2] = some record_9.source := by decide
example : (match CorpusPosition.resolveAt record_9.source record_9.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_10 : Record TextPosition := {
  rule := { kind := .permission, who := "个人", what := "将其所得对教育、扶贫、济困等公益慈善事业进行捐赠的，未超应纳税所得额百分之三十部分可以从应纳税所得额中扣除", quote := "个人将其所得对教育、扶贫、济困等公益慈善事业进行捐赠，捐赠额未超过纳税人申报的应纳税所得额百分之三十的部分，可以从其应纳税所得额中扣除；国务院规定对公益慈善事业捐赠实行全额税前扣除的，从其规定。", when := "", amt := "未超过纳税人申报的应纳税所得额百分之三十的部分", scope := "", cond := [], exc := ["国务院规定对公益慈善事业捐赠实行全额税前扣除的，从其规定"], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨6, 0⟩, [3]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_6 [⟨⟨Generated.IncomeTaxLaw.sec_6, "3", some 2⟩, [record_10.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_6 [3] = some record_10.source := by decide
example : (match CorpusPosition.resolveAt record_10.source record_10.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_11 : Record TextPosition := {
  rule := { kind := .permission, who := "居民个人", what := "从中国境外取得的所得，在限额内抵免已在境外缴纳的个人所得税税额", quote := "居民个人从中国境外取得的所得，可以从其应纳税额中抵免已在境外缴纳的个人所得税税额，但抵免额不得超过该纳税人境外所得依照本法规定计算的应纳税额。", when := "", amt := "不得超过该纳税人境外所得依照本法规定计算的应纳税额", scope := "从中国境外取得的所得", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨7, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_7 [⟨⟨Generated.IncomeTaxLaw.sec_7, "1", some 0⟩, [record_11.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_7 [1] = some record_11.source := by decide
example : (match CorpusPosition.resolveAt record_11.source record_11.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_12 : Record TextPosition := {
  rule := { kind := .power, who := "税务机关", what := "对不符独立交易原则、受控低税负企业不合理不分配利润或不具合理商业目的安排获取不当税收利益的，按合理方法进行纳税调整", quote := "有下列情形之一的，税务机关有权按照合理方法进行纳税调整：", when := "", amt := "", scope := "", cond := ["个人与其关联方之间的业务往来不符合独立交易原则且无正当理由", "居民个人控制或共同控制的实际税负明显偏低企业无合理经营需要不分配或减少分配利润", "个人实施其他不具有合理商业目的的安排而获取不当税收利益"], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨8, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_8 [⟨⟨Generated.IncomeTaxLaw.sec_8, "1", some 0⟩, [record_12.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_8 [1] = some record_12.source := by decide
example : (match CorpusPosition.resolveAt record_12.source record_12.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_13 : Record TextPosition := {
  rule := { kind := .definition, who := "所得人与支付所得的单位或者个人", what := "明确个人所得税以所得人为纳税人，以支付所得的单位或者个人为扣缴义务人", quote := "个人所得税以所得人为纳税人，以支付所得的单位或者个人为扣缴义务人。", when := "", amt := "", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨9, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_9 [⟨⟨Generated.IncomeTaxLaw.sec_9, "1", some 0⟩, [record_13.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_9 [1] = some record_13.source := by decide
example : (match CorpusPosition.resolveAt record_13.source record_13.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_14 : Record TextPosition := {
  rule := { kind := .duty, who := "纳税人", what := "在需要办理汇算清缴、无扣缴义务人、扣缴义务人未扣缴、取得境外所得、移居境外注销户籍等情形下依法办理纳税申报", quote := "有下列情形之一的，纳税人应当依法办理纳税申报：", when := "", amt := "", scope := "", cond := ["取得综合所得需要办理汇算清缴", "取得应税所得没有扣缴义务人", "取得应税所得且扣缴义务人未扣缴税款", "取得境外所得", "因移居境外注销中国户籍", "非居民个人在中国境内从两处以上取得工资、薪金所得"], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨10, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_10 [⟨⟨Generated.IncomeTaxLaw.sec_10, "1", some 0⟩, [record_14.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_10 [1] = some record_14.source := by decide
example : (match CorpusPosition.resolveAt record_14.source record_14.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_15 : Record TextPosition := {
  rule := { kind := .procedure, who := "居民个人与扣缴义务人", what := "居民个人综合所得按年计算，有扣缴义务人的按月或按次预扣预缴，需要办理汇算清缴的在次年三月一日至六月三十日内办理", quote := "居民个人取得综合所得，按年计算个人所得税；有扣缴义务人的，由扣缴义务人按月或者按次预扣预缴税款；需要办理汇算清缴的，应当在取得所得的次年三月一日至六月三十日内办理汇算清缴。", when := "取得所得的次年三月一日至六月三十日内", amt := "", scope := "", cond := ["居民个人取得综合所得"], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨11, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_11 [⟨⟨Generated.IncomeTaxLaw.sec_11, "1", some 0⟩, [record_15.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_11 [1] = some record_15.source := by decide
example : (match CorpusPosition.resolveAt record_15.source record_15.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_16 : Record TextPosition := {
  rule := { kind := .duty, who := "扣缴义务人", what := "居民个人提供专项附加扣除信息的，按月预扣预缴税款时应当按照规定予以扣除，不得拒绝", quote := "居民个人向扣缴义务人提供专项附加扣除信息的，扣缴义务人按月预扣预缴税款时应当按照规定予以扣除，不得拒绝。", when := "按月预扣预缴税款时", amt := "", scope := "", cond := ["居民个人向扣缴义务人提供专项附加扣除信息"], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨11, 0⟩, [2]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_11 [⟨⟨Generated.IncomeTaxLaw.sec_11, "2", some 1⟩, [record_16.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_11 [2] = some record_16.source := by decide
example : (match CorpusPosition.resolveAt record_16.source record_16.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_17 : Record TextPosition := {
  rule := { kind := .procedure, who := "纳税人", what := "取得经营所得按年计算个人所得税，按月或按季终了后十五日内预缴申报，次年三月三十一日前办理汇算清缴", quote := "纳税人取得经营所得，按年计算个人所得税，由纳税人在月度或者季度终了后十五日内向税务机关报送纳税申报表，并预缴税款；在取得所得的次年三月三十一日前办理汇算清缴。", when := "月度或者季度终了后十五日内；取得所得的次年三月三十一日前", amt := "", scope := "", cond := ["取得经营所得"], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨12, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_12 [⟨⟨Generated.IncomeTaxLaw.sec_12, "1", some 0⟩, [record_17.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_12 [1] = some record_17.source := by decide
example : (match CorpusPosition.resolveAt record_17.source record_17.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_18 : Record TextPosition := {
  rule := { kind := .duty, who := "纳税人", what := "取得应税所得没有扣缴义务人的，向税务机关报送纳税申报表并缴纳税款", quote := "纳税人取得应税所得没有扣缴义务人的，应当在取得所得的次月十五日内向税务机关报送纳税申报表，并缴纳税款。", when := "取得所得的次月十五日内", amt := "", scope := "", cond := ["取得应税所得没有扣缴义务人"], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨13, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_13 [⟨⟨Generated.IncomeTaxLaw.sec_13, "1", some 0⟩, [record_18.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_13 [1] = some record_18.source := by decide
example : (match CorpusPosition.resolveAt record_18.source record_18.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_19 : Record TextPosition := {
  rule := { kind := .duty, who := "扣缴义务人", what := "将每月或者每次预扣、代扣的税款缴入国库，并向税务机关报送扣缴个人所得税申报表", quote := "扣缴义务人每月或者每次预扣、代扣的税款，应当在次月十五日内缴入国库，并向税务机关报送扣缴个人所得税申报表。", when := "次月十五日内", amt := "", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨14, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_14 [⟨⟨Generated.IncomeTaxLaw.sec_14, "1", some 0⟩, [record_19.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_14 [1] = some record_19.source := by decide
example : (match CorpusPosition.resolveAt record_19.source record_19.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_20 : Record TextPosition := {
  rule := { kind := .duty, who := "税务机关、登记机构与市场主体登记机关", what := "个人转让不动产或股权办理转移、变更登记时，税务机关核验应缴税款，登记机构应当查验个人所得税完税凭证", quote := "个人转让不动产的，税务机关应当根据不动产登记等相关信息核验应缴的个人所得税，登记机构办理转移登记时，应当查验与该不动产转让相关的个人所得税的完税凭证。个人转让股权办理变更登记的，市场主体登记机关应当查验与该股权交易相关的个人所得税的完税凭证。", when := "", amt := "", scope := "", cond := ["个人转让不动产办理转移登记或者个人转让股权办理变更登记"], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨15, 0⟩, [2]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_15 [⟨⟨Generated.IncomeTaxLaw.sec_15, "2", some 1⟩, [record_20.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_15 [2] = some record_20.source := by decide
example : (match CorpusPosition.resolveAt record_20.source record_20.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_21 : Record TextPosition := {
  rule := { kind := .procedure, who := "纳税人", what := "各项所得计算以人民币为单位，人民币以外的货币按人民币汇率中间价折合成人民币缴纳税款", quote := "各项所得的计算，以人民币为单位。所得为人民币以外的货币的，按照人民币汇率中间价折合成人民币缴纳税款。", when := "", amt := "", scope := "各项所得", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨16, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_16 [⟨⟨Generated.IncomeTaxLaw.sec_16, "1", some 0⟩, [record_21.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_16 [1] = some record_21.source := by decide
example : (match CorpusPosition.resolveAt record_21.source record_21.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_22 : Record TextPosition := {
  rule := { kind := .right, who := "扣缴义务人", what := "按照所扣缴的税款获得百分之二的手续费", quote := "对扣缴义务人按照所扣缴的税款，付给百分之二的手续费。", when := "", amt := "所扣缴税款的百分之二", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨17, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_17 [⟨⟨Generated.IncomeTaxLaw.sec_17, "1", some 0⟩, [record_22.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_17 [1] = some record_22.source := by decide
example : (match CorpusPosition.resolveAt record_22.source record_22.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_23 : Record TextPosition := {
  rule := { kind := .power, who := "国务院", what := "规定对储蓄存款利息所得开征、减征、停征个人所得税及其具体办法，并报全国人大常委会备案", quote := "对储蓄存款利息所得开征、减征、停征个人所得税及其具体办法，由国务院规定，并报全国人民代表大会常务委员会备案。", when := "", amt := "", scope := "储蓄存款利息所得", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨18, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_18 [⟨⟨Generated.IncomeTaxLaw.sec_18, "1", some 0⟩, [record_23.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_18 [1] = some record_23.source := by decide
example : (match CorpusPosition.resolveAt record_23.source record_23.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_24 : Record TextPosition := {
  rule := { kind := .penalty, who := "纳税人、扣缴义务人和税务机关及其工作人员", what := "违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规追究法律责任", quote := "纳税人、扣缴义务人和税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任。", when := "", amt := "", scope := "", cond := ["违反本法规定"], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨19, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_19 [⟨⟨Generated.IncomeTaxLaw.sec_19, "1", some 0⟩, [record_24.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_19 [1] = some record_24.source := by decide
example : (match CorpusPosition.resolveAt record_24.source record_24.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_25 : Record TextPosition := {
  rule := { kind := .procedure, who := "税务机关、纳税人与扣缴义务人", what := "个人所得税的征收管理依照本法和《中华人民共和国税收征收管理法》的规定执行", quote := "个人所得税的征收管理，依照本法和《中华人民共和国税收征收管理法》的规定执行。", when := "", amt := "", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨20, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_20 [⟨⟨Generated.IncomeTaxLaw.sec_20, "1", some 0⟩, [record_25.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_20 [1] = some record_25.source := by decide
example : (match CorpusPosition.resolveAt record_25.source record_25.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_26 : Record TextPosition := {
  rule := { kind := .power, who := "国务院", what := "根据本法制定实施条例", quote := "国务院根据本法制定实施条例。", when := "", amt := "", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨21, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_21 [⟨⟨Generated.IncomeTaxLaw.sec_21, "1", some 0⟩, [record_26.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_21 [1] = some record_26.source := by decide
example : (match CorpusPosition.resolveAt record_26.source record_26.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_27 : Record TextPosition := {
  rule := { kind := .effect, who := "本法", what := "确定本法自公布之日起施行", quote := "本法自公布之日起施行。", when := "自公布之日起", amt := "", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"income_tax_law", "09f7537808cedd341e04822c4f26442ae5b85d37462619beff5fe3e61359beb3", ⟨22, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.IncomeTaxLaw.sec_22 [⟨⟨Generated.IncomeTaxLaw.sec_22, "1", some 0⟩, [record_27.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.IncomeTaxLaw.sec_22 [1] = some record_27.source := by decide
example : (match CorpusPosition.resolveAt record_27.source record_27.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

end CnLaw.OfflineNormBatch
