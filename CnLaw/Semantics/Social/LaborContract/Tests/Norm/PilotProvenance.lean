-- @audit-tag pilot-provenance
import CnLaw.Semantics.Shared.Tests.Norm.PilotRecord
import CnLaw.Semantics.Shared.LookupProvisionGenerated

namespace CnLaw.OfflineNormBatch

def record_28 : Record TextPosition := {
  rule := { kind := .definition, who := "用人单位与劳动者", what := "界定无固定期限劳动合同为约定无确定终止时间的劳动合同", quote := "无固定期限劳动合同，是指用人单位与劳动者约定无确定终止时间的劳动合同。", when := "", amt := "", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"labor_contract_law", "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428", ⟨14, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.LaborContractLaw.sec_14 [⟨⟨Generated.LaborContractLaw.sec_14, "1", some 0⟩, [record_28.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_14 [1] = some record_28.source := by decide
example : (match CorpusPosition.resolveAt record_28.source record_28.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_29 : Record TextPosition := {
  rule := { kind := .duty, who := "用人单位", what := "在连续工作满十年等法定情形下，劳动者提出或者同意续订、订立劳动合同时应当订立无固定期限劳动合同", quote := "有下列情形之一，劳动者提出或者同意续订、订立劳动合同的，除劳动者提出订立固定期限劳动合同外，应当订立无固定期限劳动合同：", when := "", amt := "", scope := "", cond := ["劳动者在该用人单位连续工作满十年", "用人单位初次实行劳动合同制度或国有企业改制重新订立合同时劳动者连续工作满十年且距法定退休年龄不足十年", "连续订立二次固定期限劳动合同且劳动者没有本法第三十九条和第四十条第一项、第二项规定情形而续订劳动合同"], exc := ["劳动者提出订立固定期限劳动合同"], refs := [] }
  source := ⟨"labor_contract_law", "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428", ⟨14, 0⟩, [2]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.LaborContractLaw.sec_14 [⟨⟨Generated.LaborContractLaw.sec_14, "2", some 1⟩, [record_29.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_14 [2] = some record_29.source := by decide
example : (match CorpusPosition.resolveAt record_29.source record_29.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_30 : Record TextPosition := {
  rule := { kind := .effect, who := "用人单位与劳动者", what := "用人单位自用工之日起满一年不与劳动者订立书面劳动合同的，视为双方已订立无固定期限劳动合同", quote := "用人单位自用工之日起满一年不与劳动者订立书面劳动合同的，视为用人单位与劳动者已订立无固定期限劳动合同。", when := "自用工之日起满一年", amt := "", scope := "", cond := ["用人单位不与劳动者订立书面劳动合同"], exc := [], refs := [] }
  source := ⟨"labor_contract_law", "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428", ⟨14, 0⟩, [3]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.LaborContractLaw.sec_14 [⟨⟨Generated.LaborContractLaw.sec_14, "3", some 2⟩, [record_30.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_14 [3] = some record_30.source := by decide
example : (match CorpusPosition.resolveAt record_30.source record_30.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_31 : Record TextPosition := {
  rule := { kind := .prohibition, who := "用人单位与劳动者", what := "按劳动合同期限分档限制试用期上限不得超过一个月、二个月或者六个月", quote := "劳动合同期限三个月以上不满一年的，试用期不得超过一个月；劳动合同期限一年以上不满三年的，试用期不得超过二个月；三年以上固定期限和无固定期限的劳动合同，试用期不得超过六个月。", when := "", amt := "分别不得超过一个月、二个月、六个月", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"labor_contract_law", "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428", ⟨19, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.LaborContractLaw.sec_19 [⟨⟨Generated.LaborContractLaw.sec_19, "1", some 0⟩, [record_31.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_19 [1] = some record_31.source := by decide
example : (match CorpusPosition.resolveAt record_31.source record_31.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_32 : Record TextPosition := {
  rule := { kind := .prohibition, who := "同一用人单位与同一劳动者", what := "只能约定一次试用期", quote := "同一用人单位与同一劳动者只能约定一次试用期。", when := "", amt := "一次", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"labor_contract_law", "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428", ⟨19, 0⟩, [2]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.LaborContractLaw.sec_19 [⟨⟨Generated.LaborContractLaw.sec_19, "2", some 1⟩, [record_32.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_19 [2] = some record_32.source := by decide
example : (match CorpusPosition.resolveAt record_32.source record_32.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_33 : Record TextPosition := {
  rule := { kind := .prohibition, who := "用人单位与劳动者", what := "以完成一定工作任务为期限或者期限不满三个月的劳动合同不得约定试用期", quote := "以完成一定工作任务为期限的劳动合同或者劳动合同期限不满三个月的，不得约定试用期。", when := "", amt := "", scope := "", cond := ["以完成一定工作任务为期限的劳动合同", "劳动合同期限不满三个月"], exc := [], refs := [] }
  source := ⟨"labor_contract_law", "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428", ⟨19, 0⟩, [3]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.LaborContractLaw.sec_19 [⟨⟨Generated.LaborContractLaw.sec_19, "3", some 2⟩, [record_33.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_19 [3] = some record_33.source := by decide
example : (match CorpusPosition.resolveAt record_33.source record_33.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_34 : Record TextPosition := {
  rule := { kind := .effect, who := "用人单位与劳动者", what := "试用期包含在劳动合同期限内；仅约定试用期的，试用期不成立，该期限为劳动合同期限", quote := "试用期包含在劳动合同期限内。劳动合同仅约定试用期的，试用期不成立，该期限为劳动合同期限。", when := "", amt := "", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"labor_contract_law", "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428", ⟨19, 0⟩, [4]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.LaborContractLaw.sec_19 [⟨⟨Generated.LaborContractLaw.sec_19, "4", some 3⟩, [record_34.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_19 [4] = some record_34.source := by decide
example : (match CorpusPosition.resolveAt record_34.source record_34.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_35 : Record TextPosition := {
  rule := { kind := .prohibition, who := "用人单位", what := "支付劳动者在试用期的工资不得低于本单位相同岗位最低档工资或者劳动合同约定工资的百分之八十，并不得低于当地最低工资标准", quote := "劳动者在试用期的工资不得低于本单位相同岗位最低档工资或者劳动合同约定工资的百分之八十，并不得低于用人单位所在地的最低工资标准。", when := "试用期", amt := "不低于本单位相同岗位最低档工资或者约定工资的百分之八十，且不低于用人单位所在地最低工资标准", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"labor_contract_law", "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428", ⟨20, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.LaborContractLaw.sec_20 [⟨⟨Generated.LaborContractLaw.sec_20, "1", some 0⟩, [record_35.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_20 [1] = some record_35.source := by decide
example : (match CorpusPosition.resolveAt record_35.source record_35.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_36 : Record TextPosition := {
  rule := { kind := .permission, who := "用人单位", what := "在医疗期满不能工作、培训调岗后仍不胜任或客观情况重大变化协商未成时，提前三十日书面通知或额外支付一个月工资后解除劳动合同", quote := "有下列情形之一的，用人单位提前三十日以书面形式通知劳动者本人或者额外支付劳动者一个月工资后，可以解除劳动合同：", when := "提前三十日以书面形式通知劳动者本人或者额外支付劳动者一个月工资后", amt := "", scope := "", cond := ["劳动者患病或者非因工负伤在规定医疗期满后不能从事原工作也不能从事另行安排的工作", "劳动者不能胜任工作且经培训或者调整工作岗位仍不能胜任", "劳动合同订立时所依据的客观情况发生重大变化致使无法履行且协商未能达成变更协议"], exc := [], refs := [] }
  source := ⟨"labor_contract_law", "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428", ⟨40, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.LaborContractLaw.sec_40 [⟨⟨Generated.LaborContractLaw.sec_40, "1", some 0⟩, [record_36.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_40 [1] = some record_36.source := by decide
example : (match CorpusPosition.resolveAt record_36.source record_36.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_37 : Record TextPosition := {
  rule := { kind := .duty, who := "用人单位", what := "按劳动者在本单位工作的年限向劳动者支付经济补偿", quote := "经济补偿按劳动者在本单位工作的年限，每满一年支付一个月工资的标准向劳动者支付。六个月以上不满一年的，按一年计算；不满六个月的，向劳动者支付半个月工资的经济补偿。", when := "", amt := "每满一年支付一个月工资；六个月以上不满一年按一年计算；不满六个月支付半个月工资", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"labor_contract_law", "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428", ⟨47, 0⟩, [1]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.LaborContractLaw.sec_47 [⟨⟨Generated.LaborContractLaw.sec_47, "1", some 0⟩, [record_37.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_47 [1] = some record_37.source := by decide
example : (match CorpusPosition.resolveAt record_37.source record_37.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_38 : Record TextPosition := {
  rule := { kind := .duty, who := "用人单位", what := "劳动者月工资高于本地区上年度职工月平均工资三倍的，按职工月平均工资三倍标准及最高不超过十二年的年限支付经济补偿", quote := "劳动者月工资高于用人单位所在直辖市、设区的市级人民政府公布的本地区上年度职工月平均工资三倍的，向其支付经济补偿的标准按职工月平均工资三倍的数额支付，向其支付经济补偿的年限最高不超过十二年。", when := "", amt := "按职工月平均工资三倍的数额支付，年限最高不超过十二年", scope := "", cond := ["劳动者月工资高于用人单位所在直辖市、设区的市级人民政府公布的本地区上年度职工月平均工资三倍"], exc := [], refs := [] }
  source := ⟨"labor_contract_law", "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428", ⟨47, 0⟩, [2]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.LaborContractLaw.sec_47 [⟨⟨Generated.LaborContractLaw.sec_47, "2", some 1⟩, [record_38.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_47 [2] = some record_38.source := by decide
example : (match CorpusPosition.resolveAt record_38.source record_38.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

def record_39 : Record TextPosition := {
  rule := { kind := .definition, who := "用人单位与劳动者", what := "界定第四十七条所称月工资为劳动者在劳动合同解除或者终止前十二个月的平均工资", quote := "本条所称月工资是指劳动者在劳动合同解除或者终止前十二个月的平均工资。", when := "劳动合同解除或者终止前十二个月", amt := "", scope := "", cond := [], exc := [], refs := [] }
  source := ⟨"labor_contract_law", "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428", ⟨47, 0⟩, [3]⟩
  targets := []
  asOf := 20261212
  schema := "cnlaw.norm.v1"
  model := "gemini-flash-norm-pilot"
  prompt := "cnlaw-norm-extract-v1.0"
  externalFacts := [] }
example : (Coverage.mk Generated.LaborContractLaw.sec_47 [⟨⟨Generated.LaborContractLaw.sec_47, "3", some 2⟩, [record_39.rule], true⟩] []).ok = true := by decide
example : TextPosition.ofPath? Generated.corpusDigest? Generated.LaborContractLaw.sec_47 [3] = some record_39.source := by decide
example : (match CorpusPosition.resolveAt record_39.source record_39.asOf with | .determined .inForce _ => true | _ => false) = true := by decide

end CnLaw.OfflineNormBatch
