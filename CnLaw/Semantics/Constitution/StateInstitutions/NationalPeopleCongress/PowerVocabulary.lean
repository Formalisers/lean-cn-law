import CnLaw.Semantics.Constitution.Shared.CongressPowerTypes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Syntax.ScopedMembers
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-! 第六十二条、第六十三条和既有查询共用的动作、职位与机关类型。
权能适用和原文位置由正式条文树提供。 -/



namespace CnLaw.Semantics.Constitution.Personnel
open CnLaw.Organization

/-- 罢免项中的机关指称和职务分居各自的原词节点。 -/
@[legal_auxiliary "向逐项读取器传送原节点的机关和职务，构造子本身不是法定分类",
  deprecated "Read the owner and member directly from the selected typed subtree." (since := "2026-12-20")]
inductive RemovalOperand where
  | body (identity : OrgId)
  | position (office : Office)

open CnLaw.Semantics.OrganizationAuthority CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)

@[legal_auxiliary "用具名机关身份检验职务所属，不决定罢免行为是否发生"]
private def officeBody (office : Office) : OrgId :=
  match office with
  | .president | .vicePresident => stateNature.subject.id
  | .premier | .vicePremier | .stateCouncillor | .minister | .commissionDirector
  | .auditorGeneral | .secretaryGeneral => stateCouncilOrgId
  | .militaryChair | .militaryMember => centralMilitaryCommissionOrgId
  | .supervisionDirector => nationalSupervisionCommissionOrgId
  | .courtPresident => supremeCourtOrgId
  | .procuratorGeneral => supremeProcuratorateOrgId

@[legal_auxiliary "核对职务短语中的机关名称和已登记的稳定身份"]
private def namedRemovalBody (word : String) : Option OrgId :=
  if word == "中华人民共和国" then some stateNature.subject.id
  else stateCouncilNames.decode word <|> centralMilitaryCommissionNames.decode word <|>
    nationalSupervisionCommissionNames.decode word <|> supremeCourtNames.decode word <|>
    supremeProcuratorateNames.decode word

@[legal_auxiliary "按句法所属范围读取原文列明的职务",
  deprecated "Use the selected typed subtree to read the owner and member." (since := "2026-12-20")]
def officesInScope (tree : RoseTree (SelectedNode RemovalOperand)) :
    Option (List Office) :=
  SelectedNode.scopedMembers
    (fun | .body identity => .inl identity | .position office => .inr office)
    (fun spelling identity => namedRemovalBody spelling == some identity)
    officeBody tree

end CnLaw.Semantics.Constitution.Personnel
