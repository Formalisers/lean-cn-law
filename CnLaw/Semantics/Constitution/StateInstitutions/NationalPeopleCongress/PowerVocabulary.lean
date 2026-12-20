import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Syntax.Article
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-! 第六十二条、第六十三条和既有查询共用的动作、职位与机关类型。
权能适用和原文位置由正式条文树提供。 -/

namespace CnLaw.Semantics.Constitution.LegislativePowers
open CnLaw.Organization


/-- 第62条第1—3项明列的行为类别。立法与监督分别建模，不把监督等同制定法律。 -/
@[legal_model, legal_action] inductive Function where
  | amendConstitution | superviseImplementation | enactBasicLaw | amendBasicLaw
  deriving DecidableEq, Repr

/-- 其他基本法律仍须属于基本法律；不由兜底词自动认定某一普通法律应
由全国人大制定。实际基本法律性质可能须独立认定。 -/
@[legal_model, legal_non_action] inductive BasicLawClass where
  | criminal | civil | stateInstitutions | otherBasicLaw
  deriving DecidableEq

end CnLaw.Semantics.Constitution.LegislativePowers

namespace CnLaw.Semantics.Constitution.Personnel
open CnLaw.Organization


/-- 第62、63条人事事项的职务全集，用类型保存不同职务，避免由相同机关名称合并主席、总理等职位。 -/
@[legal_model, legal_non_action] inductive Office where
  | president | vicePresident | premier | vicePremier | stateCouncillor | minister
  | commissionDirector | auditorGeneral | secretaryGeneral | militaryChair | militaryMember
  | supervisionDirector | courtPresident | procuratorGeneral
  deriving DecidableEq, Repr

/-- 第62条选举、决定人选与第63条罢免的动作不同，即使职务相同也不合并。 -/
@[legal_model, legal_action] inductive Action where
  | elect | decideNominee | remove
  deriving DecidableEq, Repr

/-- 第62条明列的提名职务，不能从机关身份推定本次提名已经作出。 -/
@[legal_model, legal_non_action] inductive Nominator where
  | president | premier | militaryChair
  deriving DecidableEq, Repr

/-- 这里只核验所引条款的权限范围。其中选举与罢免条款未列提名条件；其他法源中的程序要求另查。
人事权限记录包含有权机关、动作、职位及可能的提名来源。none 是本条没有明列提名条件，不意味着所有程序均可省略。 -/
@[legal_model] structure Power where
  actor : OrgId
  action : Action
  office : Office
  nomination : Option Nominator
  deriving DecidableEq, Repr

/-- 罢免项中的机关指称和职务分居各自的原词节点。 -/
@[legal_auxiliary "向逐项读取器传送原节点的机关和职务，构造子本身不是法定分类"]
inductive RemovalOperand where
  | body (identity : OrgId)
  | position (office : Office)

open CnLaw.Semantics.OrganizationAuthority CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateInstitutions (stateNature)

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

@[legal_auxiliary "按句法所属范围读取原文列明的职务"]
def officesInScope (tree : RoseTree (SelectedNode RemovalOperand)) :
    Option (List Office) :=
  let interpret (node : SelectedNode RemovalOperand)
      (children : List (Option OrgId × (Option OrgId → Option (List Office)))) :
      Option OrgId × (Option OrgId → Option (List Office)) :=
    match node.binding with
    | some (.body body) =>
      (some body, fun _ => do
        guard (namedRemovalBody node.spelling == some body && children.isEmpty)
        return [])
    | some (.position office) =>
      (none, fun inherited => do
        guard (inherited == some (officeBody office) && children.isEmpty)
        return [office])
    | none =>
      let governing := if node.isModifier then
        match children with
        | [(some body, _)] => some body
        | _ => none
      else none
      (governing, fun inherited => do
        let body ← match children.filterMap Prod.fst with
          | [] => some inherited
          | [body] => some (some body)
          | _ => none
        return (← children.mapM (fun (_, visit) => visit body)).flatten)
  (tree.fold interpret).2 none

/-- 逐项核对职务与当前短语的具名机关，共用统领句的罢免职权。 -/
@[legal_auxiliary "从已核各项和统领句生成授权记录"]
def deriveRemovalAuthority (actor : OrgRef) (mode : CnLaw.NKind) (action : Action)
    (items : List (String × RoseTree (SelectedNode RemovalOperand))) :
    Option (OrgId × CnLaw.NKind × Action × List (List Power)) := do
  let .organization identity := actor | none
  guard (identity == npcOrgId && mode == .power && action == .remove)
  let groups ← items.mapM fun (_, item) => do
    let offices ← officesInScope item
    guard (!offices.isEmpty)
    return offices.map fun office => ⟨identity, action, office, none⟩
  return (identity, mode, action, groups)

end CnLaw.Semantics.Constitution.Personnel

namespace CnLaw.Semantics.Constitution.ListedPowers
open CnLaw.Organization


/-- 第62条第10—15项中的审查、批准、改变、撤销和决定为不同法定动作，不能仅凭同一事项认定所有动作都属于职权。 -/
@[legal_model, legal_action] inductive Action where
  | examine | approve | change | revoke | decide
  deriving DecidableEq, Repr

/-- 第62条第10—15项按计划、预算、常委会决定、区划、特别行政区及战争和平区分对象。 -/
@[legal_model, legal_non_action] inductive Subject where
  | developmentPlan | planExecutionReport | stateBudget | budgetExecutionReport
  | standingCommitteeDecision | provinceEstablishment | autonomousRegionEstablishment
  | municipalityEstablishment | sarEstablishment | sarSystem | warAndPeace
  deriving DecidableEq, Repr

/-- 第16项是真正开放的其他职权依据：某事项是否应由最高国家权力机关
行使须独立确认，不将本项当作自授权或任意决定权。 -/
@[legal_model, legal_non_action] inductive ResidualPowerBasis where
  | highestStatePowerOrganMatter deriving DecidableEq

end CnLaw.Semantics.Constitution.ListedPowers
