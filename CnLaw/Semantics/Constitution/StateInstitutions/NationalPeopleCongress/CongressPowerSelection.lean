import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.PowerVocabulary
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»

/-! 第六十二条逐项读取正式句树的语义输入及其分句层级。 -/

namespace CnLaw.Semantics.Constitution.CongressPowerSelection

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.CongressStatus (highest standing)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.GeneralPrinciple (establishSpecialRegion)
open CnLaw.Semantics.OrganizationAuthority

/-- 兜底事项中来自同一机关称谓的三个不同限定。 -/
@[legal_auxiliary "分别核验最高层级、权力范畴和机关类别"]
inductive ResidualQualifier where
  | rank (id : ObjectId)
  | domain (id : ObjectId)
  | category (id : ObjectId)
  deriving DecidableEq

/-- 为逐项读取器传输各原词的既有语义值。 -/
@[legal_auxiliary "保留词节点的语义类型，不由语法词类猜测法定内容"]
inductive Operand where
  | legislation (action : LegislativePowers.Function)
  | lawClass (target : LegislativePowers.BasicLawClass)
  | personnel (action : Personnel.Action)
  | office (value : Personnel.Office)
  | nominator (value : Personnel.Nominator)
  | body (value : OrgId)
  | organ (value : OrgRef)
  | listed (action : ListedPowers.Action)
  | subject (value : ListedPowers.Subject)
  | constraint (evaluate : FactStatus → FactStatus)
  | qualifier (value : ResidualQualifier)
  | residual (value : ListedPowers.ResidualPowerBasis)
  | region (value : LocalOrgans.Unit)
  | object (value : ObjectId)

@[legal_auxiliary "把立法动作装入原节点的读取值"]
instance : Coe LegislativePowers.Function Operand := ⟨.legislation⟩
@[legal_auxiliary "把基本法律类别装入原节点的读取值"]
instance : Coe LegislativePowers.BasicLawClass Operand := ⟨.lawClass⟩
@[legal_auxiliary "把人事动作装入原节点的读取值"]
instance : Coe Personnel.Action Operand := ⟨.personnel⟩
@[legal_auxiliary "把职务装入原节点的读取值"]
instance : Coe Personnel.Office Operand := ⟨.office⟩
@[legal_auxiliary "把提名职位装入原节点的读取值"]
instance : Coe Personnel.Nominator Operand := ⟨.nominator⟩
@[legal_auxiliary "把具名机关身份装入原节点的读取值"]
instance : Coe OrgId Operand := ⟨.body⟩
@[legal_auxiliary "把机关指称装入原节点的读取值"]
instance : Coe OrgRef Operand := ⟨.organ⟩
@[legal_auxiliary "把明列动作装入原节点的读取值"]
instance : Coe ListedPowers.Action Operand := ⟨.listed⟩
@[legal_auxiliary "把明列事项装入原节点的读取值"]
instance : Coe ListedPowers.Subject Operand := ⟨.subject⟩
@[legal_auxiliary "把同分句事实条件装入原节点的读取值"]
instance : Coe (FactStatus → FactStatus) Operand := ⟨.constraint⟩
@[legal_auxiliary "把兜底事项的限定装入原节点的读取值"]
instance : Coe ResidualQualifier Operand := ⟨.qualifier⟩
@[legal_auxiliary "把兜底事项的依据装入原节点的读取值"]
instance : Coe ListedPowers.ResidualPowerBasis Operand := ⟨.residual⟩
@[legal_auxiliary "把特别行政区的既有类型装入原节点的读取值"]
instance : Coe LocalOrgans.Unit Operand := ⟨.region⟩
@[legal_auxiliary "把其他原文指称保留在原有层级"]
instance : Coe ObjectId Operand := ⟨.object⟩

@[legal_auxiliary "逐项片段保留原字和已选中词值"]
private abbrev ItemTree := RoseTree (SelectedNode Operand)

@[legal_auxiliary "读取已选中的词值及其原文"]
private def fields (tree : ItemTree) : List (String × Operand) :=
  tree.values.filterMap fun node => node.binding.map (node.spelling, ·)

@[legal_auxiliary "区分同一条的立法、人事和明列事项的动作"]
private inductive GoverningAction where
  | legislation (action : LegislativePowers.Function)
  | personnel (action : Personnel.Action)
  | listed (action : ListedPowers.Action)

@[legal_auxiliary "按句法分句保持行为、对象与条件的共同作用域"]
private inductive ItemEffect where
  | constitutional (action : LegislativePowers.Function)
  | basicLaw (routes : List (LegislativePowers.Function × LegislativePowers.BasicLawClass))
  | personnel (routes : List Personnel.Power)
  | listed (routes : List (ListedPowers.Action × ListedPowers.Subject))
      (check : Option (FactStatus → FactStatus))
  | residual (basis : ListedPowers.ResidualPowerBasis)

@[legal_auxiliary "识别能支配分句的类型化动词"]
private def actions (subtree : ItemTree) : List GoverningAction :=
  (fields subtree).filterMap fun (_, value) => match value with
    | .legislation action => some (.legislation action)
    | .personnel action => some (.personnel action)
    | .listed action => some (.listed action)
    | _ => none

@[legal_auxiliary "用已登记的提名角色核对该分句的原文身份"]
private def nominatorText : Personnel.Nominator → String
  | .president => "中华人民共和国主席"
  | .premier => "国务院总理"
  | .militaryChair => "中央军事委员会主席"

@[legal_auxiliary "同一人事分句内检查动词、提名条件和实际支配的职务"]
private def personnelClause (actor : OrgId) (action : Personnel.Action)
    (modifiers : List ItemTree) (target : ItemTree) :
    Option ItemEffect := do
  let conditions := modifiers.flatMap fields
  let nominators := conditions.filterMap fun (word, value) => match value with
    | .nominator role => some (word, role)
    | _ => none
  let nomination ← match action, nominators with
    | .elect, [] => some none
    | .decideNominee, [(word, role)] =>
      if word == nominatorText role && modifiers.any (fun modifier =>
        ((modifier.values.find? (fun node => !node.spelling.isEmpty)).map SelectedNode.spelling == some "根据") &&
          (fields modifier).any (·.1 == "提名")) then some (some role) else none
    | _, _ => none
  guard ((fields target).all fun (_, operand) => match operand with
    | .nominator _ => false
    | _ => true)
  let officesTree : RoseTree (SelectedNode Personnel.RemovalOperand) := target.map fun node =>
    { spelling := node.spelling
      binding := match node.binding with
        | some (.office office) => some (.position office)
        | some (.body body) => some (.body body)
        | _ => none
      isModifier := node.isModifier
      sourceAddress := node.sourceAddress }
  let offices ← Personnel.officesInScope officesTree
  guard (!offices.isEmpty)
  return .personnel (offices.map fun office => ⟨actor, action, office, nomination⟩)

@[legal_auxiliary "保持直接事项与报告中的基础事项分离"]
private def listedSubjects (target : ItemTree) : Option (List ListedPowers.Subject) := do
  let project (operand : Option Operand)
      (children : List (Option (Option ListedPowers.Subject × List ListedPowers.Subject))) :
      Option (Option ListedPowers.Subject × List ListedPowers.Subject) := do
    let members ← children.mapM id
    let nested := members.flatMap Prod.snd
    match operand with
    | some (.subject subject) => return (some subject, [subject])
    | _ =>
      let direct := members.filterMap Prod.fst
      -- A report directly names its own subject. Its modifier must carry
      -- the matching underlying matter, which is not a separate target here.
      match direct with
      | [.planExecutionReport] =>
        if nested == [.developmentPlan, .planExecutionReport] then some (none, direct) else none
      | [.budgetExecutionReport] =>
        if nested == [.stateBudget, .budgetExecutionReport] then some (none, direct) else none
      | _ => return (none, nested)
  return (← target.fold (fun node => project node.binding)).2

@[legal_auxiliary "读取各分句的实际动词和同句的适用条件"]
private def clauseEffect (actor : OrgId) (clause : ItemTree) : Option ItemEffect := do
  let branches := clause.children
  let [index] := (branches.zipIdx.filter (fun (branch, _) => !(actions branch).isEmpty)).map Prod.snd
    | none
  let head ← branches[index]?
  let before := branches.take index
  let target := RoseTree.node {} (branches.drop (index + 1))
  let targetFields := fields target
  match actions head with
  | [.personnel action] => personnelClause actor action before target
  | [.legislation action] =>
    guard ([.amendConstitution, .superviseImplementation].contains action)
    guard (targetFields.any fun (_, value) => match value with
      | .object id => id == constitutionalSupremacy.constitution
      | _ => false)
    return .constitutional action
  | .legislation first :: rest =>
    let kinds ← (first :: (← rest.mapM fun act => match act with
      | .legislation action => some action
      | _ => none)).mapM fun action =>
        if [.enactBasicLaw, .amendBasicLaw].contains action then some action else none
    let classes := targetFields.filterMap fun (_, value) => match value with
      | .lawClass category => some category
      | _ => none
    guard (!classes.isEmpty && kinds.eraseDups.length == kinds.length &&
      classes.eraseDups.length == classes.length)
    return .basicLaw (classes.flatMap fun category => kinds.map (·, category))
  | .listed first :: rest =>
    let next ← rest.mapM fun act => match act with
      | .listed action => some action
      | _ => none
    let subjects ← listedSubjects target
    let checks := targetFields.filterMap fun (_, value) => match value with
      | .constraint check => some check
      | _ => none
    let check ← match subjects, checks with
      | [.standingCommitteeDecision], [check] =>
        if targetFields.any (fun (_, value) => match value with
          | .organ maker => maker == standing.committee
          | _ => false) then some (some check) else none
      | _, [] =>
        if subjects.contains .standingCommitteeDecision then none else some none
      | _, _ => none
    guard (!subjects.isEmpty && subjects.eraseDups.length == subjects.length)
    if subjects.any (fun subject => [.sarEstablishment, .sarSystem].contains subject) then
      guard (targetFields.any fun (_, value) => match value with
        | .region unit => unit == establishSpecialRegion.region
        | _ => false)
    return .listed (subjects.flatMap fun subject => (first :: next).map (·, subject)) check
  | _ => none

@[legal_auxiliary "保留每个法律项，不把项内分句合并为一个条件域"]
private def itemEffect (actor : OrgId) (exercise : ObjectId) (item : ItemTree) : Option ItemEffect := do
  let operands := fields item
  let residual := operands.filterMap fun (_, value) => match value with
    | .residual basis => some basis
    | _ => none
  if let [basis] := residual then
    let qualifiers := operands.filterMap fun (_, value) => match value with
      | .qualifier value => some value
      | _ => none
    let exerciseBound := operands.filterMap fun (_, value) => match value with
      | .object id => some id
      | _ => none
    guard (qualifiers == [.rank highest.rank, .domain highest.power, .category highest.category] &&
      exerciseBound == [exercise] && highest.holds (.organization actor))
    return .residual basis
  let clauses := (item.children.drop 1).filter (fun subtree => !(fields subtree).isEmpty)
  let effects ← clauses.mapM (clauseEffect actor)
  match effects with
  | [one] => return one
  | first :: rest =>
    let routes ← (first :: rest).mapM fun effect => match effect with
      | .personnel routes => some routes
      | _ => none
    return .personnel routes.flatten
  | [] => none

private abbrev PowerModel :=
  OrgId × NKind × LegislativePowers.Function × LegislativePowers.Function ×
      List (LegislativePowers.Function × LegislativePowers.BasicLawClass) ×
      List (List Personnel.Power) × List (List (ListedPowers.Action × ListedPowers.Subject)) ×
      ListedPowers.ResidualPowerBasis ×
      (OrgId → ListedPowers.Action → ListedPowers.Subject → FactStatus → FactStatus)

/-- 从每版真实编号项和统领句导出兼容查询。 -/
@[legal_auxiliary "依直接支配关系生成权能，不断言实际行权"]
def derive (actor : OrgRef) (exercise : ObjectId) (mode : NKind) (items : List (String × ItemTree)) :
    Option PowerModel := do
  let .organization identity := actor | none
  guard (identity == npcOrgId && mode == .power)
  let effects ← items.mapM (itemEffect identity exercise ∘ Prod.snd)
  let constitutional : List LegislativePowers.Function := effects.filterMap fun effect => match effect with
    | .constitutional action => some action
    | _ => none
  let [amendment, oversight] := constitutional | none
  guard (amendment == .amendConstitution && oversight == .superviseImplementation)
  let [legislation] := effects.filterMap (fun effect => match effect with
    | .basicLaw routes => some routes
    | _ => none) | none
  let selection := effects.filterMap (fun effect => match effect with
    | .personnel routes => some routes
    | _ => none)
  let listed := effects.filterMap (fun effect => match effect with
    | .listed routes check => some (routes, check)
    | _ => none)
  let [residual] := effects.filterMap (fun effect => match effect with
    | .residual basis => some basis
    | _ => none) | none
  let query := fun requester action target evidence =>
    if requester != identity then .negated
    else match listed.find? (fun (routes, _) => routes.contains (action, target)) with
      | some (_, check) => check.elim .established (· evidence)
      | none => .negated
  return (identity, mode, amendment, oversight, legislation,
    selection, listed.map Prod.fst, residual, query)

 @[legal_auxiliary "从编号项及所属统领句自动取得版内职权"]
instance : NumberedSentence
    ((Anchor × OrgRef) × (Anchor × ObjectId) × (Anchor × NKind) × Unit)
    Operand PowerModel where
  conclusion := "全国人大行使本版逐项列明的职权。"
  scopeNote := "各项分别确定行为、对象和明文条件。其他职权须有独立依据。"
  evaluate
    | ((subject, actor), (predicate, exercise), (nominal, mode), ()), items => do
      guard (subject.role == .sentence && predicate.role == .predicate && nominal.role == .nominal)
      derive actor exercise mode items

end CnLaw.Semantics.Constitution.CongressPowerSelection
