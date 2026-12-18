import CnLaw.Syntax.Article
open Lean Elab Command
private def leaves := [
  `CnLaw.Syntax.articleWrittenLeaf, `CnLaw.Syntax.articleWrittenReviewedLeaf,
  `CnLaw.Syntax.articleWrittenFieldsLeaf, `CnLaw.Syntax.articleWrittenLinkedLeaf,
  `CnLaw.Syntax.articleWrittenBoundLeaf,
  `CnLaw.Syntax.articleWrittenReferenceLeaf, `CnLaw.Syntax.articleParentRelationLeaf]
private def retainedBranch (s : TSyntax `term) : Option (Option Syntax) :=
  match s with
  | `(node_version retained_from $_:term $[through $_:term]? => $tree:term) => some (some tree.raw)
  | `(node_version retained_from $_:term $[through $_:term]? absent) => some none
  | _ => none

private partial def quotation (s : Syntax) : String :=
  if leaves.contains s.getKind then s[2].isStrLit?.getD ""
  else if let `(ClauseTree.writtenToken $_:term $word:str) := (⟨s⟩ : TSyntax `term) then
    word.getString
  else if let `([$branches:term,*]) := (⟨s⟩ : TSyntax `term) then
    match branches.getElems.toList.mapM retainedBranch with
    -- Labels show the first authored alternative. Each realized edition is
    -- verified independently; never concatenate mutually exclusive source words.
    | some (some first :: _) => quotation first
    | some (none :: _) => ""
    | _ => String.join (s.getArgs.toList.map quotation)
  else String.join (s.getArgs.toList.map quotation)
private partial def layers (f : FileMap) (s : Syntax) : List Json :=
  let nested := s.getArgs.toList.flatMap (layers f)
  let kind := s.getKind
  let sentence := [`CnLaw.Syntax.articleSourceAddressInForce, `CnLaw.Syntax.articleSourceAddressAtRoot,
    `CnLaw.Syntax.articleSourceAtRoot].contains kind
  if sentence || [`CnLaw.Syntax.articleIndentedPhrase, `CnLaw.Syntax.articleIndentedTerm].contains kind then
    let role := if sentence then "句子" else
      match s[1].getId.toString with
      | "S" => "从句"
      | "ADP" => "介词短语"
      | "NOUN" => "名词短语"
      | "VERB" => "动词短语"
      | "PROPN" => "专名短语"
      | "ADJ" => "形容词短语"
      | other => other
    let role := if (s[2].getArgs.any fun t => t.getArgs.any fun x => x.getId == `adjunction) then
      role ++ "·修饰" else role
    let pos := f.toPosition (s.getPos?.getD ⟨0⟩)
    Json.mkObj [("line",toJson pos.line),("role",toJson role),("quotation",toJson (quotation s))] :: nested
  else nested
private def articleLayers (env : Environment) (path : String) : IO (List Json) := do
  let input ← IO.FS.readFile path
  let context := Parser.mkInputContext input path
  let (_, initial, messages) ← Parser.parseHeader context
  let mut state := initial
  let mut messages := messages
  let mut result := []
  repeat
    let (command, next, log) := Parser.parseCommand context { env, options := {} } state messages
    if Parser.isTerminalCommand command then break
    state := next
    messages := log
    if command.isOfKind `CnLaw.Syntax.formalizedArticleCmd then
      let lines := layers context.fileMap command
      let start := (context.fileMap.toPosition (command.getPos?.getD ⟨0⟩)).line
      let stop := (context.fileMap.toPosition (command.getTailPos?.getD ⟨0⟩)).line
      result := Json.mkObj [("start", toJson start), ("end", toJson stop),
        ("layers", toJson lines)] :: result
  return result.reverse

elab "#articleLayers" : command => do
  let some manifest ← IO.getEnv "CNLAW_ARTICLE_LAYER_INPUT" |
    throwError "set CNLAW_ARTICLE_LAYER_INPUT to a list of source files"
  let paths := (← IO.FS.readFile manifest).splitOn "\n" |>.filter (!·.isEmpty)
  let env ← getEnv
  let results ← paths.mapM fun path => do
    let layers ← articleLayers env path
    return (path, toJson layers)
  liftIO <| IO.println (Json.mkObj results).compress

#articleLayers
