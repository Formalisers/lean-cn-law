import CnLaw.Syntax.Projection
import CnLaw.Syntax.Continuity
import CnLaw.Syntax.SharedAdjunct
import Lean.Parser.Module

/-! Inspect original commands, before macro expansion. A model emitted by the
article itself is inside the tree. Comments and test blocks are not commands. -/
namespace CnLawNormVerify.ArticleBoundary
open Lean

private def article (cmd : Syntax) : Bool :=
  cmd.isOfKind `CnLaw.Syntax.formalizedArticleCmd

private partial def containsArticle (cmd : Syntax) : Bool :=
  article cmd || cmd.getArgs.any containsArticle

def inspect (path src : String) : CoreM Unit := do
  let commands := (← Parser.testParseModule (← getEnv) path src)[1].getArgs
  unless commands.any containsArticle do return
  let map := src.toFileMap
  for cmd in commands do
    if article cmd || [`Lean.Parser.Command.namespace, `Lean.Parser.Command.open,
        `Lean.Parser.Command.end, `Lean.Parser.Command.moduleDoc,
        `Lean.Parser.Command.eoi].contains cmd.getKind then continue
    let some start := cmd.getPos? | throwError "Missing command start in {path}"
    let some stop := cmd.getTailPos? | throwError "Missing command end in {path}"
    IO.println (Json.mkObj [("path", toJson path), ("line", toJson (map.toPosition start).line),
      ("command", toJson (String.Pos.Raw.extract src start stop))]).compress

end CnLawNormVerify.ArticleBoundary
