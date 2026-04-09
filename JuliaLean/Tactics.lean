-- =========================================================
-- 模块 7：核心战术生成与沙箱预检 (JuliaLean/Tactics.lean)
-- 功能：捕获用户请求目标，执行后台静默模拟运行并验证语法
-- =========================================================
import Lean
import Lean.Meta.Tactic.TryThis
import JuliaLean.Models.External
import JuliaLean.Models.Interface

open Lean Elab Tactic Lean.Parser
open Lean.Meta.Tactic.TryThis

namespace JuliaLean

def juliaModel : ExternalGenerator := {
  name := "generator"
  host := "localhost"
  port := 23333
}

syntax (name := suggestTactics) "suggest_tactics" (ppSpace str)? : tactic

@[tactic suggestTactics]
def evalSuggestTactics : Tactic := fun stx => do
  let goals ← getGoals
  if goals.isEmpty then
    throwError "[ERROR] No goals."
  let target ← getMainTarget
  let input := (← Meta.ppExpr target).pretty

  let reply : Array (String × Float) ← generate juliaModel input ""
  let mut annotatedReplies : Array (String × Float × Bool) := #[]
  for (t, s) in reply do
    match runParserCategory (← getEnv) `tactic t with
    | Except.error _ =>
      annotatedReplies := annotatedReplies.push (t, s, false)
    | Except.ok tacStx =>
      let savedState ← saveState
      let isValid ← try
        evalTactic tacStx
        pure true
      catch _ =>
        pure false
      finally
        savedState.restore
      annotatedReplies := annotatedReplies.push (t, s, isValid)

  let suggestions : Array Suggestion := annotatedReplies.map fun (t, s, isValid) => {
    suggestion := SuggestionText.string t,
    postInfo? := if isValid then
      some s!" ({Float.toString s}) [PASS]"
    else
      some s!" ({Float.toString s}) [FAIL]",
    style? := none
  }
  if suggestions.isEmpty then
    logInfo "[WARN] Empty res."
  else
    addSuggestions stx suggestions

end JuliaLean
