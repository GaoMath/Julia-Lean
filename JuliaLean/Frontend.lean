-- =========================================================
-- 模块 8：前端建议组件渲染 (JuliaLean/Frontend.lean)
-- 功能：处理模型返回结果在编辑器 UI 层面的可视化渲染
-- =========================================================
import Lean
import JuliaLean.Options
import Lean.Meta.Tactic.TryThis
import Batteries.Data.MLList.Basic
import Batteries.Control.Nondet.Basic

open Lean Parser Elab Tactic
set_option autoImplicit false

open Lean.Meta.Tactic.TryThis in
def suggestion (tac : String) (msgs : MessageLog := {}) : TacticM Suggestion := do
  let goals ← getGoals
  let postInfo? ← if goals.isEmpty then pure none else
    let mut str := "\nRemaining subgoals:"
    for g in goals do
      let goalType ← instantiateMVars (← g.getType)
      let e ← g.withContext do (PrettyPrinter.ppExpr goalType)
      str := str ++ Format.pretty ("\n⊢ " ++ e)
    pure (some str)
  let msg? ← msgs.toList.findM? fun m => do pure <|
    m.severity == MessageSeverity.information && (← m.data.toString).startsWith "Try this: "
  let suggestion ← match msg? with
    | some m => pure <| SuggestionText.string (((← m.data.toString).drop 10).takeWhile (· != '\n')).toString
    | none => pure <| SuggestionText.string tac
  return { suggestion, postInfo? }

def withMessageLog (t : TacticM Unit) : TacticM MessageLog := do
  let initMsgs ← modifyGetThe Core.State fun st => (st.messages, { st with messages := {} })
  t
  modifyGetThe Core.State fun st => (st.messages, { st with messages := initMsgs })

def withoutInfoTrees (t : TacticM Unit) : TacticM Unit := do
  let trees := (← getInfoState).trees
  t
  modifyInfoState fun s => { s with trees }

open Lean.Meta.Tactic.TryThis in
def hint (stx : Syntax) (tacStrs : Array String) (check : Bool) : TacticM Unit := do
  if check then
    let tacStxs ← tacStrs.filterMapM fun tstr : String => do match runParserCategory (← getEnv) `tactic tstr with
      | Except.error _ => return none
      | Except.ok stx => return some (tstr, stx)
    let tacs := Nondet.ofList tacStxs.toList
    let results := tacs.filterMapM fun t : (String × Syntax) => do
      if let some msgs ← observing? (withMessageLog (withoutInfoTrees (evalTactic t.2))) then
        return some (← getGoals, ← suggestion t.1 msgs)
      else
        return none
    let results ← (results.toMLList.takeUpToFirst fun r => r.1.1.isEmpty).asArray
    let results := results.qsort (·.1.1.length < ·.1.1.length)
    addSuggestions stx (results.map (·.1.2))
    match results.find? (·.1.1.isEmpty) with
    | some r =>
      setMCtx r.2.term.meta.meta.mctx
    | none => admitGoal (← getMainGoal)
  else
    let tacsNoCheck : Array Suggestion := tacStrs.map fun tac => { suggestion := SuggestionText.string tac }
    addSuggestions stx tacsNoCheck
