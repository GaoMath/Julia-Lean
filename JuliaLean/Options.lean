-- =========================================================
-- 模块 9：全局运行配置选项 (JuliaLean/Options.lean)
-- 功能：注册编辑器中的用户可配参数，如调试模式及运行环境
-- =========================================================
import Lean
import JuliaLean.Models

set_option autoImplicit false
open Lean

namespace JuliaLean

section
variable {m : Type → Type} [Monad m] [MonadOptions m] [MonadEnv m] [MonadLift IO m]

register_option JuliaLean.verbose : Bool := {
  defValue := false
  descr := "Enable verbose log."
}

def isVerbose : m Bool := do
  match JuliaLean.verbose.get? (← getOptions) with
  | some true => return true
  | _ => return false

namespace SuggestTactics

register_option JuliaLean.suggest_tactics.check : Bool := {
  defValue := true
  descr := "Enable tactic check."
}

def checkTactics : CoreM Bool := do
  match JuliaLean.suggest_tactics.check.get? (← getOptions) with
  | some false => return false
  | _ => return true

register_option JuliaLean.suggest_tactics.model : String := {
  defValue := "generator"
}

def getGeneratorName : m String := do
  match JuliaLean.suggest_tactics.model.get? (← getOptions) with
  | some n => return n
  | _ => return "generator"

end SuggestTactics

namespace SelectPremises

register_option JuliaLean.select_premises.k : Nat := {
  defValue := 16
}

def getNumPremises : m Nat := do
  match JuliaLean.select_premises.k.get? (← getOptions) with
  | some k => return k
  | _ => return 16

end SelectPremises

end
end JuliaLean
