import Mathlib.Tactic
import JuliaLean

open Nat

-- 进阶测试案例：双重分配律（四个变量的完全展开）
example (a b c d : ℕ) : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  suggest_tactics 🛠️
