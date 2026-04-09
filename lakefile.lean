-- =========================================================
-- 模块 11：Lean 4 工程包管理与依赖配置文件 (lakefile.lean)
-- 功能：声明形式化前端项目配置及基础编译选项，挂载核心数学依赖库
-- =========================================================
import Lake
open Lake DSL System Lean Elab

set_option autoImplicit false

package JuliaLean where
  preferReleaseBuild := true
  precompileModules := true
  buildType := BuildType.release

require mathlib from git "https://github.com/leanprover-community/mathlib4"

@[default_target]
lean_lib JuliaLean {
}

lean_lib JuliaLeanTests {
  globs := #[.submodules "JuliaLeanTests".toName]
}
