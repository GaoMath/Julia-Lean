-- =========================================================
-- 模块 5：模型接口定义规范 (JuliaLean/Models/Interface.lean)
-- 功能：定义底层模型的通用签名，确保系统通信解耦
-- =========================================================
set_option autoImplicit false
namespace JuliaLean

class TextToText (τ : Type) where
  generate (model : τ) (input : String) (targetPrefix : String) : IO $ Array (String × Float)

class TextToVec (τ : Type) where
  encode : τ → String → IO FloatArray

def generate {τ : Type} [TextToText τ] (model : τ) (input : String) (targetPrefix : String := "") : IO $ Array (String × Float) :=
  TextToText.generate model input targetPrefix

def encode {τ : Type} [TextToVec τ] (model : τ) (input : String) : IO FloatArray :=
  TextToVec.encode model input

end JuliaLean
