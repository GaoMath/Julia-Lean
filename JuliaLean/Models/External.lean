-- =========================================================
-- 模块 6：云端外部通信模型 (JuliaLean/Models/External.lean)
-- 功能：构建 HTTP POST 封装，与本地端口服务进行通信
-- =========================================================
import Lean
import JuliaLean.Models.Interface

set_option autoImplicit false
open Lean

namespace JuliaLean

structure ExternalModel where
  name : String
  host : String := "localhost"
  port : UInt16 := 23333
  deriving Inhabited, Repr

structure ExternalGenerator extends ExternalModel
  deriving Repr

structure GeneratorRequest where
  name : String
  input : String
  «prefix» : String
  deriving ToJson

structure Generation where
  output: String
  score: Float
  deriving FromJson

structure GeneratorResponse where
  outputs : Array Generation
  deriving FromJson

structure EncoderRequest where
  name : String
  input : String
  deriving ToJson

structure EncoderResponse where
  outputs : Array Float
  deriving FromJson

def send {α β : Type} [ToJson α] [FromJson β] (req : α) (url : String) : IO β := do
  let reqStr := (toJson req).pretty 99999999999999999
  let out ← IO.Process.output {
    cmd := "curl"
    args := #["-X", "POST", url, "-H", "accept: application/json", "-H", "Content-Type: application/json", "-d", reqStr]
  }
  if out.exitCode != 0 then
    throw $ IO.userError s!"[ERROR] Remote req failed: {url}"
  let some json := Json.parse out.stdout |>.toOption
    | throw $ IO.userError "[ERROR] Invalid JSON"
  let some res := (fromJson? json : Except String β) |>.toOption
    | throw $ IO.userError "[ERROR] Schema mismatch"
  return res

def ExternalGenerator.generate (model : ExternalGenerator) (input : String) (targetPrefix : String) : IO $ Array (String × Float) := do
  let url := s!"http://{model.host}:{model.port}/generate"
  let req : GeneratorRequest := {
    name := model.name,
    input := input,
    «prefix» := targetPrefix
  }
  let res : GeneratorResponse ← send req url
  return res.outputs.map fun g => (g.output, g.score)

instance : TextToText ExternalGenerator := ⟨ExternalGenerator.generate⟩

structure ExternalEncoder extends ExternalModel
  deriving Repr

def ExternalEncoder.encode (model : ExternalEncoder) (input : String) : IO FloatArray := do
  let url := s!"http://{model.host}:{model.port}/encode"
  let req : EncoderRequest := {
    name := model.name,
    input := input,
  }
  let res : EncoderResponse ← send req url
  return FloatArray.mk res.outputs

instance : TextToVec ExternalEncoder := ⟨ExternalEncoder.encode⟩

end JuliaLean
