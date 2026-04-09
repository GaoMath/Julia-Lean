# =========================================================
# 模块 3：云端路由与战术生成通信服务 (server.jl)
# 功能：在本地搭建轻量级 HTTP 服务器，接收 Lean 4 证明状态，处理与外部算力的网络交互，并将解析后的战术代码无缝回传。
# =========================================================
using HTTP
using JSON

const CONFIG_FILE = "config.json"

if !isfile(CONFIG_FILE)
    println("[FATAL ERROR] config.json not found! Please run start_lean_copilot.bat")
    exit(1)
end

config = JSON.parsefile(CONFIG_FILE)
const API_URL = config["API_URL"]
const MODEL_NAME = config["MODEL_NAME"]
const API_KEY = strip(config["API_KEY"])

const CORS_HEADERS = [
    "Access-Control-Allow-Origin" => "*",
    "Access-Control-Allow-Headers" => "*",
    "Access-Control-Allow-Methods" => "POST, OPTIONS"
]

function call_llm(state::String)
    prompt = """
    You are an expert Lean 4 theorem prover. 
    The current proof state is:
    $state
    
    Provide EXACTLY 5 DIFFERENT valid Lean 4 tactics that could be used as the next step.
    Include a mix of basic manual steps (e.g., `rw [mul_add]`, `apply h`) and automation.
    
    CRITICAL INSTRUCTIONS:
    - Output ONLY a valid JSON array of strings.
    - DO NOT provide any explanations, notes, or polite chat.
    - DO NOT use markdown formatting (no ```json or ```lean blocks).
    
    Expected format example:
    ["ring", "rw [mul_add]", "rw [add_mul]", "induction a", "simp"]
    """

    headers = [
        "Content-Type" => "application/json",
        "Authorization" => "Bearer $API_KEY"
    ]

    body = JSON.json(Dict(
        "model" => MODEL_NAME,
        "messages" => [
            Dict("role" => "system", "content" => "You are a pure Lean 4 tactic generator. Output strictly a JSON array of strings."),
            Dict("role" => "user", "content" => prompt)
        ],
        "temperature" => 0.7, 
        "max_tokens" => 200
    ))

    try
        response = HTTP.post(API_URL, headers=headers, body=body, readtimeout=30)
        result = JSON.parse(String(response.body))
        raw_text = result["choices"][1]["message"]["content"]
        
        clean_text = strip(replace(raw_text, r"```(json|lean)?|```" => ""))
        tactics_array = JSON.parse(clean_text)
        
        tactics_with_scores = []
        current_score = 0.98 
        
        for tac in tactics_array
            push!(tactics_with_scores, Dict("output" => String(tac), "score" => round(current_score, digits=2)))
            current_score -= 0.12 
            if current_score < 0.1
                current_score = 0.15
            end
        end
        return tactics_with_scores
    catch e
        println("[ERROR] Call/Parse failed: ", e)
        return []
    end
end

function handle_request(req::HTTP.Request)
    if req.method == "OPTIONS"
        return HTTP.Response(200, CORS_HEADERS, "")
    end
    
    try
        data = JSON.parse(String(req.body))
        state = get(data, "input", "")
        println("[DEBUG] Req_bytes: ", length(state))
        
        tactics_with_scores = call_llm(state)
        response_json = JSON.json(Dict("outputs" => tactics_with_scores))
        
        println("[DEBUG] Res_bytes: ", length(response_json))
        return HTTP.Response(200, CORS_HEADERS, response_json)
    catch e
        println("[FATAL] Handler err: ", e)
        fallback_json = JSON.json(Dict("outputs" => []))
        return HTTP.Response(500, CORS_HEADERS, fallback_json)
    end
end

println("---------------------------------------------------")
println("[INFO] Server ACTIVE (127.0.0.1:23333)")
println("---------------------------------------------------")
HTTP.serve(handle_request, "127.0.0.1", 23333)