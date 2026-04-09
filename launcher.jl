# =========================================================
# 模块 2：Web GUI 启动器与配置生成 (launcher.jl)
# 功能：在本地临时拉起可视化网页界面，提供动态切换算力引擎及配置 API 密钥的交互视窗，并自动唤醒底层核心服务。
# =========================================================
using Pkg
Pkg.instantiate()
using HTTP
using JSON

const MODELS = Dict(
    "DeepSeek (官方 API)" => ("https://api.deepseek.com/chat/completions", "deepseek-chat"),
    "智谱 GLM-4 (旗舰版)" => ("https://open.bigmodel.cn/api/paas/v4/chat/completions", "glm-4-plus"),
    "千问最强旗舰 (qwen-max)" => ("https://dashscope.aliyuncs.com/compatible-mode/v1/chat/completions", "qwen-max"),
    "Ollama (本地免费离线)" => ("http://127.0.0.1:11434/v1/chat/completions", "qwen2.5-coder")
)

const HTML_CONTENT = """
<!DOCTYPE html>
<html lang="zh-CN">
<head>
    <meta charset="UTF-8">
    <title>Julia Lean - 配置中心</title>
    <style>
    body { font-family: 'Segoe UI', sans-serif; background: #f1f5f9; color: #000000; display: flex; justify-content: center; align-items: center; height: 100vh; margin: 0; }
    .container { background: #ffffff; padding: 40px; border-radius: 10px; border: 1px solid #cccccc; box-shadow: 0 4px 15px rgba(0,0,0,0.1); width: 400px; }
    h2 { margin-top: 0; text-align: center; color: #000000; }
    label { display: block; margin-top: 20px; font-size: 13px; color: #333333; font-weight: bold; }
    select, input { width: 100%; padding: 12px; margin-top: 8px; border-radius: 5px; border: 1px solid #999999; background: #ffffff; color: #000000; box-sizing: border-box; outline: none; }
    select:focus, input:focus { border-color: #3b82f6; }
    button { width: 100%; padding: 14px; margin-top: 30px; border-radius: 5px; border: none; background: #3b82f6; color: #ffffff; font-size: 15px; font-weight: bold; cursor: pointer; }
    option { background: #ffffff; color: #000000; }
    </style>
</head>
<body>
    <div class="container" id="mainBox">
        <h2>⚡ 引擎配置中心</h2>
        <label>1. 选择算力引擎:</label>
        <select id="modelSelect">
            <option value="DeepSeek (官方 API)">DeepSeek</option>
            <option value="智谱 GLM-4 (旗舰版)">智谱 GLM-4</option>
            <option value="千问最强旗舰 (qwen-max)">Qwen Max</option>
            <option value="Ollama (本地免费离线)">Ollama</option>
        </select>
        <label>2. API Key (选择 Ollama 可留空):</label>
        <input type="password" id="apiKey" placeholder="sk-...">
        <button onclick="launch()">🚀 挂载引擎并启动通信服务器</button>
    </div>
    <script>
        function launch() {
            const model = document.getElementById('modelSelect').value;
            const apiKey = document.getElementById('apiKey').value;
            if (!model.includes("Ollama") && apiKey.trim() === "") {
                alert("必须输入 API Key 才能调用云端模型！");
                return;
            }
            fetch('/start', {
                method: 'POST',
                headers: { 'Content-Type': 'application/json' },
                body: JSON.stringify({ model: model, key: apiKey })
            }).then(() => {
                document.getElementById('mainBox').innerHTML = "<h2 style='color:#10b981'>✅ 引擎挂载成功</h2><p style='text-align:center;color:#94a3b8'>本地通信服务已激活。您可以关闭此网页并返回 VS Code 进行沙箱推演。</p>";
            });
        }
    </script>
</body>
</html>
"""

server_closed = Channel{Bool}(1)

function start_ui_server()
    server = HTTP.serve!("127.0.0.1", 8080) do req
        if req.target == "/"
            return HTTP.Response(200, ["Content-Type" => "text/html; charset=utf-8"], HTML_CONTENT)
        elseif req.target == "/start"
            data = JSON.parse(String(req.body))
            sel = data["model"]
            key = occursin("Ollama", sel) ? "local-ollama-bypass" : data["key"]
            api_url, model_name = MODELS[sel]
            
            open("config.json", "w") do f
                JSON.print(f, Dict("API_URL" => api_url, "MODEL_NAME" => model_name, "API_KEY" => key), 4)
            end
            
            put!(server_closed, true)
            return HTTP.Response(200, "OK")
        else
            return HTTP.Response(404, "Not Found")
        end
    end
    return server
end

println("[UI] 正在渲染 8080 端口的可视化界面...")
server = start_ui_server()

if Sys.iswindows()
    run(`cmd /c start http://127.0.0.1:8080`)
end

take!(server_closed)
close(server)

println("\n[SYS] 接收到用户配置，正在无缝拉起核心路由服务...\n")
include("server.jl")