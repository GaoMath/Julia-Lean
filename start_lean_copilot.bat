@echo off
:: =========================================================
:: 模块 1：系统启动与环境安检脚本 (start_lean_copilot.bat)
:: 功能：初始化底层引擎，唤醒 Web GUI 启动器进行可视化配置
:: =========================================================
if "%~1"=="NEW_WINDOW" goto MAIN_LOGIC
start "" "%~f0" NEW_WINDOW
exit

:MAIN_LOGIC
chcp 65001 >nul
title Julia Lean Copilot Launcher - V1.0
color F0

echo =======================================================================
echo.
echo        _       _ _          _
echo       ^| ^|     ^| (_)        ^| ^|
echo       ^| ^|_   _^| ^|_  __ _   ^| ^|     ___  __ _ _ __
echo   _   ^| ^| ^| ^| ^| ^| ^|/ _` ^|  ^| ^|    / _ \/ _` ^| '_ \
echo  ^| ^|__^| ^| ^|_^| ^| ^| ^| (_^| ^|  ^| ^|___^|  __/ (_^| ^| ^| ^| ^|
echo   \____/ \__,_^|_^|_^|\__,_^|  ^|______\___^|\__,_^|_^| ^|_^|
echo.
echo                 版本: V1.0   系统架构: 多模型动态路由引擎
echo =======================================================================

:: 1. Check Julia Environment
echo [INIT] Checking Julia environment...
julia --version >nul 2>&1
if %errorlevel% neq 0 (
    color 0C
    echo [FATAL ERROR] Julia not found!
    echo Please install from: https://julialang.org/downloads/
    echo Note: Ensure "Add Julia to PATH" is checked during installation.
    pause
    exit
)
echo [OK] Julia engine is ready.
echo.

:: 2. Sync Dependencies
echo [SYNC] Synchronizing package dependencies...
julia --project=. -e "using Pkg; Pkg.instantiate()"
echo [OK] Dependencies synchronized.
echo.

:: 3. Launch Web GUI
echo [START] Launching Web GUI configuration center...
julia --project=. launcher.jl

echo.
Pause