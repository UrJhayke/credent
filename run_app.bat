@echo off
title CREDENT System
cd /d "%~dp0"
echo Starting CREDENT System...
start "" cmd /c "timeout /t 3 /nobreak >nul && start chrome http://localhost:8501"
call ".\venv\Scripts\python.exe" -m streamlit run app.py --server.headless true
pause
