$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
function Invoke-Checked { param([scriptblock]$Command) & $Command; if ($LASTEXITCODE -ne 0) { throw "Command failed: $LASTEXITCODE" } }
Invoke-Checked { python scripts/audit.py inputs }
New-Item -ItemType Directory -Force logs | Out-Null
# Git for Windows Bash is the recommended reproducibility path.
Invoke-Checked { bash verify.sh }
