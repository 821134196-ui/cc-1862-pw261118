# build.ps1 — Windows PowerShell build (native Windows, no WSL/Docker).

$ErrorActionPreference = "Stop"
Set-Location (Join-Path $PSScriptRoot "..")
$Root = Get-Location
$Coq  = Join-Path $Root "coq"
$Rt   = Join-Path $Root "runtime"

Write-Host "== 1/3  Coq proof check (coq\Merge\*.v) =="
Push-Location $Coq
try {
  & coqc -Q . "" Merge/Api.v
  if ($LASTEXITCODE -ne 0) { throw "Api.v failed" }
  & coqc -Q . "" Merge/Order.v
  if ($LASTEXITCODE -ne 0) { throw "Order.v failed" }
  & coqc -Q . "" Merge/Exec.v
  if ($LASTEXITCODE -ne 0) { throw "Exec.v failed" }
  & coqc -Q . "" Merge/Safety.v
  if ($LASTEXITCODE -ne 0) { throw "Safety.v failed" }
  & coqc -Q . "" Merge/Extract.v
  if ($LASTEXITCODE -ne 0) { throw "Extract.v failed" }

  Write-Host "== 2/3  extraction produced merge.ml =="
  Copy-Item -Force (Join-Path $Coq "merge.ml") (Join-Path $Rt "merge.ml")
  Get-ChildItem (Join-Path $Root "samples") -Filter *.csv |
    Copy-Item -Destination $Rt -Force
}
finally { Pop-Location }

Write-Host "== 3/3  build and run the checker =="
Push-Location $Rt
try {
  & ocamlopt merge.ml check.ml -o check.exe
  if ($LASTEXITCODE -ne 0) { throw "ocamlopt failed" }
  & .\check.exe
  if ($LASTEXITCODE -ne 0) { throw "checker reported failures" }
}
finally { Pop-Location }
