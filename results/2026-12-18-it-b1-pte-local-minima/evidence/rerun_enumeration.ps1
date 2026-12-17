# Optional expensive reproduction; NOT required by the lightweight checker.
$ErrorActionPreference = 'Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'IT_B1_Multiplicity_Check_R2.cs')
@([ITB1MultiplicityCheck]::Run(13, 1),
  [ITB1MultiplicityCheck]::Run(17, 5),
  [ITB1MultiplicityCheck]::Run(19, 7)) | ForEach-Object { $_ | ConvertFrom-Json } | ConvertTo-Json -Depth 6
