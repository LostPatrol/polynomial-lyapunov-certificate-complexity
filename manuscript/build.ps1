# Build the SICON review manuscript and supplement with the official SIAM files.
param(
    [Parameter(Mandatory)][string] $SiamTemplate,
    [Parameter(Mandatory)][string] $OutputDir,
    [switch] $Render
)

$ErrorActionPreference = 'Stop'
$siamStyle = (Resolve-Path -LiteralPath $SiamTemplate).Path
foreach ($requiredFile in 'siamart251216.cls', 'siamplain.bst') {
    if (-not (Test-Path -LiteralPath (Join-Path $siamStyle $requiredFile) -PathType Leaf)) {
        throw "Missing SIAM template file $requiredFile."
    }
}
$pdfBuild = (New-Item -ItemType Directory -Path $OutputDir -Force).FullName
$pdfFlag = '-output-directory=' + $pdfBuild.Replace('\', '/')

# Each pass has its own console log. TeX also maintains the normal job log.
function Invoke-SiconTex([string] $Name, [int] $Pass) {
    $texConsole = Join-Path $pdfBuild "$Name-console-$Pass.log"
    & pdflatex -halt-on-error -interaction=nonstopmode -file-line-error $pdfFlag "$Name.tex" > $texConsole 2>&1
    if ($LASTEXITCODE -ne 0) {
        Get-Content -LiteralPath $texConsole -Tail 30
        throw "TeX failed for $Name on pass $Pass."
    }
}

$oldTexInputs = $env:TEXINPUTS
$oldBstInputs = $env:BSTINPUTS
$oldBibInputs = $env:BIBINPUTS
$env:TEXINPUTS = "$siamStyle;"
$env:BSTINPUTS = "$siamStyle;"
$env:BIBINPUTS = "$PSScriptRoot;"
Push-Location -LiteralPath $PSScriptRoot
try {
    Invoke-SiconTex paperA-sicon 1
    Push-Location -LiteralPath $pdfBuild
    try {
        & bibtex paperA-sicon
        if ($LASTEXITCODE -ne 0) { throw 'BibTeX failed for the SICON manuscript.' }
    } finally {
        Pop-Location
    }
    Invoke-SiconTex paperA-sicon 2
    Invoke-SiconTex paperA-sicon 3
    Invoke-SiconTex supplement 1
    Invoke-SiconTex supplement 2
    foreach ($name in 'paperA-sicon', 'supplement') {
        $pdfFile = Join-Path $pdfBuild "$name.pdf"
        & pdfinfo $pdfFile | Select-String -Pattern '^Title:|^Pages:|^Page size:'
        if ($LASTEXITCODE -ne 0) { throw "PDF inspection failed for $name." }
        if ($Render) {
            & pdftoppm -r 125 -png $pdfFile (Join-Path $pdfBuild "$name-page")
            if ($LASTEXITCODE -ne 0) { throw "Poppler rendering failed for $name." }
        }
    }
} finally {
    Pop-Location
    $env:TEXINPUTS = $oldTexInputs
    $env:BSTINPUTS = $oldBstInputs
    $env:BIBINPUTS = $oldBibInputs
}
