# Local Lean verification. Build products stay in the temporary tree.
# -Replay rechecks project modules. -Fresh additionally replays the complete
# import graph (core, mathlib and the main proof) in one empty kernel.
# -Spec appends the independent statement and its coefficient comparison.
[CmdletBinding()]
param(
    [ValidatePattern('^[A-Za-z][A-Za-z0-9]*$')][string[]] $Module,
    [switch] $Replay,
    [switch] $Fresh,
    [switch] $Spec,
    [string] $LeanBin = $env:LEAN_BIN,
    [string] $Mathlib = $env:MATHLIB_DIR,
    [string] $Build
)
$ErrorActionPreference = 'Stop'
$oldPath = $env:Path
$oldLean = $env:LEAN_PATH
$oldTmp = $env:TMP
$oldTemp = $env:TEMP
$oldThreads = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    # Optional machine-specific paths stay outside the tracked files.
    $tmpRoot = $null
    if ((Test-Path -LiteralPath '.git') -and (Get-Command git.exe -ErrorAction SilentlyContinue)) {
        if (-not $LeanBin) { $LeanBin = git.exe config --local --get brownthree.leanBin }
        if (-not $Mathlib) { $Mathlib = git.exe config --local --get brownthree.mathlib }
        if (-not $Build) { $tmpRoot = git.exe config --local --get brownthree.tempRoot }
    }
    if (-not $LeanBin -or -not $Mathlib) {
        throw 'For an offline build, set -LeanBin and -Mathlib as described in README.md. For a standard Lake workspace, use lake build.'
    }
    if (-not $Build) {
        if (-not $tmpRoot) { $tmpRoot = [IO.Path]::GetTempPath() }
        $Build = Join-Path $tmpRoot "Brown-depth-three\$([guid]::NewGuid().ToString('N'))"
    }
    $Build = [IO.Path]::GetFullPath($Build, $PSScriptRoot)
    Write-Output "Build directory: $Build"
    New-Item -ItemType Directory -Path $Build -Force | Out-Null
    $env:TEMP=$Build
    $env:TMP=$Build
    $env:Path=$LeanBin+';'+$env:Path
    $env:LEAN_NUM_THREADS='3'
    $roots=@($Build, (Join-Path $Mathlib '.lake\build\lib\lean'))
    foreach($pkg in Get-ChildItem -LiteralPath (Join-Path $Mathlib '.lake\packages') -Directory) {
        $roots+=Join-Path $pkg.FullName '.lake\build\lib\lean'
    }
    $env:LEAN_PATH=$roots -join ';'
    $compiler=Join-Path $LeanBin 'lean.exe'
    & $compiler --version
    if ($LASTEXITCODE -ne 0) { throw 'Cannot start Lean' }
    $modules=@(
        'BrownPoly','BrownFactor','BrownAverage','BrownSign',
        'BrownTorus','BrownSymmetry','BrownBoundary','BrownRest',
        'BrownProjection','BrownDouble','BrownTriple','BrownBinomial',
        'BrownInsertion','BrownIndex','BrownRows','BrownRank',
        'BrownSplit','BrownDimension','BrownIhara','BrownHom',
        'BrownDifference','BrownIntegrate','BrownQuad','BrownClosed',
        'BrownDecompose','BrownOrbit','BrownMultinomial','BrownPolar',
        'BrownTest','BrownDetect','BrownEval','BrownRepresent',
        'BrownBound','BrownCount','BrownSort','BrownLie',
        'BrownRoots','BrownAlternate','BrownSlice','BrownLower',
        'BrownInclude','BrownSqueeze','BrownTranslate','BrownEquations',
        'BrownWeights','BrownSeries','BrownGenerating','BrownCoefficients',
        'BrownOriginal','BrownNested','BrownDepth','BrownCircle',
        'BrownArrange','BrownMaximum','BrownContract','BrownInjection',
        'BrownComplete','BrownAudit'
    )
    if ($Module) { $modules=@($Module) }
    if ($Spec) {
        New-Item -ItemType Directory -Path (Join-Path $Build 'Spec') -Force | Out-Null
        $modules += @('Spec.Statement','Spec.Match')
    }
    foreach ($name in $modules) {
        Write-Output "Checking $name"
        $stem = $name.Replace([char]'.',[IO.Path]::DirectorySeparatorChar)
        $log = & $compiler -j 3 -s 32768 -DwarningAsError=true -o (Join-Path $Build "$stem.olean") "$stem.lean" 2>&1
        $status = $LASTEXITCODE
        $log | ForEach-Object { Write-Output "$_" }
        if ($status -ne 0 -or $log -match 'sorryAx|uses .sorry.') { throw "Build failed for $name" }
        if ($name -in 'BrownAudit','Spec.Match') {
            $count = if ($name -eq 'BrownAudit') { 56 } else { 6 }
            $proofs = [regex]::Matches(($log -join ' '), "'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
            $expected = @(Get-Content -Encoding utf8 -LiteralPath "$stem.lean" |
                Where-Object { $_ -match '^#print axioms ' } |
                ForEach-Object { $_.Substring(14).Trim() })
            $actual = @($proofs | ForEach-Object { $_.Groups[1].Value })
            if ($expected.Count -ne $count -or $proofs.Count -ne $count -or
                ($actual | Sort-Object -Unique).Count -ne $count -or
                (Compare-Object -ReferenceObject $expected -DifferenceObject $actual -CaseSensitive)) {
                throw "Expected the $count named axiom reports from $stem.lean"
            }
            foreach ($proof in $proofs) {
                $deps = ($proof.Groups[2].Value -split ',\s*' | ForEach-Object { $_.Trim() } | Sort-Object) -join ','
                if ($deps -ne 'Classical.choice,propext,Quot.sound') {
                    throw "Unexpected axiom dependency for $($proof.Groups[1].Value): $deps"
                }
            }
            Write-Output "All $count named axiom reports passed."
        }
    }
    $env:LEAN_NUM_THREADS='1'
    if ($Replay) {
        & (Join-Path $LeanBin 'leanchecker.exe') -v @modules
        if ($LASTEXITCODE -ne 0) { throw 'Replay failed' }
    }
    if ($Fresh) {
        if ('BrownAudit' -notin $modules) { throw 'Fresh replay requires BrownAudit.' }
        $targets = @('BrownAudit')
        if ($Spec) { $targets += 'Spec.Match' }
        foreach ($target in $targets) {
            & (Join-Path $LeanBin 'leanchecker.exe') -v --fresh $target
            if ($LASTEXITCODE -ne 0) { throw "Fresh kernel replay failed for $target" }
            Write-Output 'Fresh kernel replay passed.'
        }
    }
    Write-Output "Checked $($modules.Count) module(s)."
} finally {
    $env:Path=$oldPath
    $env:LEAN_PATH=$oldLean
    $env:TEMP=$oldTemp
    $env:TMP=$oldTmp
    $env:LEAN_NUM_THREADS=$oldThreads
    Pop-Location
}
