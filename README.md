# Brown 深度三矩阵秩公式的 Lean 证明

**中文** · [English](README.en.md) · [中文证明](Proof.zh.pdf) · [独立命题](Spec/Statement.lean) · [单文件版](single/BrownDepthThree.lean) · [复核报告](review/README.md) · [Apache-2.0 许可证](LICENSE)

本项目用 Lean 4 证明了 **Brown 矩阵在深度三、所有权重下的有理秩公式**，并给出了左核的直和分解。令 $`O(t)=t^3/(1-t^2)`$， $`S(t)=t^{12}/((1-t^4)(1-t^6))`$，则

```math
\sum_{N\ge 0}\mathrm{rank}_{\mathbb{Q}}(C_{N,3})t^N=O(t)^3-2O(t)S(t).
```

这里采用实际权重 $`N`$。例如，权重 15 时有 10 行，左核的两个直和项各为一维，所以秩为 8。

矩阵见 [Brown §11 式 (11.2)](https://arxiv.org/pdf/1301.3053#page=31)。本文证明的是[式 (11.3) 之后的矩阵预测](https://arxiv.org/pdf/1301.3053#page=32)和 [Dietze、Manai、Nöbel、Wagner 猜想 1.2](https://arxiv.org/pdf/1708.07210#page=2) 中的矩阵部分在深度三的情形。动机空间的维数等式、一般多重 ζ 值的线性独立性以及更高深度均在本项目范围之外。这里不主张首证。

## 快速复验

在项目根目录使用 Git、[elan](https://github.com/leanprover/elan) 和 Python 3.10 或更新版本。首次准备依赖需要联网。Windows 可将 `python3` 换成 `python.exe`。

```sh
lake exe cache get
lake build
lake env python3 -B review/audit.py
python3 -B verify.py
```

前两行构建 60 个模块。第三行核对 62 份公理报告、单文件版和两条[额外类型检查](review/Check.lean)。第四行进行独立的有限权重测试。也可查看[原始编译记录](logs/verify-60.txt)。

先读 [18 页中文证明](Proof.zh.pdf) 或 [可编辑版](Proof.zh.md)。正文第 7 节将秩和核归结为三项中间结论，附录 A 至 H 给出 Lean 所用的完整论证，并核对原矩阵的定义。形式化的入口为 [BrownComplete.lean](BrownComplete.lean)，逐项检查见 [BrownAudit.lean](BrownAudit.lean) 和 [运行记录](verification.txt)。如果只想审查命题是否对应原文，请从 [Spec/Statement.lean](Spec/Statement.lean) 开始。

## 三项结论

在命名空间 `BrownThree` 中，`OrdinaryResults n` 是 [BrownDimension.lean](BrownDimension.lean) 中的中间命题。它的三个字段分别由以下定理证明。

| 定理 | Lean 类型 | 文件 |
|---|---|---|
| `period_dimension` | `∀ n, Module.finrank ℚ (vp n) = countOS n` | [BrownComplete](BrownComplete.lean) |
| `bracket_injective` | `∀ n, Function.Injective (bracket n)` | [BrownInjection](BrownInjection.lean) |
| `bracket_exact` | `∀ n, inner n = LinearMap.range (bracket n)` | [BrownComplete](BrownComplete.lean) |

`ordinary_results : ∀ n, OrdinaryResults n` 给出三个字段的证明。`brown_formula`、`brown_period_kernel` 保留为条件引理。它们在 `depth_three_rank` 和 `depth_three_kernel` 中接收构造出的证明。最终的秩、核与生成函数定理都不要求调用方提供任何数学前提。这里的正合性指三重作用在李分量上的核等于括号映射的像。我们没有形式化动机空间 $`D_3`$ 的构造或向它的满射。

取 $`N=2n+9`$， $`D_n=\left|\lbrace (b,c)\in\mathbb{Z}_{\ge0}^2:2b+3c+3\le n\rbrace\right|`$。记 $`P_n=(V\otimes P)_N`$， $`j(v\otimes p)=[v,p]`$， $`I_n`$ 为未投影三重作用限制到三次李分量后的核。它们分别对应 `vp n`、`bracket n`、`inner n`。证明的关键是

```math
D_n\le \dim P_n=\dim j(P_n)\le\dim I_n\le D_n.
```

第一步用二元多项式的有理插值。第二步把 $`j`$ 的核中任一向量写成交错三元多项式，用两次周期方程证明它恒为零。最后两步先证明包含，再用对偶空间和多项式差分给出维数上界。等维包含给出正合性。

单射性证明见 [中文证明附录 B](Proof.zh.pdf#page=11) 和 [单位圆示意图](Circle.svg)。写 $`f=(xyz)^2g`$，取 $`M`$ 为 $`f`$ 在三个单位圆的直积上的模最大值。在最大点循环置换并调整符号后， $`s=|x-y|^2\le1`$ 且 $`|x-y-z|\le1-s`$。对 $`g`$ 逐变量用最大模原理，在闭单位多圆盘上得到 $`|f(a,b,c)|\le |abc|^2 M`$。若 $`M\gt 0`$，第一次周期展开推出 $`s\ge1/2`$，第二次推出 $`1\le 2(1+s)(1-s)^2\le3/4`$。因此 $`M=0`$。

## 最终定理与指标

- `depth_three_kernel` 证明行向量右乘的核为 `vp n ⊔ pv n`，并给出两项的 `Disjoint` 证明。
- `depth_three_original` 证明 $`\mathrm{rank}_{\mathbb{Q}} C_{2n+9,3}+2D_n=\binom{n+2}{2}`$。偶权重或 $`N\lt 9`$ 时，`C₃_empty` 证明矩阵秩为零。
- `brown_conjecture_explicit` 和 `brown_ihara_coefficients` 分别从带符号的二项式和从两个 Ihara 插入多项式的系数定义给出同一生成函数。
- `brown112_rank_explicit` 和 `brown112_depth_three` 直接使用 Brown 式 (11.2) 中嵌套多项式的系数。令 $`O(t)=t^3/(1-t^2)`$， $`S(t)=t^{12}/((1-t^4)(1-t^6))`$，有

```math
\begin{aligned}
\sum_{M\ge0}\mathrm{rank}_{\mathbb{Q}} C^{\mathrm{Br}}_M\thinspace t^{2M+3}
&=\sum_{N\ge0}\mathrm{rank}_{\mathbb{Q}} C_{N,3}\thinspace t^N\\[0pt]
&=[y^3]\frac{1}{1-O(t)y+S(t)y^2}\\[0pt]
&=O(t)^3-2O(t)S(t).
\end{aligned}
```

`Idx n` 使用从零开始的三元组 $`(a,b,c)`$，其和为 $`n`$。`OddTriple N` 使用 $`(2a+3,2b+3,2c+3)`$。`Parts M` 使用三个正整数和 $`M=n+3`$。Brown 原文按最外层是第三项的顺序嵌套，故它与 [定义 2.2、2.3](https://arxiv.org/pdf/1708.07210#page=5) 的矩阵乘积写法还相差一次行指标的首尾互换。`brown112_entry` 逐项核对，`brown112_weight` 给出所有 $`M`$ 的等秩式。

## 独立核对原式

[Spec/Statement.lean](Spec/Statement.lean) 只导入 mathlib，独立定义正整数组合、Ihara 作用、嵌套多项式、矩阵和候选等式 `BrownSpec.Claim`。它严格按 [Brown 在式 (11.2) 上方的求和式](https://arxiv.org/pdf/1301.3053#page=31) 遍历位置 $`i`$，用 `Fin.succAbove` 依次略去第 $`i`$ 个变量。两端的约定是 $`x_0=0`$ 和 $`x_{r+1}=x_r`$。

[Spec/Match.lean](Spec/Match.lean) 再导入主证明，通过正整数组合之间的显式双射，证明两份定义的嵌套多项式相等、各矩阵元相等和秩相等。`BrownSpec.solved` 证明 `Claim`。`BrownSpec.weight` 对每个 $`M`$ 给出该矩阵的秩等于深度三生成函数的 $`t^{2M+3}`$ 项系数，`BrownSpec.rank_explicit` 给出同一结论的有限求和形式。这两份文件为额外的核对模块，主证明不依赖它们。

## 源码导读

| 步骤 | 查阅入口 |
|---|---|
| 四变量消失引理与正偶投影 | [四变量证明](BrownTorus.lean)、[边界](BrownBoundary.lean)、[投影单射性](BrownProjection.lean) |
| Ihara 作用、矩阵行、等核等秩 | [三重作用](BrownTriple.lean)、[矩阵元](BrownRows.lean)、[秩与核](BrownRank.lean) |
| 未投影的直和分解与李括号 | [分解](BrownSplit.lean)、[交换子](BrownIhara.lean)、[像包含于核](BrownInclude.lean) |
| 周期空间下界 | [根轨道](BrownRoots.lean)、[切片](BrownSlice.lean)、[插值](BrownLower.lean) |
| 对偶泛函及差分的全对称分解 | [极化](BrownPolar.lean)、[交错求和](BrownOrbit.lean)、[消失](BrownDetect.lean)、[可积性](BrownClosed.lean)、[差分](BrownIntegrate.lean)、[分解](BrownDecompose.lean) |
| 李分量上核的维数上界 | [秩下界](BrownBound.lean)、[计数](BrownCount.lean)、[维数](BrownLie.lean) |
| 单位圆几何与最大模原理 | [几何界](BrownCircle.lean)、[符号选择](BrownArrange.lean)、[最大模估计](BrownMaximum.lean)、[两次展开](BrownContract.lean) |
| 三元多项式、单射性及维数相等 | [多项式表示](BrownTranslate.lean)、[周期关系](BrownEquations.lean)、[单射](BrownInjection.lean)、[上下界相等](BrownSqueeze.lean) |
| 两种原始定义与幂级数 | [奇数指标](BrownWeights.lean)、[系数](BrownOriginal.lean)、[反序嵌套](BrownNested.lean)、[生成函数](BrownGenerating.lean)、[深度三系数](BrownDepth.lean) |

## 依赖及复验

锁定版本见 [lean-toolchain](lean-toolchain)、[lakefile.toml](lakefile.toml)、[lake-manifest.json](lake-manifest.json)。仓库包括本项目源码及记录，外部库和编译缓存需另行准备。

| 依赖 | 固定版本 |
|---|---|
| Lean | `4.35.0-rc3` |
| mathlib4 | [c55e6e786f49471c72fbddbec5415808896aec1e](https://github.com/leanprover-community/mathlib4/tree/c55e6e786f49471c72fbddbec5415808896aec1e) |

本地还用 Lean `4.34.1` 和 mathlib [d13f23b723b8a846827a245b89c10fc7d3f11612](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) 交叉检查了同一组 60 个模块。主证明通过空内核重放，两个独立核对模块通过逐模块重放。Lake 构建则使用上表的主版本，通过本地路径加载依赖，并逐个比对清单中 9 项依赖的 Git 提交号。

[Lake 构建](logs/lake-build.txt)与空内核重放均通过。原始记录包括 [4.35.0-rc3 主证明](logs/main-4.35.txt)、[4.34.1 主证明](logs/main-4.34.txt)和[原式核对](logs/lake-fresh.txt)。导出的[单文件证明项](logs/single-export.txt)和[含求和式的完整证明项](logs/spec-export.txt)分别通过了下文六个程序的检查。两份日志都列出了导出文件大小、SHA-256 和各检查程序的退出码。原始 NDJSON 及库缓存未打包，项目文件校验清单见 [SHA256SUMS](SHA256SUMS)。

项目只直接依赖 mathlib。附录 B 所用的复数分析和有限维线性代数均在此依赖图内得到检查。文献所列的正合列与三元支撑定理用于说明数学背景，源码没有导入它们。

### 从空内核重放

完成上面的 Lake 构建后，可从空环境分别重放主证明和原式核对。这两步包括所导入的库，可能明显长于构建。

```sh
lake env leanchecker -v --fresh BrownAudit
lake env leanchecker -v --fresh Spec.Match
```

### 单文件复验

[BrownDepthThree.lean](single/BrownDepthThree.lean) 将主证明的 58 个模块依次合并，只导入 21 个 mathlib 模块。为避免与公开函数 `row` 重名，BrownClosed 中私有的 `row` 引理在单文件版叫 `difference_row`。两版都含末尾的类型和公理检查。单文件版已从嵌套多项式证明了秩公式，独立求和定义的额外核对保留在 `Spec/`。在匹配的 mathlib 环境里可以只核对这一个文件。

```sh
lake env lean -DwarningAsError=true single/BrownDepthThree.lean
```

### 可选的 Windows 离线复验

以下 PowerShell 7 命令用于已有独立 mathlib 检出和编译缓存的环境。将 `LEAN_BIN` 设为包含 `lean.exe` 的目录，`MATHLIB_DIR` 设为 mathlib 检出根目录。也可以直接传入这两个路径。常规 Lake 项目可直接使用前面的快速复验命令。

```powershell
$bin = $env:LEAN_BIN
$math = $env:MATHLIB_DIR
$tmp = Join-Path $env:TEMP 'Brown-depth-three'
$build = Join-Path $tmp ([guid]::NewGuid().ToString('N'))

.\Verify.ps1 -LeanBin $bin -Mathlib $math -Build $build -Spec
python.exe -B .\verify.py
```

本机专用路径也可保存在 Git 的本地配置项 `brownthree.leanBin`、`brownthree.mathlib` 和 `brownthree.tempRoot` 中。参数和环境变量优先于本地配置。

[Verify.ps1](Verify.ps1) 按依赖次序编译 58 个主模块，使用 `-DwarningAsError=true`。审计文件含 8 个带完整类型的 `example`，并对 56 条有名称的声明执行 `#print axioms`。`-Spec` 追加 2 个模块和 6 条公理报告。脚本核对名称和输出，允许的公理为 `propext`、`Classical.choice`、`Quot.sound`。还可以在命令末尾加 `-Replay` 逐模块重放本地声明，或加 `-Fresh` 从空内核重放 `BrownAudit` 的整个导入图。与 `-Spec` 合用时，`-Fresh` 会再对 `Spec.Match` 重放一次。两种重放都使用 Lean 自身内核。

[verify.py](verify.py) 独立使用 Python 整数运算，输出见[逐权重复算记录](logs/finite.txt)。它检查符号恒等式，对 $`9,11,\ldots,51`$ 的 22 个权重逐项比较三种构造，计算有理秩、三个空间的维数、像的包含关系以及二元级数的系数。有限测试用于排查定义和符号问题。

### 导出证明项并交叉检查

[CheckExport.py](CheckExport.py) 调用工具链的 `leanexport`，导出选定定理及其传递依赖。单文件版和 `BrownAudit` 各检查 56 条主定理与引理。选择 `Spec.Match` 时，另含 6 条原式核对定理，共 62 条。脚本在导出文件中查找这些定理和公理声明，再让六个程序顺次读取同一份 NDJSON。每次读取前后都校验 SHA-256。这里只检验本地刚构建的证明项，检查对象由定理列表确定。

| 检查程序 | 检查途径 |
|---|---|
| `leanchecker`、`leanchecker-paranoid` | 用默认内核及其加固构建重放 |
| `lean4lean`、`nanoda_bin`、`con-leche`、`con-ron` | 用工具链附带的其他实现核验导出的证明 |

沿用本机的 `$build` 目录，可在 `.\Verify.ps1 -Spec` 完成后直接执行以下命令。输出目录须为新目录。

```powershell
$out = Join-Path $tmp ([guid]::NewGuid().ToString('N'))
python.exe -B -u .\CheckExport.py --lean-bin $bin --mathlib $math --build $build `
    --module Spec.Match --out $out
```

运行过 `lake build` 后，可在 Lake 环境中检查主证明及原式核对。把最后的路径改为一个尚不存在的临时目录。在 Windows 上可将 `python3` 换成 `python.exe`。

```sh
lake env python3 -B -u CheckExport.py --module Spec.Match --out /tmp/brown-depth-three-export
```

下面的 PowerShell 命令沿用前面的本机路径设置，重现单文件编译和导出检查。

```powershell
$one = Join-Path $tmp ([guid]::NewGuid().ToString('N'))
$out = Join-Path $tmp ([guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $one | Out-Null
$old = $env:LEAN_PATH
$roots = @((Join-Path $math '.lake\build\lib\lean'))
foreach ($pkg in Get-ChildItem -Directory -LiteralPath (Join-Path $math '.lake\packages')) {
    $roots += Join-Path $pkg.FullName '.lake\build\lib\lean'
}
Push-Location -LiteralPath .\single
try {
    $env:LEAN_PATH = $roots -join [IO.Path]::PathSeparator
    & (Join-Path $bin 'lean.exe') -j 2 -s 65536 -DwarningAsError=true `
        -o (Join-Path $one 'BrownDepthThree.olean') BrownDepthThree.lean
    if ($LASTEXITCODE -ne 0) { throw 'Standalone build failed' }
} finally {
    $env:LEAN_PATH = $old
    Pop-Location
}
python.exe -B -u .\CheckExport.py --lean-bin $bin --mathlib $math --build $one `
    --module BrownDepthThree --out $out
```

## 来源与引用

- **原题。** F. Brown 在 [§11 式 (11.2)，第 31 页](https://arxiv.org/pdf/1301.3053v2#page=31) 定义矩阵，在[式 (11.3) 后，第 32 页](https://arxiv.org/pdf/1301.3053v2#page=32)提出矩阵秩预测。[Dietze、Manai、Nöbel 与 Wagner 的猜想 1.2，第 2 页](https://arxiv.org/pdf/1708.07210v2#page=2)并列写出维数与秩。本项目证明其中深度三的有理矩阵秩公式。
- **左核。** [Tasaka 命题 3.1，第 7 页](https://www.math.okayama-u.ac.jp/mjou/mjou64/_05_tasaka.pdf#page=7)给出周期关系的包含。[Li 命题 7.4，第 24 页](https://arxiv.org/pdf/1710.06135v4#page=24)以猜想 7.3 为前提。这里直接证明[左核分解](BrownComplete.lean)，[独立命题](Spec/Match.lean)的入口是 `BrownSpec.solved`。
- **引用本项目。** [BibTeX](CITATIONS.bib) 区分中文研究稿和形式化软件。[CITATION.cff](CITATION.cff) 以项目名标识软件，Souldssr 为维护联系人。请附版本或提交号，引用代码时注明声明名。AI 参与复核、额外测试及发布材料整理，详见[复核报告](review/README.md)。

[下载 v1.1.0 与校验值](https://github.com/Souldssr/brown-depth-three-lean/releases/tag/v1.1.0) · [GitHub 公式规范与推送前检查](GITHUB_MATH.md)

## 许可证

Copyright 2026 Souldssr

本仓库的代码和文档采用 [Apache License 2.0](LICENSE)（`Apache-2.0`）。
