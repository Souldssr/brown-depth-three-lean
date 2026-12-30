# Brown 深度三矩阵秩公式复核

[中文首页](../README.md) · [English](../README.en.md) · [原始验证记录](../verification.txt)

**复核日期为 2026 年 12 月 22 日。** 本次复核针对完整项目快照，重新编译使用已有的 Lean 工具链和 mathlib 缓存。AI 协助完成本次复核、额外测试和发布材料整理。

## 数学结论

**深度三矩阵在所有权重上的有理秩等式成立。** 项目还证明了两类相邻的周期多项式关系给出整个左核，且两项交为零。结论无须假设 Tasaka 同构猜想。这里不判断首证权，也没有形式化一般的数值多重 ζ 值独立性或全部动机空间的维数公式。

复核时将原文与形式命题的对应关系、证明的完整性和有限算例分开检查。

| 检查点 | 可核对的依据 |
|---|---|
| 所求等式 | [Brown 第 32 页](https://arxiv.org/pdf/1301.3053#page=32)在式 (11.3) 后提出矩阵秩预测。该式本身写的是动机对象的维数。[Dietze 等人猜想 1.2](https://arxiv.org/pdf/1708.07210#page=2) 将矩阵秩和维数并列。这里取矩阵部分的深度三系数。 |
| 行列索引 | [式 (11.2)](https://arxiv.org/pdf/1301.3053#page=31) 用和为 $`M`$ 的有序正整数三元组。实际权重为 $`N=2M+3`$，非空情形可写成 $`M=n+3`$。其他权重在 [BrownWeights](../BrownWeights.lean) 中证明为空。 |
| 矩阵元 | [独立定义](../Spec/Statement.lean) 逐项省略位置 $`i`$，左右边界分别为 $`0`$ 和末变量，最外层为第三个指数。[逐项比较](../Spec/Match.lean#L63)及[反转行指标](../BrownNested.lean#L63)将其与[乘积约定](https://arxiv.org/pdf/1708.07210#page=5)对应。列顺序保持不变。 |
| 额外关系 | [BrownRank](../BrownRank.lean#L89) 证明读取正偶系数前后的核相等。[BrownSplit](../BrownSplit.lean) 分离周期关系和李分量。[BrownComplete](../BrownComplete.lean#L20) 给出左核的和及相交为零。 |
| 三条前提 | [BrownSqueeze](../BrownSqueeze.lean) 使用下界、上界和像包含。[BrownInjection](../BrownInjection.lean) 通过[两次周期展开](../BrownContract.lean)给出单射。[ordinary_results](../BrownComplete.lean#L11) 对每个自然数构造三条结论。 |
| 任意权重 | [BrownSpec.solved](../Spec/Match.lean#L78) 证明形式幂级数恒等式。[逐权重结论](../Spec/Match.lean#L85) 对所有 $`M`$ 成立。[BrownDepth](../BrownDepth.lean) 证明分母与逆元相乘为 1，并算出深度三系数。 |

额外的 [Check.lean](Check.lean) 只导入已完成的证明。第一个用例直接把独立定义的矩阵秩生成函数与 $`O^3-2OS`$ 比较。第二个用例对原矩阵坐标下的任意行向量 $`r`$，验证 $`rC=0`$ 当且仅当按行置换重排后的向量属于两个周期子空间之和。主证明不依赖这两个用例。

## 复验记录

| 检查 | 记录 |
|---|---|
| Lean 4.35.0-rc3，从空输出目录编译 | [60 个模块及 62 份公理报告](build35.txt) |
| Lean 4.34.1，使用相匹配的 mathlib | [同一组模块和公理报告](build34.txt) |
| Lake 在独立临时目录构建 | [构建日志](lake.txt) |
| 单文件主证明及两份独立核对模块 | [组合编译](combined.txt) · [空内核重放](fresh.txt) · [六程序导出检查](export.txt) |
| 发布版额外检查 | [跨平台审计](audit.txt) · [脚本](audit.py) |
| 独立整数计算 | [逐权重结果](../logs/finite.txt)，重跑与原始结果相同 |

检查报告仅包含 `propext`、`Classical.choice` 和 `Quot.sound`。两次干净编译均将警告视为错误。源码核对未发现占位证明、新增公理或 `native_decide`。22 个奇权重的有限测试用于排查定义和符号误差。所有权重的结论来自上面的 Lean 定理。

本次 Lake 构建通过 `--packages=local.json` 使用本地检出的依赖。9 个提交号都与[锁定清单](../lake-manifest.json)相符。GitHub 上的 Lean 和 mathlib 发布标签也已核对。此次未从网络重新下载全部依赖，未在 GitHub 托管的运行器上执行工作流。

## 如何区分各次导出

原项目将主证明分成 58 个模块，另有两个独立核对模块。原始的 [Spec.Match 导出](../logs/spec-export.txt) 来自这一版本。本次从干净编译的 60 个模块重新导出相同的 62 个目标及其依赖，得到 340,657,484 字节。[复算的 SHA-256](digest.txt) 与归档记录完全一致。

```text
59a624fcfac16b70113c1f3ed8180ba4b11c19e99d0bd74876e1816f7ec9026f
```

另一路复核先比对[单文件版](../single/BrownDepthThree.lean)的 58 段源码，仅去除模块导入，并将一个私有引理 `row` 统一为 `difference_row`。在单独的临时目录内保留 `Spec/Statement.lean`，只将 `Spec/Match.lean` 中的 `import BrownComplete` 换为 `import BrownDepthThree`。编译后对该组合执行 `leanchecker -v --fresh Spec.Match` 和 [CheckExport.py](../CheckExport.py) 的六项检查。此组合包含单文件中的审计声明，模块结构和私有名称有别于原始分模块导出，故两路导出各有自己的哈希。

本次送审原始 ZIP 的 SHA-256 为 `419db0fe7f986b6ea548ef233180bc96c45fbb444bbcaa0486e1ca9afcefa183`。原包 84 个文件的内容均与送审源目录一致，其中 83 个文件列于原包清单，另一个文件是清单自身。发布版保留了全部原始 Lean 文件、编译配置、数学说明及计算脚本的内容。发布版另有双语入口、额外检查和工作流。Windows 脚本默认新建临时构建目录，工具路径可由参数、环境变量或 Git 本地配置提供。发布版 PDF 已移除生成工具和时间元数据，18 页渲染结果与原件一致。历史日志统一使用 LF 换行，Lake 日志中的机器路径前缀替换为 `<lean>` 和 `<project>`。仓库的 [SHA256SUMS](../SHA256SUMS) 对应发布版。
