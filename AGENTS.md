# Repository Maintenance Guide (`vdw-cao-erdos721-lower-lean4`)

本仓库归档混合范德瓦尔登数 $W(3,k)$ 的显式二次对数下界（$\forall k \ge 2^{5200},\; W(3,k) \ge \exp((\log k)^2 / 6000)$）及 Google DeepMind `formal-conjectures` 原题 **`Erdos721.erdos_721.lower_bound`**（`FormalConjectures/ErdosProblems/721.lean`）的 **100% 纯 Mathlib（零项目外依赖）Lean 4.36.0** 确定性有限平均形式化证明，遵循 **[OurGoldbachProofs 数学成果仓库规范](https://github.com/OurGoldbachProofs/math-repository-standard)**。

## 1. 形式化与内核硬约束
- **声明不可篡改**：[`Challenge.lean`](Challenge.lean)、[`CaoAndErdos721Lower.lean`](CaoAndErdos721Lower.lean) 与 [`Solution.lean`](Solution.lean) 中的 `Erdos721.HasColorAP`、`Erdos721.Forces`、`Erdos721.HunterLowerBound`、`Erdos721.erdos_721.lower_bound` 必须与 `FormalConjectures/ErdosProblems/721.lean` 逐字符一致；`Set.IsAPOfLengthWith`、`Set.IsAPOfLength`、`Green14.mixedMonoAPGuaranteeSet`、`Green14.W` 必须与 `FormalConjectures/GreensOpenProblems/14.lean` 逐字符一致。
- **核心证明原件不可改动**：[`CaoAndErdos721Lower.lean`](CaoAndErdos721Lower.lean) 保持 Stage-2 核验原件（`1,170` 行，`51,611` 字节，SHA-256 `e9460806879a1cffdeee201ddb3bfa86ec519be8cd2864d81a63f3048dcecb8e`）。
- **Palomar 源码规范**：全部 4 个 `.lean` 文件必须以 `module` 位于第 1 行、纯 LF UTF-8、$\le 10{,}000$ 行；除 `Challenge.lean` 刻意保留的 7 条目标 `sorry` 外，全部源码与原始全文须满足 `24 + 3` 模式静态守卫 `0` 命中，所有导出定理严格落于 `[propext, Classical.choice, Quot.sound]`。
- **工具链锁定**：保持 [`lean-toolchain`](lean-toolchain)（`v4.36.0`）与 [`lake-manifest.json`](lake-manifest.json)（`mathlib4 @ fc4f59e5`，零项目外依赖）同步；严禁提交 `.lake/`、`_build/` 或 `.olean`/`.ilean`/`.trace`。

## 2. 文档与诚实先例红线
- **首页不放编译报告**：[`README.md`](README.md) 仅呈现数学定理、证明架构与先例界定；编译耗时、SHA-256、本地内核 Comparator 日志与 `#print axioms` 原始输出统一归档于 [`VERIFICATION.md`](VERIFICATION.md)；先例对照维护于 [`PRIORITY.md`](PRIORITY.md)。
- **先例诚实披露**：严禁主张“世界首发”或“GitHub 无先例”；始终如实引用 Haitao Cao（`arXiv:2609.31798`）、Zach Hunter（`arXiv:2111.01099`）、Ben Green（`arXiv:2102.01543`）以及 `shaivsaga/formal-conjectures-proofs` 与 `lefttosolve2/open-math-agents` 的既有公开形式化。
- **人类署名硬约束**：[`formalization.yaml`](formalization.yaml) 与 [`.zenodo.json`](.zenodo.json) 的人类作者/维护者字段仅限 `Helton091`。
