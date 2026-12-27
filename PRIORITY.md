# 公开先例与贡献范围 / Prior work and scope

> **核查截止日期 / Audit cutoff**：`2026-12-27`（UTC）  
> **适用范围**：本文件如实界定 `Helton091/vdw-cao-erdos721-lower-lean4` 关于 $W(3,k) \ge \exp(c(\log k)^2)$ 与 Erdős Problem 721 下界（`Erdos721.erdos_721.lower_bound`）在数学优先权、既有 GitHub 公开形式化与独立工程贡献之间的清晰边界。本仓库**不主张**“全球首个形式化”或“GitHub 尚无先例”。

---

## 1. 公开先例对照表

| 公开时间 | 来源与版本 | 已证明 / 公开范围 | 与本仓库的关系 |
| --- | --- | --- | --- |
| `2022` | Ben Green, *New lower bounds for van der Waerden numbers*, Forum Math. Pi 10 ([`arXiv:2102.01543`](https://arxiv.org/abs/2102.01543)) | 建立 $W(3, k) \ge \exp(c (\log k)^{4/3 - o(1)})$ 突破性超多项式下界 | 确立现代超多项式 $W(3,k)$ 下界理论起点 |
| `2022` | Zach Hunter, *Improved lower bounds for van der Waerden numbers*, Combinatorica 42, 1231–1252 ([`arXiv:2111.01099`](https://arxiv.org/abs/2111.01099)) | 改进至 $W(3, k) \ge \exp\!\left(c\frac{(\log k)^2}{\log\log k}\right)$ | 确立 `Erdos721.HunterLowerBound` 的数学优先权 |
| `2026` | Haitao Cao ([`arXiv:2609.31798`](https://arxiv.org/abs/2609.31798)) | 将渐近下界进一步推进至 $W(3, k) \ge \exp(c(\log k)^2)$，消除 $\log\log k$ 因子 | **确立 $W(3,k) \ge \exp(c(\log k)^2)$ 渐近阶的数学优先权** |
| `2026-12` | `shaivsaga/formal-conjectures-proofs` ([`Green14HunterVDW/Solution.lean`](https://github.com/shaivsaga/formal-conjectures-proofs/blob/d50b61d12aae32173f996c9bf6cafcbbeae4b4bd/proofs/GreensOpenProblems/Green14HunterVDW/Solution.lean#L699-L726), Palomar `PALOMAR-2026-12-19-000147`) | 公开 Lean 4 形式化，覆盖 `Green14` 下的二次对数 / Hunter 渐近下界（未对上游代码做独立重编） | **确立既有 GitHub 二次对数 Lean 形式化先例** |
| `2026-12` | `lefttosolve2/open-math-agents` ([`Erdos721.erdos_721.lower_bound.lean`](https://github.com/lefttosolve2/open-math-agents/blob/0ea4a3fe08e93808f7d3b42f3b46fe734522e73c/proofs/Erdos721.erdos_721.lower_bound.lean#L3540-L3547)) | 公开 Lean 4 形式化，直接面向 DeepMind 的 `Erdos721.erdos_721.lower_bound` 声明（约 3,550 行，未对上游代码做独立重编） | **确立既有 GitHub 针对 `Erdos721.erdos_721.lower_bound` 的形式化先例** |
| `2026-12-27` | `google-deepmind/formal-conjectures` `main` ([`FormalConjectures/ErdosProblems/721.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/721.lean)) | 截至 `2026-12-27`，`721.lean` 中 `erdos_721.lower_bound` 仍为 `sorry`，且主干尚无已合入的 `formal_proof` 链接 | 本仓库提供逐字符匹配的独立纯 Mathlib 证明与 Palomar 打包接口 |
| `2026-12-27` | **本仓库 (`Helton091/vdw-cao-erdos721-lower-lean4`)** | 独立 `1,170` 行、**100% 纯 Mathlib（零项目外依赖）**确定性有限平均证明（零概率空间、零测度论、零傅里叶分析），显式给出 $c = 1/6000,\; K = 2^{5200}$，同时证明 `Erdos721.erdos_721.lower_bound`、`Erdos721.cao_explicit`、`Erdos721.cao_quadratic_log_lower`、`Erdos721.cao_lower_bound`、`Erdos721.superpolynomial_lower` 及经 Hales–Jewett 桥接的 `Erdos721.cao_W_explicit` / `Erdos721.cao_W_lower` | 明确作为独立、简洁、显式常数、无概率论依赖的纯 Mathlib 形式化与 Palomar 标准化条目 |

---

## 2. 方法差异与独立价值说明 / Methodological Distinction

1. **纯初等有限平均（零概率/零测度/零傅里叶）**：核心证明完全工作在有限域 $\mathbb{F}_p = \mathrm{ZMod}\;p$ 的有限计数与二阶矩平均上，仅导入 6 个基础 Mathlib 模块（有限域、Behrend 球面、Bertrand 公设、Hales–Jewett、`ExponentialBounds`、`Tactic`），无任何外部工程依赖。
2. **显式有效常数与双接口覆盖**：直接给出无隐藏渐近常数的显式界 $\forall k \ge 2^{5200},\; \exp((\log k)^2 / 6000) \le W(3, k)$，在同一独立模块内同时对齐 `FormalConjectures/ErdosProblems/721.lean`（`Erdos721.Forces` / `HunterLowerBound`）与 `FormalConjectures/GreensOpenProblems/14.lean`（`Green14.W 3 k`），并通过 Hales–Jewett 定理严格排除 `sInf ∅ = 0` 退化风险。
3. **检核局限声明**：上述对 `shaivsaga/formal-conjectures-proofs` 与 `lefttosolve2/open-math-agents` 的先例比对基于公开源码查阅，未在本地重新编译第三方仓库；优先权时间线以各公开文献与仓库公开提交为准。
