# 混合范德瓦尔登数 $W(3, k)$ 的显式二次对数下界与 Erdős 第 721 题下界（纯 Mathlib Lean 4.36.0）/ Explicit Quadratic-Log Lower Bound for $W(3, k)$ and Erdős Problem 721 Lower Bound (Pure-Mathlib Lean 4.36.0)

本仓库以 **100% 纯 Mathlib（零项目外依赖）**在 **Lean 4.36.0** 内核中给出基于有限平均的确定性证明，对所有 $k \ge 2^{5200}$ 建立混合范德瓦尔登数的显式二次对数下界：

$$\forall k \ge 2^{5200},\qquad \exp\!\left(\frac{(\log k)^2}{6000}\right) \le W(3, k),$$

并同时严格证明 Google DeepMind `formal-conjectures`（`FormalConjectures/ErdosProblems/721.lean`）中的逐字符原题 **`Erdos721.erdos_721.lower_bound`**（`HunterLowerBound`）、无条件超多项式下界 **`Erdos721.superpolynomial_lower`**，以及经 Mathlib Hales–Jewett 定理桥接至 `FormalConjectures/GreensOpenProblems/14.lean` 逐字符定义 `Green14.W 3 k` 的 **`Erdos721.cao_W_explicit`** 与 **`Erdos721.cao_W_lower`**。

核心证明模块 [`CaoAndErdos721Lower.lean`](CaoAndErdos721Lower.lean) 仅 **`1,170`** 行，完全自包含于纯 Mathlib，**全程不引入概率空间、测度论或傅里叶分析**，仅依赖 $\mathbb{Z}/p\mathbb{Z}$ 上的有限二阶矩平均、变维 Behrend 球面与 Bertrand 公设；全部 `7` 条 Palomar 目标定理经 [`Solution.lean`](Solution.lean) 导出，与 [`Challenge.lean`](Challenge.lean) 逐字符对齐。

This repository provides a **self-contained, 1,170-line, 100% pure-Mathlib (zero project dependencies)** Lean 4.36.0 deterministic finite-averaging proof over `ZMod p` (zero probability spaces, zero measure theory, zero Fourier analysis) with explicit constants **`c = 1/6000`** and **`K = 2^5200`**, unconditionally establishing both:
- **`Erdos721.erdos_721.lower_bound`** (`HunterLowerBound`, matching `FormalConjectures/ErdosProblems/721.lean` character-for-character),
- **`Erdos721.cao_W_explicit`**: `∀ k ≥ 2^5200, Real.exp (1/6000 * (Real.log k)^2) ≤ Green14.W 3 k` (bridged directly into the verbatim `Green14.W` definition via Hales–Jewett),
- alongside **`Erdos721.cao_explicit`**, **`Erdos721.cao_quadratic_log_lower`**, **`Erdos721.cao_lower_bound`**, **`Erdos721.superpolynomial_lower`**, and **`Erdos721.cao_W_lower`**.

[Palomar 挑战接口](Challenge.lean) · [核心 1,170 行证明](CaoAndErdos721Lower.lean) · [Palomar 证明导出](Solution.lean) · [公理审计](VerifyAxioms.lean) · [先例与贡献边界](PRIORITY.md) · [复现与核验](VERIFICATION.md)

---

## 主要定理 / Main Formalized Statements

| 声明 / Declaration | 数学结论 / Mathematical Statement | 来源接口 |
| --- | --- | --- |
| `Erdos721.erdos_721.lower_bound` | `HunterLowerBound`：$\exists c > 0,\;\exists K \ge 3,\;\forall k \ge K,\;\exists N,\;\neg\mathrm{Forces}(N,k) \land \exp\!\left(c\frac{(\log k)^2}{\log\log k}\right) \le N+1$ | 逐字符匹配 `FormalConjectures/ErdosProblems/721.lean` |
| `Erdos721.cao_explicit` | $\forall k \ge 2^{5200},\;\exists N,\;\neg\mathrm{Forces}(N,k) \land \exp\!\left(\frac{(\log k)^2}{6000}\right) \le N+1$ | 显式常数 $c = 1/6000,\; K = 2^{5200}$ |
| `Erdos721.cao_quadratic_log_lower` / `Erdos721.cao_lower_bound` | $\exists c > 0,\;\exists K \ge 3,\;\forall k \ge K,\;\exists N,\;\neg\mathrm{Forces}(N,k) \land \exp(c(\log k)^2) \le N+1$ | `Erdos721.Forces` 渐近二次对数下界 |
| `Erdos721.superpolynomial_lower` | $\forall d \in \mathbb{N},\;\exists K,\;\forall k \ge K,\;\exists N,\;\neg\mathrm{Forces}(N,k) \land k^d < N+1$ | 无条件超多项式下界 |
| `Erdos721.cao_W_explicit` | $\forall k \ge 2^{5200},\;\exp\!\left(\frac{(\log k)^2}{6000}\right) \le \mathrm{Green14.W}(3, k)$ | 经 Hales–Jewett 桥接至 `Green14.W` |
| `Erdos721.cao_W_lower` | $\exists c > 0,\;\exists K \ge 3,\;\forall k \ge K,\;\exp(c(\log k)^2) \le \mathrm{Green14.W}(3, k)$ | `Green14.W` 渐近二次对数下界 |

---

## 数学证明架构 / Mathematical Proof Architecture

取二进尺度 $n = \lfloor (\log_2 k)/520 \rfloor \ge 10$（对 $k \ge 2^{5200}$），$X = 2^n$，标签基 $B = 2^{20}$，变维标签维数 $r = 24n$，子数列长 $L = X^{520} = B^r U$（$U = X^{40}$），重数上界 $M = UJ = X^{130}$（$J = X^{90}$），势权 $w = X^{100}$，Behrend 维数 $d = 8n$ 与边长 $s = 2^{8n}$，素数指数 $q = 64n^2 + 8n$，并由 Mathlib 的 Bertrand 公设选取素数 $2^q = (2s)^d < p \le 2^{q+1}$：

1. **有限二阶矩估计（`Cao.moments`, `Cao.dev`, `Cao.many`, `Cao.few`）**：
   - 在有限域 $\mathbb{F}_p$ 上直接统计仿射映射碰撞计数 $h(a,b) = |\{x \in S : ax+b \in A\}|$ 的精确一阶与二阶矩，导出方差界 $\sum_{a,b}(p h(a,b) - |S||A|)^2 \le p^3 |S||A|$。
   - 无需测度论或概率空间，即可同时得到非零斜率成功仿射对下界（当 $|S||A| \ge 4p$ 时至少 $p^2/2$ 个）与坏斜率个数的确定性上界 $|S|\cdot \#\{\text{bad slopes}\} \le B^2 p$。
2. **变维向下取整体积控制（`Cao.floorVolume`, `Cao.lengths`）**：
   - 令 $m = \lfloor p/B \rfloor$；在 $2rB \le p$ 下用自然数归纳证明 $p^r \le 2B^r m^r$，在整个变维区间 $r = 24n$ 上一致关闭取整损失。
3. **贪心同步斜率选取（`Cao.greedySlope`, `Cao.slope`）**：
   - 维护所有非零公差方向的幸存集势能 $\sum_\delta w^{b(\delta)} \le 2^r p < w^n$，通过有限平均逐坐标选取共同标量向量 $t \in \mathbb{F}_p^r$，迫使每个方向的坏步数严格小于 $n$，从而每条长度 $L$ 的非退化等差数列落入任意标签盒 $z + I^r$ 的点数不超过 $M = UJ$。
4. **变维 Behrend 球面帽与禁止标签预算（`Cao.cap`, `Cao.cost`, `Cao.rich`, `Cao.labels`）**：
   - 利用 Mathlib `Behrend.exists_large_sphere` 在维度 $8n$、边长 $2^{8n}$ 构造无 3-AP 球面并按基 $2s-1$ 编码（满足 $2a < p$ 无模回绕），得到满足 $16p \le U|A|$ 的循环无 3-AP 集合 $A \subseteq \mathbb{F}_p$。
   - 结合分离禁止集容量界 $8J|\mathrm{avoid}(C,m)| \le p^r$，每条未覆盖数列均有至少 $1/(16J)$ 比例的可行标签同时满足分离条件与成功仿射命中。
5. **覆盖迭代、无红 3-AP 安全性与实指数转换（`Cao.iterate`, `Cao.shrink`, `Cao.extend`, `Cao.safe`, `Cao.cover`, `Cao.board`, `Cao.realBound`）**：
   - 经 $T = 256n^2$ 组（每组 $D = 16J$ 步）有限平均贪心覆盖，每组使未覆盖数列数至少减半，耗尽所有 $p^2 < 2^T$ 条非退化长度-$L$ 数列；标签分离与 $A$ 的无 3-AP 性共同阻止任何红 3-AP，拉回至 $[1, p-1]$ 得 $\neg\mathrm{Forces}(p-1, k)$。
   - 结合 $572^2 / 6000 < 64$、$0 < \log 2 \le 1$ 及 $\log\log k \ge 1$（$k \ge 16$），立即给出 `cao_explicit`、`erdos_721.lower_bound` 与 `superpolynomial_lower`；再由 Mathlib `Combinatorics.Line.exists_mono_in_high_dimension`（Hales–Jewett 定理）证 `Green14.mixedMonoAPGuaranteeSet 3 k` 非空并导出 `cao_W_explicit` 与 `cao_W_lower`。

---

## 诚实先例与贡献界定 / Honest Prior-Art & Scope Disclosure

本仓库**不主张**“全球首个二次对数下界 Lean 形式化”或“GitHub 尚无先例”，而如实记录以下公开先例（详表见 [PRIORITY.md](PRIORITY.md)）：

- **数学优先权**：$W(3,k) \ge \exp(c(\log k)^2)$ 的渐近阶归属于 **Haitao Cao**（[`arXiv:2609.31798`](https://arxiv.org/abs/2609.31798), 2026）；此前的 $\exp(c(\log k)^2 / \log\log k)$ 下界及 `Erdos721.HunterLowerBound` 命题源自 **Ben Green**（[`arXiv:2102.01543`](https://arxiv.org/abs/2102.01543), 2022）与 **Zach Hunter**（[`arXiv:2111.01099`](https://arxiv.org/abs/2111.01099), 2022）。
- **既有 GitHub 形式化先例**：`shaivsaga/formal-conjectures-proofs`（[`Green14HunterVDW/Solution.lean`](https://github.com/shaivsaga/formal-conjectures-proofs/blob/d50b61d12aae32173f996c9bf6cafcbbeae4b4bd/proofs/GreensOpenProblems/Green14HunterVDW/Solution.lean#L699-L726)）与 `lefttosolve2/open-math-agents`（[`Erdos721.erdos_721.lower_bound.lean`](https://github.com/lefttosolve2/open-math-agents/blob/0ea4a3fe08e93808f7d3b42f3b46fe734522e73c/proofs/Erdos721.erdos_721.lower_bound.lean#L3540-L3547)）已公开各自独立形式化。
- **本仓库的明确独立贡献**：提供一份仅 `1,170` 行、**100% 纯 Mathlib（零项目外依赖）**、**零概率空间/零测度论/零傅里叶分析**的确定性有限平均证明，并带有**显式常数** $c = 1/6000,\; K = 2^{5200}$，在单文件内同时覆盖 `Erdos721.erdos_721.lower_bound`（截至 `2026-12-27`，`google-deepmind/formal-conjectures` `main` 分支的 `ErdosProblems/721.lean` 尚无任何 `formal_proof` 链接）与 `Green14.W 3 k ≥ exp((log k)^2 / 6000)`。

完整复现命令、顺序冷编译耗时、文件 SHA-256、本地内核 Comparator 校验与全部 `#print axioms` 原始日志归档于 [VERIFICATION.md](VERIFICATION.md)。

---

## 贡献与许可证 / Attribution and license

- **维护者 / Maintainer**: `Helton091` (`OurGoldbachProofs`)
- **许可证**：**Apache License 2.0**（[`LICENSE`](LICENSE)）。目标声明适配自 `google-deepmind/formal-conjectures`（Apache-2.0）。
