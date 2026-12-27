# 复现与核验 / Reproduction and verification

> **核验日期**：`2026-12-27`（UTC）  
> **核验范围**：本文件记录 `Helton091/vdw-cao-erdos721-lower-lean4` 的锁定工具链（100% 纯 Mathlib，零项目外依赖）、全部 4 个 Lean 4.36.0 模块的严格单进程顺序冷编译耗时与 `lake build` 验证记录、`24 + 3` 模式静态禁令守卫（原始全文与去注释代码均为 `0` 命中）、本地内核级 Palomar Comparator（`Lean.Kernel.isDefEq` + `structEq`）校验以及全部 `#print axioms` 原始输出。

---

## 1. 锁定环境与可复制复现命令

- **Lean 工具链**：`leanprover/lean4:v4.36.0` ([`lean-toolchain`](lean-toolchain)，`Lean 4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Mathlib 锁定提交**：`leanprover-community/mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（9 包纯 Mathlib 锁定见 [`lake-manifest.json`](lake-manifest.json)，**零项目外依赖**）

```bash
# 完整纯 Mathlib 工程构建与公理审计
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
```

---

## 2. 顺序冷编译、`lake build` 验证、静态守卫与 SHA-256 审计表

所有模块以严格单进程顺序（每次仅 1 个 `lean.exe` 进程，`-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，默认 `maxHeartbeats`）完成独立冷编译（`.olean` 产物输出至外部临时目录，仓库内零构建产物），且在独立副本中通过完整串行 `lake build`（Lake 5.0.0 / Lean 4.36.0，4/4 默认目标全部 `exit 0`）：

| 模块 | 行数 | 字节数 | 冷编译耗时（纯 `lean.exe`） | 串行 `lake build`（模块耗时） | 退出码 / 警告 | SHA-256（纯 LF UTF-8） |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| [`Challenge.lean`](Challenge.lean) | `125` | `5,014` | `14.80s` | `7.0s` (`exit 0`, 3,982 jobs) | `exit 0` · 仅 7 条目标 `sorry` | `1459a1bad72af8e44fe3397273bba267fbcd5d4c9278d9695a94b1b62941a0ff` |
| [`CaoAndErdos721Lower.lean`](CaoAndErdos721Lower.lean) | `1,170` | `51,611` | `23.72s`（Stage-1：`15.93s` / `22.04s`） | `16s` (`exit 0`, 6,742 jobs) | `exit 0` · `0` 警告 | `e9460806879a1cffdeee201ddb3bfa86ec519be8cd2864d81a63f3048dcecb8e` |
| [`Solution.lean`](Solution.lean) | `18` | `725` | `9.03s` | `10s` (`exit 0`, 6,744 jobs) | `exit 0` · `0` 警告 | `01d6512c730d274b6befc2490ff43f8f294d929bfbf47e1a66f83cdde7bf4aa5` |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | `43` | `1,402` | `9.18s` | `12s` (`exit 0`, 6,746 jobs) | `exit 0` · `31 / 31` 合格 | `52bf552223fbfe474c522bdb94cc2546c791646c21c5af65ccd7829d2eb6f343` |
| **合计（顺序冷编译）** | **`1,356`** | **`58,752`** | **`56.73s`** | **`96.65s`（含 4 次进程启动）** | **全部 `exit 0`** | `4 / 4` 模块均以 `module` 位于第 1 行、`--deps-json` `isModule: true` |

- **`24 + 3` 模式静态禁令守卫**：除 `Challenge.lean` 刻意保留的 7 处目标 `sorry` 外，全部 3 个证明与审计模块（`CaoAndErdos721Lower.lean`, `Solution.lean`, `VerifyAxioms.lean`）在原始全文与去注释代码上均 **`0 / 24` 命中**且额外守卫（`meta`, `set_option`, `env_extension`）均 **`0 / 3` 命中**。
- **Stage-2 独立全量审计**：`CaoAndErdos721Lower.lean` 全部 **`64 / 64`** 公开声明通过逐一 `#print axioms` 核验（`missing = 0`, `extra = 0`, `bad = 0`, `unexp = 0`）；`10 / 10` 定义/声明头与 `FormalConjectures/ErdosProblems/721.lean`（`6 / 6`）及 `FormalConjectures/GreensOpenProblems/14.lean`（`4 / 4`）逐字节一致；独立对抗非空洞烟雾测试（`AuditSmokeCao.lean`，`8 / 8` 定理，`14.14s`，`exit 0`）实例化 `cao_explicit`、`erdos_721.lower_bound`、`superpolynomial_lower` 与 `cao_W_explicit`，确认零空洞假设且严格排除 `sInf ∅ = 0` 退化。

---

## 3. 本地内核级 Palomar Comparator 校验输出（`44.85s`，`exit 0`）

针对 [`comparator.json`](comparator.json)（`theorem_names` 7 条，`definition_names` 0 条），直接在 Lean 4.36.0 内核加载 `Challenge.olean` 与 `Solution.olean` 并运行 `Lean.Kernel.isDefEq`、结构 AST 相等（`structEq`）及传递公理闭包检验：

```text
=== 1. Transitive Local Definitions (Type & Value Exact Match) ===
  [LOCAL_DEF] Erdos721.HasColorAP: levelEq=true typeStructEq=true typeDefEq=true valEq=true
  [LOCAL_DEF] Erdos721.Forces: levelEq=true typeStructEq=true typeDefEq=true valEq=true
  [LOCAL_DEF] Erdos721.HunterLowerBound: levelEq=true typeStructEq=true typeDefEq=true valEq=true
  [LOCAL_DEF] Erdos721.CaoLowerBound: levelEq=true typeStructEq=true typeDefEq=true valEq=true
  [LOCAL_DEF] Set.IsAPOfLengthWith: levelEq=true typeStructEq=true typeDefEq=true valEq=true
  [LOCAL_DEF] Set.IsAPOfLength: levelEq=true typeStructEq=true typeDefEq=true valEq=true
  [LOCAL_DEF] Green14.mixedMonoAPGuaranteeSet: levelEq=true typeStructEq=true typeDefEq=true valEq=true
  [LOCAL_DEF] Green14.W: levelEq=true typeStructEq=true typeDefEq=true valEq=true
=== 2. Target Theorems (theorem_names) ===
  [THEOREM]   Erdos721.erdos_721.lower_bound: levelEq=true structEq=true defEq=true axioms=[Quot.sound, Classical.choice, propext] ok=true
  [THEOREM]   Erdos721.cao_explicit: levelEq=true structEq=true defEq=true axioms=[Quot.sound, Classical.choice, propext] ok=true
  [THEOREM]   Erdos721.cao_quadratic_log_lower: levelEq=true structEq=true defEq=true axioms=[Quot.sound, Classical.choice, propext] ok=true
  [THEOREM]   Erdos721.cao_lower_bound: levelEq=true structEq=true defEq=true axioms=[Quot.sound, Classical.choice, propext] ok=true
  [THEOREM]   Erdos721.superpolynomial_lower: levelEq=true structEq=true defEq=true axioms=[Quot.sound, Classical.choice, propext] ok=true
  [THEOREM]   Erdos721.cao_W_explicit: levelEq=true structEq=true defEq=true axioms=[Quot.sound, Classical.choice, propext] ok=true
  [THEOREM]   Erdos721.cao_W_lower: levelEq=true structEq=true defEq=true axioms=[Quot.sound, Classical.choice, propext] ok=true
=== COMPARATOR_OVERALL_PASS=true ===
```

---

## 4. 原始 `#print axioms` 审计输出（[`VerifyAxioms.lean`](VerifyAxioms.lean)）

全部 7 条 Palomar 目标定理及关键支撑引理（共 `31 / 31` 声明；Stage-2 全量审计 `64 / 64` 公开声明）严格落于标准公理 **`[propext, Classical.choice, Quot.sound]`**：

```text
'Erdos721.erdos_721.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.erdos_721_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.cao_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.cao_quadratic_log_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.cao_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.superpolynomial_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.cao_W_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.cao_W_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.forces_of_mem_guaranteeSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.forces_W' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.dev' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.many' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.few' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.greedySlope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.slope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.floorVolume' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.shrink' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.rich' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.labels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.board' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.primeBoard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos721.Cao.realBound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
