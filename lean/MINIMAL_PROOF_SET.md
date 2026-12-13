# 论文定理 2.1 的最小 Lean 证明集合

2026-12-13 用户确认：Lean 的终点改为[三维论文](../papers/three_dimensional_fourier/main.tex)的定理 2.1 与推论 2.3，只含六阶段的 ①②④⑤。③ 有限板 NESS 与 ⑥.1–⑥.7 不在本集合内，但它们所在的完整集合（[PROOF_MAP.md](PROOF_MAP.md)，终点 R100 (2502)）作为并行的 B 线继续推进，不降级。纸面附件 `Slab_Technical_Derivations.zip` 与武器库不改动。

## 终点陈述

对固定 $\ell>0$ 与 $0<\beta<1/11$，沿任意满足 $n\to\infty$、$c\le M/n\le C$、$n\varepsilon^2\to\ell$ 的序列，取 $t=ns$，$s\to\infty$ 且 $s\le\exp((\log n)^\beta)$，则浴热与全部截面的 $J_t$、$F_t$ 一致收敛到 $G_\ell$（论文式 (main)）；再有 $\ell G_\ell\to K=\langle v,A_-^{-1}v\rangle\in(0,\infty)$。Lean 中须对 `preparedLaw`、`microPath`、`recordQ` 和截面流陈述，归一化按 `PhysicalStatementChecks.lean` 现有写法。$G_\ell$ 以论文 (form)、(wall)、(primal) 的变分式定义。

## 依赖表（按论文证明顺序）

| 编号 | 论文位置 | 纸面来源 | Lean 状态 |
|---|---|---|---|
| M0 | 引理 3.1 有限记录恒等式 | R1 (1)、(5) | 已验证 `physical_net_heat_response`、`physical_heat_correlation_derivative` |
| M1 | 命题 3.2 任意截面储能 | 论文证明 | 已验证 `physical_uniform_plane_storage` |
| M2 | 第 4.2 节 (twoslot)、(record)、(budget) | 论文证明；需 $\mathcal K^*=\Theta\mathcal K\Theta$、(energy) 和多项式上的半群积分 | 未开始。纯泛函分析，建议优先，较短 |
| M3 | 估计 4.1：二次矩阵稳定性 (stable) | R38 (433)–(434)，R42 (542)–(561) | 未开始 |
| M4 | 估计 4.1：增长次数的弱估计与多项式构造 | R44 (615)–(635)，R46–R47 (685)–(717)，R56 (1022)–(1037)，R99 §1 (2460)–(2462) | 未开始，最重的一块 |
| M5 | ① 附录 A：穿板响应 (cross) | R1 (11)，R4 (26)–(27)，R6 (44)–(53)，R8–R13 (110)–(119)，R14 (128)，R17 (146)、(154)，R19 (167)，R20–R21，R22–R23 (194)–(210)，R24 (211)–(227)，R25 (228)–(233) | 部分已验证：(206)–(210)、(208)、固定频率 (211)/(226)。下一步 R24 §8 频率积分到 (227) |
| M6 | ② 正宽识别 (bridge) 与 Laplace 变换 | R25 (234)–(235)，移动 $\alpha_n\to\alpha>0$ 与两端截断 | 未开始 |
| M7 | ⑤ 动理学平板：$G_\ell$ 唯一、正、在 $\alpha=0$ 连续；$\ell G_\ell\to K$ | R27 (251)–(259)、(261)–(262) | 只有 (208) 的对角损失正下界 |

M2 与 M6 只用到 M3–M5 的结论，可以先以 Lean `structure` 写成假设接口并完成组装，再逐项替换为证明。最后的组装定理不得带任何未证假设。

## 不在本集合、由完整集合 B 继续推进的部分

- ③ 有限板 NESS、可控性、唯一性与温差导数（R26、R50）。
- ⑥.1–⑥.6：R94 (2360)–(2361)、R98、R99 (2464)、R100 (2484)–(2502)。
- ⑥.7 累计漂移。
- 定理 2.2 中 $R_\infty$、$\Xi$ 的展开和三厚度公式（论文第 6 节，非定理 2.1 所需）。

## 进度报告

每轮按 M0–M7 报告：本轮哪一行、哪条原式发生变化，其余标明未变。提交数和引理数不算进度。完成后更新论文[形式化一节](../papers/three_dimensional_fourier/sections/formal.tex)的状态表。
