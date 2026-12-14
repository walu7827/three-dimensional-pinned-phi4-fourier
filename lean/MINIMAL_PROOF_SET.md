# 论文定理 2.1 的最小 Lean 证明集合

2026-12-13 用户确认，当前按本集合推进[三维论文](../papers/three_dimensional_fourier/main.tex)的定理 2.1 与推论 2.3。保留[完整路线图](PROOF_MAP.md)及其全部已证结果与待办。最小集合只涉及①②④⑤，③ 与⑥无需先行闭合。

## 终点陈述

对固定 $\ell>0$ 与 $0<\beta<1/11$，沿任意满足 $n\to\infty$、$c\le M/n\le C$、$n\varepsilon^2\to\ell$ 的序列，取 $t=ns$，$s\to\infty$ 且 $s\le\exp((\log n)^\beta)$，则浴热与全部截面的 $J_t$、$F_t$ 一致收敛到 $G_\ell$（论文式 (main)）；再有 $\ell G_\ell\to K=\langle v,A_-^{-1}v\rangle\in(0,\infty)$。Lean 中须对 `preparedLaw`、`microPath`、`recordQ` 和截面流陈述，归一化按 `PhysicalStatementChecks.lean` 现有写法。$G_\ell$ 以论文 (form)、(wall)、(primal) 的变分式定义。

## 当前优先项

M2 已验证，见下方 [M2 一节](#m2论文-42-已验证)。下一步按依赖表处理 M3、M4，即估计 4.1 的试探与残差估计；它们要交付的正是 M2 的 `PoissonApproximation` 接口。M6 的正宽识别另行证明，M5 已提供它调用的 (cross)。

## 依赖表（按论文证明顺序）

| 编号 | 论文位置 | 纸面来源 | Lean 状态 |
|---|---|---|---|
| M0 | 引理 3.1 有限记录恒等式 | R1 (1)、(5) | 已验证 `physical_net_heat_response`、`physical_heat_correlation_derivative` |
| M1 | 命题 3.2 任意截面储能 | 论文证明 | 已验证 `physical_uniform_plane_storage` |
| M2 | 第 4.2 节 (twoslot)、(record)、(budget) | 论文证明；需 $\mathcal K^*=\Theta\mathcal K\Theta$、(energy) 和多项式上的半群积分 | **已验证** [physical_two_slot_identity](SlabHeat3D/TwoSlotRecord.lean)、[physical_two_slot_record](SlabHeat3D/TwoSlotRecord.lean)、[physical_two_slot_budget](SlabHeat3D/TwoSlotRecord.lean)；(main) 的极限 [physical_observation_limit](SlabHeat3D/TwoSlotRecord.lean) 只以估计 4.1 接口 `PoissonApproximation` 为前提 |
| M3 | 估计 4.1：二次矩阵稳定性 (stable) | R38 (433)–(434)，R42 (542)–(561) | 进行中：引理 quad-form 两式已验证；le:decay、le:return-tail 及 $R_2$、$e^{tC_4}$ 已有；谱、纤维、返回正性、pr:gap 与组装未开始 |
| M4 | 估计 4.1：增长次数的弱估计与多项式构造 | R44 (615)–(635)，R46–R47 (685)–(717)，R56 (1022)–(1037)，R99 §1 (2460)–(2462) | 未开始，最重的一块 |
| M5 | ① 附录 A：穿板响应 (cross) | R1 (11)，R4 (26)–(27)，R6 (44)–(53)，R8–R13 (110)–(119)，R14 (128)，R17 (146)、(154)，R19 (167)，R20–R21，R22–R23 (194)–(210)，R24 (211)–(227)，R25 (228)–(233) | **已验证** [r25_233](SlabHeat3D/Crossing233.lean#L30)，含 [R24 (227)](SlabHeat3D/Return227Physical.lean#L61)、[R25 (232)](SlabHeat3D/Crossing232Limit.lean#L31)。原热响应的[展开检查](PhysicalStatementChecks.lean#L13810)涵盖论文式 (17)。 |
| M6 | ② 正宽识别 (bridge) 与 Laplace 变换 | R25 (234)–(235)，移动 $\alpha_n\to\alpha>0$ 与两端截断 | 未开始 |
| M7 | ⑤ 动理学平板：$G_\ell$ 唯一、正、在 $\alpha=0$ 连续；$\ell G_\ell\to K$ | R27 (251)–(259)、(261)–(262) | 只有 (208) 的对角损失正下界 |

M2 与 M6 只用到 M3–M5 的结论，可以先以 Lean `structure` 写成假设接口并完成组装，再逐项替换为证明。最后的组装定理不得带任何未证假设。

## 不在本集合、由完整集合 B 继续推进的部分

- ③ 有限板 NESS、可控性、唯一性与温差导数（R26、R50）。
- ⑥.1–⑥.6：R94 (2360)–(2361)、R98、R99 (2464)、R100 (2484)–(2502)。
- ⑥.7 累计漂移。
- 定理 2.2 中 $R_\infty$、$\Xi$ 的展开和三厚度公式（论文第 6 节，非定理 2.1 所需）。

## M5 与完整集合①共用的验证

M0、M1、M2、M5 已验证。M3、M4、M6、M7 仍待完成。M5 与①使用同一个定理，详细依赖见[六阶段对照](PROOF_MAP.md#本轮按六阶段核对)。

- R24 (227) 及 R25 的固定时间窗差已在原模型证明。前者保留任意正参数，后者取 $\alpha=1$，用同一个上端和任意内点下端识别连续极限。原始温差导数、面积和观测时间见 [PhysicalStatementChecks.lean](PhysicalStatementChecks.lean)。
- [论文附录 A 最后一节](../papers/three_dimensional_fourier/sections/crossing.tex#L336) 对应的谐板恒等式、两个归一体积迹和自由输运边界等式已完成。由 (232) 与带权差推出 (233)，预定出射热平均在每个正时间紧区间上都是同一极限。
- 这完成命题 4.2 的第一部分。第二部分的移动正宽识别属于 M6。论文定理 2.1 和推论 2.3 仍有 M3、M4、M6、M7 待证。

## M3，论文附录 B（二次矩阵稳定性），进行中

(stable) $\lVert K_e^{-1}\rVert+\lVert K_e^{-1}B\rVert\le C_\ell$ 在 technical.tex 中以反证证明：设单位向量 $u$ 使 $K_e^*u=o(1)$，依次用下表各输入推出全部质量趋零，矛盾；最后由有限维得到逆界，再用能量式得第二项。下表按论文调用顺序列出每个输入的 Lean 状态。

| 输入 | 论文位置 | Lean 状态 |
|---|---|---|
| le:quad-form 第一式 $\langle u,Tv\rangle=\mu[\partial_qu\cdot\partial_pv-\partial_pu\cdot\partial_qv+\partial u\cdot\partial v]$ | stability.tex | **已验证** [physical_quad_form](SlabHeat3D/QuadForm.lean)，对全部光滑温和检验函数成立，二次多项式为特例 |
| le:quad-form 第二式：二次检验时右端只依赖协方差 | stability.tex | **已验证** [physical_quad_form_moments](SlabHeat3D/QuadForm.lean)：对 $u=x^TAx$、$v=x^TBx$，配对等于二阶矩矩阵的显式函数 `quadMomentForm A B m`，故任何二阶矩相同的律（含刚度 $H$ 的零均值 Gaussian）给出同一型 |
| $O_2,O_4$、$R_2$（$\Pi_4\mathcal KO_2=-n\varepsilon O_4R_2$）、$e^{tC_4}$、$D_n$ 的配对恒等式 | technical.tex | 已有：`energyR2`、`fourthHarmonicFlow`、`fourthTensorPair`，见 [HARTREE_TENSOR_RETURN.md](HARTREE_TENSOR_RETURN.md)；尚未组装成矩阵 $K_e$ 本身 |
| le:decay（$\max|H_{ij}(t)|\le C(1+t)^{-7/6}$） | propagator.tex | 已有 `slab_position_decay`、`slab_covariance_decay` |
| le:return-tail（$O(H^{-1/6})$ 尾） | stability.tex | 已有 `slab_return_tail`：在 $[T,b]\subset[0,Bn]$ 上对四阶返回配对给出 $C\lVert X\rVert\lVert Y\rVert(1+T)^{-1/6}$，配对对称，故伴随同样成立 |
| le:st-symbol、le:st-spec（真实刚度 $H_{\rm ex}$ 的谱描述） | stability.tex，依赖 gibbs.tex le:cumulant | 未开始。le:cumulant 的独立分组部分已有 `IndependentCumulant`，衰减界与导数式未核对 |
| le:gap-face（$\lVert K_0^{-1}E\rVert\le CN$，$\lVert B_0K_0^{-1}E\rVert\le C\sqrt N$） | stability.tex | 未开始；在 le:st-spec 的结论下是有限维估计 |
| le:fibre、le:inner-band | stability.tex，依赖 dressed.tex le:face-band、le:bulk-symbol | 未开始 |
| le:return-positive（$\liminf\Re\langle u,D_n^*u\rangle\ge0$ 及等号情形） | stability.tex，依赖 le:lambda、pr:gap | 未开始 |
| pr:gap（碰撞型的零空间为 $\mathrm{span}\{1,\Omega^{-1}\}$，补空间有正下界） | collision.tex | 未开始。所引无穷格点色散估计在常振幅下已有 `scalar_decay`；论文所需的光滑振幅版本、无奇异部分、$\mathcal A=m+$紧算子及零空间刻画均未形式化 |
| 反证组装与有限维逆界 | technical.tex | 未开始 |

**纸面需注意之处。** pr:gap 的证明引用外部估计（Cuenin–Ikromov），形式化时须自行证明光滑振幅版本；其“$f^\sharp$ 有光滑代表元”和“紧扰动给出谱隙”两步在论文中只有概述。(stable) 的反证在 $n\to\infty$ 的子列上进行，各引理中的 $o(1)$ 须按同一子列和固定 $H$、$\eta$、$\theta_*$ 的取极限次序陈述。

## 进度报告

每轮按 M0–M7 报告：本轮哪一行、哪条原式发生变化，其余标明未变。提交数和引理数不算进度。完成后更新论文[形式化一节](../papers/three_dimensional_fourier/sections/formal.tex)的状态表。

## M2，论文 §4.2，已验证

[TwoSlotRecord.lean](SlabHeat3D/TwoSlotRecord.lean) 在原有限板上按论文证明顺序给出以下结果。$\mathcal K=-nL$ 只作用在光滑、温和增长的试探 $p$ 上；$z=B-\mathcal Kp$ 即 `transitTrialResidual`；$\langle a,U_rf\rangle$ 是真实平衡轨道的两时配对 `transitPair`，$U_r=P_{nr}$；$\Theta$ 是 `thetaReverse`。

| 论文 | Lean | 内容 |
|---|---|---|
| (twoslot) | `physical_two_slot_identity` | $V_{ns}-g=s^{-1}\langle\Theta p,(I-U_s)p\rangle+\langle\Theta z,\bar U_sp\rangle-\langle\Theta p,(I-\bar U_s)z\rangle-\langle\Theta z,\mathcal T_sz\rangle$，四项带符号精确成立 |
| (record) 第一式 | `physical_two_slot_record` | $\lvert V_{ns}-g\rvert\le2\lVert p\rVert^2/s+3\lVert p\rVert\lVert z\rVert+s\lVert z\rVert^2/2$ |
| (record) 第二式 | `two_slot_record_scale` | 代入 $\lVert p\rVert\le C$、$\lVert z\rVert\le C\delta$，得 $3C^2(s^{-1}+\delta+s\delta^2)$ |
| (budget) | `physical_two_slot_budget` | 对任意 $1\le a\le s\le b$、浴热及每个截面，$\lvert J-\mathcal G\rvert+\lvert F-\mathcal G\rvert\le(K+6C^2)(a^{-1/2}+\delta+b\delta^2)+2\lvert g-\mathcal G\rvert$，$K$ 为 M1 的储能常数，与 $n,M$ 及 $\varepsilon\in[0,1]$ 无关 |
| $\beta<1/11\Rightarrow\delta_n^2e^{(\log n)^\beta}\to0$ | `cut_window_vanishes` | 按 (cut) 的 $k$ 与 $\delta_n=e^{-bk}$ |
| (main) 的观测极限 | `physical_observation_limit` | 沿 $n\to\infty$，在 $\mathrm{lo}_k\le s\le e^{(\log n)^\beta}$（$\mathrm{lo}_k\to\infty$）上一致收敛到 $\mathcal G$ |

$\mathcal K^*=\Theta\mathcal K\Theta$ 通过两条已验证的配对恒等式使用：真实平稳轨道的端点反演 `physical_micro_pair_reversal`，给出 $\langle\Theta a,U_rf\rangle=\langle\Theta f,U_ra\rangle$；以及多项式上的积分生成元公式 `physical_micro_pair_dynkin`，即 $\int_0^rU_u\mathcal Kp\,du=(I-U_r)p$。这样第二次代入 $B=\mathcal K^*\Theta p+\Theta z$ 时，生成元只作用于试探 $p$，与论文"只把生成元作用于多项式和积分半群轨道"一致。不使用 $\mathcal K$ 的全定义域或其逆。依赖表列出的 (energy) 第二式 $\langle f,\mathcal Kf\rangle=\lVert Xf\rVert^2$ 在 §4.2 的论证中没有被调用，它是 M3/M4 估计 $\lVert Xp\rVert$ 时的输入。$\lVert U_r\rVert\le1$ 由平稳性和 Cauchy–Schwarz 给出（`transit_pair_bound`）。

**唯一前提接口。** `PoissonApproximation` 只含 §4.2 实际使用的估计 4.1 内容：对充分大的 $k$，光滑温和试探 $p_k$ 满足 $\lVert p_k\rVert\le C$、$\lVert B-\mathcal Kp_k\rVert\le C\delta_{n_k}$，且 $g_k=1/2-\langle B,p_k\rangle\to\mathcal G$。式 (p) 的 $\lVert Xp\rVert$ 界和 $\Pi_2z=0$ 在 §4.2 中不用，留给 M3/M4。$\mathcal G$ 与 $G_\ell$ 的识别属于 M6、M7。接口以结构体参数出现，不是公理。

与原有[单槽界](FINITE_SLAB_RECORD.md) $\lVert p\rVert/\sqrt s+\tfrac23\sqrt s\lVert z\rVert$ 相比，论文的双槽界对 $z$ 是二次的；两者都保留。
