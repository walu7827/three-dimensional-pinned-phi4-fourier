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
| M3 | 估计 4.1：二次矩阵稳定性 (stable) | R38 (433)–(434)，R42 (542)–(561) | 进行中：$K_e$、对称扇区、$B\in V_2$ 与 (stable) 的确切陈述 `StableEstimate` 已定义；quad-form、有限维逆界、$O_2$ 的 Gibbs Gram 比较、le:st-spec 在约化层面（函数演算约化、正弦核、Neumann、两端方程、频率计数与角度估计、单位本征向量与振幅界）、gap-face 两部分（间距与块范数）已验证；Gibbs 估计、le:decay、le:return-tail、穿板输入上的 dressed 引理及 pr:gap 的部分零件已有；le:st-symbol 长柱比较（含 $N_3$ 与四次系数导数）、无穷柱、板逆与 $N_3H$ 的柱比较及其柱极限已验证，其余步骤（$f_k$ 的解析性、$H$ 与 $N_3H$ 的 $\varepsilon$ 依赖即 $V=V^{(0)}+O_{\rm end}(\varepsilon)$、$V$ 的零阶项识别）、le:st-spec 回到 $H$ 的一步、le:fibre、le:return-positive、le:inner-band、pr:gap 主体和反证组装未做 |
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
| le:quad-form 两式 | stability.tex | **已验证** [physical_quad_form、physical_quad_form_moments](SlabHeat3D/QuadForm.lean) |
| 有限维给出逆界（反证的最后一句） | technical.tex | **已验证** [stable_inverse_of_noApproximateNull](SlabHeat3D/StableInverse.lean)：若伴随列不存在单位近零向量子列，则充分大 $n$ 时可逆且逆范数一致有界 |
| le:gap-face 第一式 $|\sqrt{\lambda_j}-\sqrt{\lambda_l}|\ge ctm/N^2$、$m\ge t$ | stability.tex | **已验证** [gap_face_sqrt_spacing、gap_face_m_ge_t](SlabHeat3D/GapFaceSpacing.lean)，以 le:st-spec 的结论（角度间距、$h'$ 下界、本征值紧区间）为输入 |
| le:gap-face 块范数 $\lVert K_0^{-1}E\rVert\le CN$、$\lVert B_0K_0^{-1}E\rVert\le C\sqrt N$ | stability.tex | **已验证** [gap_face_blocks](SlabHeat3D/GapFaceBlock.lean)：四维块上 $\lVert K_0X\rVert\ge|\omega_j-\omega_l|\lVert X\rVert$（`liouBlock_lower`），在 $E$ 上 $t\ge1$、$m\ge\theta_*N/\pi$，面动量导数按差分腿 Cauchy–Schwarz 并用 $\sum_{t\ge1}t^{-2}\le2$。以 le:st-spec 的角度上界、面振幅 $\sum_c\varphi_{cj}^2\le A^2/N$ 和 gap-face 第一式为输入，以先验形式 $\lVert Y\rVert\le CN\lVert K_0Y\rVert$、$\lVert B_0Y\rVert\le C\sqrt N\lVert K_0Y\rVert$（$Y\in\operatorname{ran}E$）陈述；多项式空间到块表示的识别（精确刚度本征基）留给组装 |
| le:gibbs-mom、le:gibbs-cov | gibbs.tex | 已有 `static_position_even_moment`、`static_gradient_covariance` |
| le:cumulant | gibbs.tex | 衰减 `static_rank_decay`、导数 `hartree_cumulant_variations` 已有；逐点的 $|\kappa_1-\kappa_0|$ 推论只有求和形式 |
| le:Delta、le:graded、le:cross-slot | gibbs.tex、propagator.tex | 算子范数 $\lVert\Delta\rVert\le C\varepsilon^2$（`star_norm194`）、Gram 展开 `orthogonal_two_leg_expansion`、`full_grade_comparison` 已有；在二阶对 $K_e$ 所用的 $O_2$ 的特化 $|\langle O_2C,O_2C'\rangle_\mu-2\langle C,C'\rangle|\le2\varepsilon r\lVert C\rVert\lVert C'\rVert$ 已验证（[GramO2.lean](SlabHeat3D/GramO2.lean) `o2_gram`）；$\Delta$ 的逐元指数衰减未有 |
| $O_2,O_4$、$R_2$、$e^{tC_4}$、$D_n$ | technical.tex | 已有 `physicalO2`、`energyR2`、`fourthHarmonicFlow`、`physicalFourthReturn`（Hartree 根 $U$） |
| le:decay、le:return-tail | propagator.tex、stability.tex | 已有 `slab_position_decay`、`slab_return_tail` |
| le:face-band、le:bulk-symbol、le:offdiag-leg | dressed.tex | 已有 `r23_204`、`r23_205`、`r23_207`，但只对穿板输入 $V_l$；le:fibre 需要对任意满足 $\lVert C_2u\rVert=o(1)$ 的二次 $u$ |
| le:lambda | dressed.tex | 已有 `loss_both208`、`r23_208`、`diagonal_loss208`、`minimum_loss208`；半群界未有 |
| eq:form 与 pr:gap | collision.tex | 已有算子 `bareCollisionOperator`、有界 `bare_form_bound`、对称、法向反射对易 `axis_wave_collision`、无奇异部分 `regular_resonance_coarea`、对角乘子正下界；半正定、$\mathcal A=m+$紧、零空间 $\mathrm{span}\{1,\Omega^{-1}\}$、补空间谱隙未有 |
| 无穷格点色散估计 | collision.tex | 常振幅 `scalar_decay`，带状解析振幅 `remove_periodic_amplitude`；一般光滑振幅未有 |
| le:st-symbol、le:st-spec | stability.tex | le:st-symbol 部分：$H=K+\varepsilon N_3H$ 与 $\Sigma$ 正定（`exact_stiffness_ward`、`gibbs_cov_pos`，[StSymbolWard.lean](SlabHeat3D/StSymbolWard.lean)）、$\Sigma$ 与 $N_3$ 逐元指数衰减（`gibbs_cov_decay`、`gibbsN3_decay`）、$H$ 在加权行和范数下有界且 $H-K=O(\varepsilon)$（`exact_stiffness_banded`，[StSymbolInverse.lean](SlabHeat3D/StSymbolInverse.lean)）、板是柱卷积的半格点反射周期化：$R=f(P)$ 当 $f(-2\cos\theta)$ 为卷积符号，且 $R$ 与柱卷积限制之差满足端界（`reflMat_eigen`、`path_cos_eigen`、`reflMat_end`，[ReflectedConvolution.lean](SlabHeat3D/ReflectedConvolution.lean)）**已验证**；谐振部分：横向模分解（自由法向 Laplace $=2I+P$、横向特征正交、$K^{-1}$ 单点方差 $=M^{-2}\sum_k(a_kI+P)^{-1}$，`harmonic_site_modes`，[TransverseModes.lean](SlabHeat3D/TransverseModes.lean)）、每模板逆是柱核 $G_a(m)=r^{|m|}/(r^{-1}-r)$ 的反射周期化且镜像非负、首层增益 $\ge1/a^2$（`slab_inverse`、`slab_inverse_diag`，[HarmonicColumn.lean](SlabHeat3D/HarmonicColumn.lean)）、由此 $V^{(0)}$ 非负、端界、$V^{(0)}_{00}\ge3/121$（`endPotential0_nonneg`、`endPotential0_end`、`endPotential0_first`，[StSymbolV0.lean](SlabHeat3D/StSymbolV0.lean)；按 `StableEstimate` 取 $\nu=g=1$，$a_k=3+\tau_k\in[3,11]$，无穷柱单点方差取模平均 $M^{-2}\sum_kG_{a_k}(0)$）**已验证**；Gibbs 测度在横向平移下不变，故 $\Sigma$、$N_3$、$H$ 与横向平移交换，$H$ 按横向模分块且每块是 $\Sigma$ 对应块的逆（`gibbs_transl`、`exactStiffness_transl`、`block_action`、`modeBlock_mul`、`stiffness_block_inverse`，[TransverseInvariance.lean](SlabHeat3D/TransverseInvariance.lean)）**已验证**；长柱比较的两点部分：在可变法向键强度模型（[Bonded/](SlabHeat3D/Bonded/)，原 Gibbs 与梯度协方差理论逐字照搬，`Bonded.static_gradient_covariance`、`Bonded.static_rank_decay`）中把板外两组键从 1 连续降到 0，导数是插入切断键能量的协方差（`cut_observable_deriv`，[CutInterpolation.lean](SlabHeat3D/Bonded/CutInterpolation.lean)），四点连通函数按三种两组分割取最优、付出 $e^{-a(d(i,j)+d(i,\text{切键}))/3}$（`four_connected_bound`，[CutCovariance.lean](SlabHeat3D/Bonded/CutCovariance.lean)），对切键与横向求和得端局部导数界并对强度积分（`cut_cov_bound`、`cut_comparison`，[CutDerivative.lean](SlabHeat3D/Bonded/CutDerivative.lean)），强度零时柱测度分解为板与其余部分之积、板边缘恰为原板 Gibbs 测度，强度一时为原长柱（`cut_zero_slab`、`cut_one_law`），合起来 $|\Sigma^{\rm col}_{\iota i,\iota j}-\Sigma^{\rm slab}_{ij}|\le Ce^{-a\,d(i,j)/3}e^{-a\min(i,N-i)/6}$，对柱长、板位置、周期一致（`slab_column_two_point`，[CutFactor.lean](SlabHeat3D/Bonded/CutFactor.lean)）**已验证**；该比较对 $N_3$ 同样成立（`slab_column_two_point` 取一般奇数次幂 $\mu[q_i^pq_j]$，$p=1$ 为 $\Sigma$，$p=3$ 为 $N_3$）**已验证**；对四次系数的导数：$\partial_\varepsilon\mu_\varepsilon(f)=-\mathrm{Cov}_\varepsilon(f,\sum q^4/4)$（`quart_observable_deriv`，[QuarticDeriv.lean](SlabHeat3D/Bonded/QuarticDeriv.lean)），混合导数是三组连通函数 $U(q_i^pq_j,\sum q^4/4,E_S)$，对四点 $i,j,z,\{x,y\}$ 的所有二分取最宽者、奇数组均值为零，付出 $e^{-a(d(i,j)+d(i,x)+d(i,z))/12}$（`ursell_decay`，[CutUrsell.lean](SlabHeat3D/Bonded/CutUrsell.lean)），对插入与切键求和并对强度积分，得板减柱矩 $\mu[q_i^pq_j]$ 的 $\varepsilon$ 导数满足端界 $\le Ce^{-a\,d(i,j)/12}e^{-a\min(i,N-i)/24}$，对 $0\le\varepsilon\le1$、柱长、板位置与周期一致（`slab_column_quartic_deriv`，[CutMixed.lean](SlabHeat3D/Bonded/CutMixed.lean)）**已验证**；无穷柱：中心化长柱的矩 $\mu[q_i^pq_j]$ 构成 Cauchy 列（以短柱为板代入上式），极限 `colLim` 与任意有限板满足同一端界（`slab_column_limit`），在法向平移与法向镜像下不变（`colLim_shift`；`colLim_mirror`，由 Gibbs 测度的法向镜像不变性 `gibbs_mirror`），且板减无穷柱之差从 $0$ 到 $\varepsilon$ 的变化至多为 $\varepsilon$ 乘端界（`slab_column_limit_lip`）**已验证** [ColumnLimit.lean](SlabHeat3D/Bonded/ColumnLimit.lean)；板逆与限制后的长柱逆之差满足端界：$E=R\Sigma_N-1$ 由 $H_n\Sigma_n=1$ 拆成端差与越过端点再返回的卷积（`excess_eq`），$|E_{ik}|\le Ce^{-a(d(i,k)+\mathrm{depth}\,i)/6}$（`excess_bound`），$R-H_N=EH_N$ 给出 $|(H_N)_{ik}-(H_n)_{\iota i,\iota k}|\le Ce^{-a\,d(i,k)/12}e^{-a\,\mathrm{depth}\,i/6}$，对柱长、板位置、周期与小 $\varepsilon$ 一致（`slab_column_inverse`）**已验证** [InverseCompare.lean](SlabHeat3D/Bonded/InverseCompare.lean)；$N_3H$ 同样：$(N_3H)_N-(N_3H)_n\circ\iota$ 拆成 $N_3$ 端差、逆端差与越端卷积，满足 $\le Ce^{-a\,d(i,k)/24}e^{-a\,\mathrm{depth}\,i/6}$（`slab_column_n3stiff`，[ProductCompare.lean](SlabHeat3D/Bonded/ProductCompare.lean)）**已验证**；据此对任意满足板—柱端界的矩阵族，中心化长柱构成 Cauchy 列，极限与每个板端近且法向平移不变（`fam_slab_limit`、`famLim_shift`），给出柱上的 $H$ 与 $N_3H$（`column_stiffness`、`column_n3stiff`，[ColumnFamily.lean](SlabHeat3D/Bonded/ColumnFamily.lean)）**已验证**；有限柱上 $\Sigma,N_3,H,N_3H$ 法向镜像不变，故柱上 $N_3H$ 镜像不变，与平移不变合起来法向核 $\kappa(m;a,b)$ 为偶函数（`column_n3stiff_mirror`、`column_n3stiff_kernel`，[ColumnSymmetry.lean](SlabHeat3D/Bonded/ColumnSymmetry.lean)）**已验证**；余弦向量 $u_k$ 是 $P$ 的本征基、$P$ 的谱恰为 $\{-2\cos\theta_k\}$（`path_spectrum`），故反射周期化等于函数演算 $\mathrm{cfc}\,f\,P$，只要 $f(-2\cos\theta_k)=F(\theta_k)$（`reflMat_cfc`，[SymbolCalculus.lean](SlabHeat3D/SymbolCalculus.lean)）**已验证**；Gibbs 测度在横向反演 $(l,x)\mapsto(l,-x)$ 下不变（`gibbs_inv`），故 $\Sigma,N_3,H,N_3H$ 的横向模块都是实矩阵（`modeBlock_real`），$K$ 的模块是 `modeMat`（`modeBlock_hartree`），Ward 恒等式逐模成为 $H_k=\mathrm{modeMat}_k+\varepsilon(N_3H)_k$（`stiffness_realBlock`，[ModeReal.lean](SlabHeat3D/Bonded/ModeReal.lean)）**已验证**；每个实横向模上柱 $N_3H$ 的法向核 $c_k(m)=\mathrm{Re}\sum_b\kappa(m;0,b)w_k(b)$ 与板无关、偶、$|c_k(m)|\le Ce^{-a|m|/48}$（`modeKernel_even`、`modeKernel_decay`），板 $N_3H$ 的实模块与 $c_k(l-j)$ 之差、$c_k(l-j)$ 与反射周期化之差都满足端界，故 $(N_3H)_k=f_k(P)+V_k$、$f_k(x)=F_k(\arccos(-x/2))$、$|V_k(l,j)|\le C(e^{-s(l+j)}+e^{-s(2n-l-j)})$，$s=a/96$，即 $H_k=\mathrm{modeMat}_k+\varepsilon f_k(P)+\varepsilon V_k$，对板、周期、模与小 $\varepsilon$ 一致（`stiffness_mode_symbol`，[ModeSymbol.lean](SlabHeat3D/Bonded/ModeSymbol.lean)）**已验证**；$f_k$ 的连续性与复邻域上的解析有界性、以及 $H=h(P)+\varepsilon V$ 中 $V$ 的零阶项等于上述 $V^{(0)}$（零四次系数的 Gauss 配对）未做；le:st-spec 的正弦核约化（$y=u+\varepsilon D_\theta y$ 满足 $y_{i+1}-2\cos\theta\,y_i+y_{i-1}=\varepsilon(Wy)_i$，加两端条件即 $(P-x)y=-\varepsilon Wy$）**已验证** [sine_reduction](SlabHeat3D/SpecRecursion.lean)；$D_\theta$ 在最大范数下与 $N,\theta$ 无关地有界（含两外点行，`duhamelRow_sum_le`），Neumann 级数解 $y=u+\varepsilon D_\theta y$ 且 $\lVert y-u\rVert_\infty\le\frac{|\varepsilon|K}{1-|\varepsilon|K}\lVert u\rVert_\infty$（`duhamel_neumann`、`duhamel_solution_reduction`）**已验证** [SpecNeumann.lean](SlabHeat3D/SpecNeumann.lean)；函数演算约化 $Hy=h(x)y\iff(P-x)y=-\varepsilon G_x(P)^{-1}Vy$（$G_x$ 在 $P$ 的谱上非零时）**已验证** [functional_reduction](SlabHeat3D/SpecCalculus.lean)；$G_x=1+O(\varepsilon)$ 与 $W_\theta$ 的端界（需 le:st-symbol）；端方程：左端相位 $\varphi=\arctan\frac{\varepsilon b_c}{2\sin(\theta/2)-\varepsilon b_s}$ 给出 $y_{-1}=y_0$（`left_end_equation`），镜像奇偶性给出右端（`fullSolve_mirror`、`right_end_equation`），合起来 $N\theta-2\varphi=j\pi$ 的频率给出约化本征方程的解（`quantized_eigenvector`）**已验证** [SpecEnds.lean](SlabHeat3D/SpecEnds.lean)、[SpecMirror.lean](SlabHeat3D/SpecMirror.lean)；$b_c,b_s$ 在加权范数 $\max|y_i|/(1+i)$ 下有界且对 $\theta$ Lipschitz，$b_s(0)=0$、$b_c(\pi)=0$、$|b_c(0)-\sum W^L(0)|\le4\varepsilon K^2$（`endB_angle`、`endB_cos_zero`）**已验证** [SpecWeighted.lean](SlabHeat3D/SpecWeighted.lean)、[SpecAngle.lean](SlabHeat3D/SpecAngle.lean)；相位 $\varphi$ 的 Lipschitz 界（低端 $C/\varepsilon$、其余 $O(\varepsilon)$）、$N\theta-2\varphi$ 斜率在 $[N/2,3N/2]$、每个 $0\le j<N$ 恰一个频率、$\theta_j\asymp(j+1)/N$、$\pi-\theta_j\asymp(N-j)/N$、间距 $\asymp|j-l|/N$（`st_spec_frequencies`、`root_spacing`）**已验证** [SpecCount.lean](SlabHeat3D/SpecCount.lean)；输入平方范数 $N/2+\sin2\varphi/(2\sin\theta)$、$|\sin2\varphi|\le C\sin\theta/\varepsilon$、单位本征向量 $|\psi_j(i)|\le C(1+\min(i,n-i))d_j/\sqrt N$（`st_spec_vector`）**已验证** [SpecAmp.lean](SlabHeat3D/SpecAmp.lean)。以上以 $W^L$ 的端界、$\theta$-Lipschitz 与 $\sum W^L(0)\ge2c_0$ 为输入，这三条来自 le:st-symbol 与 $G_x(P)^{-1}$ 的估计，未做；回到 $H$ 层面（本征值 $h(-2\cos\theta_j)$ 互异、$N$ 个解穷尽维数）未做 |
| le:fibre、le:return-positive、le:inner-band | stability.tex | 未开始 |
| $K_e$、$\Pi_2$、对称扇区的定义与 (stable) 的陈述 | technical.tex | **已定义** [EffectiveMatrix.lean](SlabHeat3D/EffectiveMatrix.lean)：扇区 `InSector`（横向平移、坐标反射不变，法向镜像变号）；`quadSpace` 为扇区内 $O_2$ 的像（$O_2$ 在对称系数上单射，`o2Lin_injective_on`）；`effectiveMatrix` $=P_{\Pi_2}(\mathcal KO_2+n\varepsilon^2O_2D_n)O_2^{-1}$；热源 $B=O_2C_B$ 在扇区内（`physicalO2_source`、`transitSource_inSector`）；目标命题 `StableEstimate ℓ` |
| 反证组装 | technical.tex | 未开始 |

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
