# M7：动理学平板 $G_\ell$ 的 Lean 计划

M7 的结论（论文 sec:kin 与 th:main、R27 (251)–(259)、(261)–(262)）：

1. $\mathcal G=G_\ell(0)$ 唯一确定：零宽变分问题 (256) 有唯一极小元，$G_\ell(0)=\min\mathcal D_0$；
2. $G_\ell(0)>0$；
3. $G_\ell$ 在 $\alpha=0$ 连续：$G_\ell(\alpha)\to G_\ell(0)$（$\alpha\downarrow0$），因而由 M6 得 $G^{\rm kin}_\ell(\alpha)\to G_\ell(0)$ 与 $\mathcal G=G_\ell(0)$；
4. 厚板：$K^2/(\ell K+2B_*)\le G_\ell(0)\le K/\ell$，故 $\ell G_\ell(0)\to K=\langle v,A_-^{-1}v\rangle\in(0,\infty)$。

从结论倒推，各步只用前面的步。坐标沿用 M6：$X\in[0,1)$，$x=\ell X$，$\mathfrak A=\mathrm{Re}\,A$ 作用在 $L^2(dX\,dk;\mathbb R)$ 的每个位置上。

## 步骤表

| 步 | 内容 | 原式 | 状态 |
|---|---|---|---|
| S1 | $A$ 有界、半正定、与法向反演对易；$\ker A=\mathrm{span}\{1,\Omega^{-1}\}$；$A\ge c(I-\Pi)$ | (251)–(253)，pr:gap | 已验证（M3）：[collision_null_eq](../../lean/SlabHeat3D/NullSpan.lean)、[collision_gap](../../lean/SlabHeat3D/NullSpan.lean)、[bare_collision_isPositive](../../lean/SlabHeat3D/CollisionPositive.lean)、[real_collision_pull](../../lean/SlabHeat3D/M6CollisionReal.lean) |
| S2 | 提升到 $L^2(dXdk)$：法向奇的 $f$ 满足 $\delta\lVert f\rVert^2\le\langle f,\mathfrak Af\rangle$（核全偶，奇函数在每个位置都与核正交） | (253)、(254) 前一句 | 已验证：[real_odd_gap](../../lean/SlabHeat3D/M7Gap.lean) |
| S3 | $B_0=A_-^{-1}$：$C_\alpha=\mathfrak A+\alpha+P_+$（$P_+$ 为偶部投影）对 $\alpha\ge0$ 一致强制；对奇 $b$，$C_\alpha^{-1}b=(\mathfrak A+\alpha)^{-1}b$（$\alpha>0$），$\mathfrak AC_0^{-1}b=b$ 且 $C_0^{-1}b$ 奇；$\alpha\mapsto C_\alpha^{-1}$ 在 $[0,\infty)$ 范数连续 | (256) 中 $B_\alpha$，$\alpha\ge0$ | 已验证：[zero_shift_isUnit](../../lean/SlabHeat3D/M7OddResolvent.lean)、[odd_resolvent_eq](../../lean/SlabHeat3D/M7OddResolvent.lean)、[odd_resolvent_inverts](../../lean/SlabHeat3D/M7OddResolvent.lean)、[odd_resolvent_close](../../lean/SlabHeat3D/M7OddResolvent.lean) |
| S4 | 单位置算子：$\mathfrak A(c\otimes g)=c\otimes(ag)$；$K=\langle v,A_-^{-1}v\rangle_{L^2(dk)}\in(0,\infty)$ | (254) | 已验证：[real_collision_lift](../../lean/SlabHeat3D/M7Cell.lean)、[odd_moment_unique](../../lean/SlabHeat3D/M7Cell.lean)、[odd_conductivity_pos](../../lean/SlabHeat3D/M7Cell.lean) |
| S5 | 图空间态的导数项为奇：$E$ 偶 $\Rightarrow vD$ 奇；零宽泛函 $\mathcal D_0$ 与 $G_\ell(0)=\inf\mathcal D_0$；对 $\alpha>0$，$\mathcal D_\alpha$ 可用 $C_\alpha^{-1}$ 改写 | (256)，$\alpha=0$ | 已验证：[GraphState.vgrad_odd](../../lean/SlabHeat3D/M7Parity.lean)、[zeroForm/zeroWidth](../../lean/SlabHeat3D/M7Zero.lean)、[zero_form_inverse](../../lean/SlabHeat3D/M7Zero.lean) |
| S6 | 连续性：$G_\ell(0)\le G_\ell(\alpha)+C\alpha$ 且 $\limsup G_\ell(\alpha)\le G_\ell(0)$；合 M6 得 $G^{\rm kin}_\ell(\alpha)\to G_\ell(0)$、$\mathcal G=G_\ell(0)$ | (259) 第二式，R27 §3 末 | 已验证：[zero_width_le_primal](../../lean/SlabHeat3D/M7Zero.lean)、[slab_width_continuous](../../lean/SlabHeat3D/M7Zero.lean)、[m7_kinetic_zero_width](../../lean/SlabHeat3D/M7Assembly.lean)、[m7_intercept_eq](../../lean/SlabHeat3D/M7Assembly.lean) |
| S7 | 面权界 $v^2\le Cw$（(255)），$B_*=\int(v\psi)^2/w<\infty$；上界 $\mathcal D_0(1/2-x/\ell)=K/\ell$；下界 $K^2\le(\ell K+2B_*)\mathcal D_0(E)$；正性 | (255)、(261) | 已验证：[velocity_sq_le_weight](../../lean/SlabHeat3D/M7Face.lean)、[face_dual](../../lean/SlabHeat3D/M7Face.lean)、[linear_zero_form](../../lean/SlabHeat3D/M7Thick.lean)、[zero_form_lower](../../lean/SlabHeat3D/M7Thick.lean)、[m7_r27_261](../../lean/SlabHeat3D/M7Thick.lean)、[zero_width_pos](../../lean/SlabHeat3D/M7Thick.lean) |
| S8 | $\ell G_\ell(0)\to K$ | (262) | 已验证：[m7_r27_262](../../lean/SlabHeat3D/M7Thick.lean) |
| S9 | 唯一性：$\lVert f\rVert^2\le C(\lVert vf\rVert^2+\langle f,\mathfrak Af\rangle)$，$\alpha\in[0,1]$ 上闭图空间的一致强制，唯一极小元 | (256) 的适定性，(253) 第二式 | 已验证：[slice_coercive](../../lean/SlabHeat3D/M7Coercive.lean)、[joint_coercive](../../lean/SlabHeat3D/M7Coercive.lean)、[vel_energy_trace](../../lean/SlabHeat3D/M7Coercive.lean)、[state_coercive](../../lean/SlabHeat3D/M7Coercive.lean)、[zero_block_lower](../../lean/SlabHeat3D/M7Unique.lean)、[m7_zero_unique_minimizer](../../lean/SlabHeat3D/M7Unique.lean) |

每完成一步即在本表改状态并推送到 `main`。

## 路线说明

- S3 不在奇子空间上另建 Hilbert 空间：$P_+=(1+\vartheta)/2$ 与 $\mathfrak A$ 对易，$\langle f,(\mathfrak A+P_+)f\rangle=\langle f_+,(\mathfrak A+1)f_+\rangle+\langle f_-,\mathfrak Af_-\rangle\ge\min(1,\delta)\lVert f\rVert^2$。在奇向量上它就是 $A_-^{-1}$。
- S6 只需奇部谱隙：$\mathcal D_\alpha(E)-\mathcal D_0(E)=\ell\alpha\lVert E\rVert^2-\ell\alpha\langle C_\alpha^{-1}G,C_0^{-1}G\rangle$，而近极小元的 $\lVert G\rVert^2\le(\lVert\mathfrak A\rVert+2)(c+1)/\ell$。
- S7 的下界照 R27 (261)：$K=\int v\psi(t_L-E_L)-\int_0^\ell\langle\psi,v\partial_xE\rangle+\int v\psi(E_R-t_R)$，三项分别对偶于左端面、导数、右端面，再用三项 Cauchy–Schwarz。
- S9 照论文：$\mathcal N$ 上乘 $v$ 单射（$v\neq0$ 几乎处处），有限维给 $\lVert n\rVert\le c\lVert vn\rVert$；与 (253) 合得每格 $\lVert g\rVert^2\le C(\lVert vg\rVert^2+\mathrm{Re}\langle g,Ag\rangle)$；左迹与 $vD$ 控制 $vE$。于是 $M_0$ 在闭图空间上强制，$\mathcal D_0$ 有唯一极小元，极小值即 $G_\ell(0)$。
