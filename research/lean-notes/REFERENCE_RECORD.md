# 同一热浴下的 Hartree 轨道、真实回返与初态权重

[首轮 (5)–(7)](../rounds/ROUND1_CROSSING.md) 的四个中心平方在一条轨道上取值。现在已把[布朗位置场](BROWNIAN_FIELD.md)接到原物理坐标下的谐参考解。比较真实四次链时，轨道和初态律都发生变化。下列两个精确等式分别保留这两项。

取有限板，$M>0$，$\nu>0$，$g,\epsilon\ge0$，$3\epsilon<\nu^4$。写 $N=(n+1)M^2$，$c_i=(K_H^{-1})_{ii}$，$U=K_H^{1/2}$。两浴温度均为 1，摩擦沿用原端面定义。

## 同一样本上的参考方程

在能量坐标 $(Uq,p)$ 中记漂移为 $D$，端口输入为 $W$，令 $w(t)=W(t)-W(0)$。[forced_record](../../lean/SlabHeat3D/ForcedPropagator.lean) 对任意连续输入构造
$$
Y(t)=e^{tD}\left(Y(0)+\int_0^t e^{-rD}D w(r)\,dr\right)+w(t).
$$
对 $Y-w$ 求导即可验证积分方程。由[坐标变换](../../lean/SlabHeat3D/PhaseChart.lean)和 [reference_record、reference_unique](../../lean/SlabHeat3D/ReferenceRecord.lean)，解码得到每个有限正向时间窗上的唯一连续解 $R$。其位置漂移为 $p$，动量漂移为 $-K_H q-\Gamma p$，外加原 bathKick 的增量。这里没有对布朗路径求导。

[energy_input_sum](../../lean/SlabHeat3D/EquilibriumPorts.lean) 保留左右端口标签及 $\sqrt2$ 系数，连 $n=0$ 时的重合站点也分别计入。有限个端口在零时刻同时为零的事件有概率 1。[reference_projection_ae](../../lean/SlabHeat3D/ReferenceProjection.lean) 在这个共同事件上对所有时刻和站点给出原位置读数。其自由项用同一初态，端口项用同一条路径的历史。

## 物理初态和图积分

[标准正态的乘积密度](../../lean/SlabHeat3D/NormalDensity.lean)与 $q=U^{-1}y$ 的雅可比给出 [reference_density](../../lean/SlabHeat3D/ReferenceDensity.lean)
$$
d\mu_H=A_H e^{-E_H}dq\,dp,\qquad
A_H=\det(U)(\sqrt{2\pi})^{-2N},\qquad
E_H=(q^\top K_Hq+p^\top p)/2.
$$
初态独立于热浴。[reference_sample_map 和逆映射](../../lean/SlabHeat3D/ReferenceLaw.lean)在物理准备与高斯能量准备之间双向保测。reference_forward_law 给出所有非负时间位置读数的共同柱集律。它只需位置过程，本步未单独证明整个相空间的时间平稳性。

[reference_graph_integral](../../lean/SlabHeat3D/ReferenceGraph.lean) 把两条有序单形上的逐样本积分放在同一物理解上，证明可积并识别期望。reference_graph_difference 给出六项减去另外五项恰为 (7)，保留 $1/(2M^2)$ 与有符号端面和。reference_cross_vanishes 沿用原中窗条件，包括 $g=1$、$n\to\infty$、最终 $n\le AM$、$\epsilon^2n\to\ell>0$、$z=\alpha\epsilon^2$ 和固定 $0<\delta\le B$。只有这一个差在中窗趋零。

## 真实链的两项变化

1. 固定任意物理样本 $z$。取同初态、同端口输入的真实解 $X=$ microPath 和参考解 $R$。[线性受迫方程](../../lean/SlabHeat3D/LinearDuhamel.lean)与[真实漂移分解](../../lean/SlabHeat3D/CubicReturn.lean)给出 [native_return](../../lean/SlabHeat3D/NativeReturn.lean)。对 $t\ge0$ 以及每个站点 $i$，
$$
\binom{X_i^q(t)-R_i^q(t)}{X_i^p(t)-R_i^p(t)}
=\int_0^t\sum_j
\binom{R^{qp}_{ij}(t-r)}{R^{pp}_{ij}(t-r)}
[-\epsilon((X^q_j(r))^3-3c_jX^q_j(r))]\,dr .
$$
这里 $R^{qp},R^{pp}$ 表示确定性漂移的传播列。右侧使用真实位置且遍历全板，未截断迭代。

2. 设 $Z_\epsilon$ 为原四次 Hamiltonian 的相空间配分函数。[energy_gap](../../lean/SlabHeat3D/GibbsGap.lean) 用完整键能相消得到
$$
\rho(q)=\frac{\exp\bigl(\sum_i\epsilon(6c_iq_i^2-q_i^4)/4\bigr)}
{Z_\epsilon A_H}.
$$
[prep_sample_density、prep_transfer、prep_normalized](../../lean/SlabHeat3D/GibbsReweight.lean) 证明真实样本律为参考样本律乘初态权重 $\rho$，热浴不变。权重严格正且参考均值为 1。对任意实观测量 $F$，真实可积等价于 $\rho F$ 在参考律下可积，期望按同一权重换算。配方给出分子上界 $\exp(\sum_i9\epsilon c_i^2/4)$。该界和分母均含板尺寸，未推出尺寸一致的小误差。

## 代回原式时还缺什么

对可积的两种轨道观测，比较时须保留 $\mathbb E_H[\rho(F(X)-F(R))]$ 和 $\mathbb E_H[(\rho-1)F(R)]$。固定板上权重有界，拆分时仍需核对具体真实观测的可积性和穿越尺度上的消去。[固定端口历史下的两次初始动量变分](MOMENTUM_RESPONSE.md)已证明可积控制和分部，得到 (5)。[两次有序插入](ORDERED_INSERTION.md)已在真实图上证明上述两项各自可积，并将 (7) 接回原读数。其余配对、$pZ$、深层返回和这两项的带号合计仍须控制。不能把 (7) 另外加进 (2)。至⑥.6 的其余依赖和⑥.7 累计漂移保持开放。
