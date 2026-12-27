# 式 (26) 归约到常振幅、单符号、有界速度的积分

[第四轮式 (35)](../rounds/ROUND4_REFLECTED_PROPAGATION.md)原来要同时处理依赖板厚的振幅、两种时间符号、全部整数频率和随尺寸变化的质量。[上一步](TRANSVERSE_IMAGES.md)已经得到固定有限个三维积分。这一步把前三项简化，并把质量限制在可以预先任意缩小的单侧邻域。

[原开板式 (26) 的后续证明](SLAB_DISPERSION.md)已消除本页的局部标量前提。两种时间符号和实际反射振幅均已接入。

## 无条件比较定理

令 \(w(t)=(1+t)^{7/6}\)。用完整背景质量平方 \(m=\nu^2+3\epsilon c_{\rm per}\)，定义
\[
 \omega_m(z)=\sqrt{m+6-2\sum_{\alpha=1}^3\cos z_\alpha},\qquad
 G_m(t,k)=\frac1{(2\pi)^3}\int e^{i k\cdot z-it\omega_m(z)}\,dz .
\]
法向在 \([-\pi,\pi]\) 积分，两个横向各取 \([0,2\pi]\)。在单位钉扎下，第四轮写的质量偏移等于这里的 \(m-1\)。再令
\[
 P_R(m,t)=\sup_{k\in\mathbb Z^3,\ \max_\alpha |k_\alpha|\le Rt}|G_m(t,k)|.
\]

[hartree_scalar_peak](../../lean/SlabHeat3D/HartreeScalarPeak.lean) 已由 Lean 验证。给定 \(\nu>0,B,A\ge0\)，可先取 \(R>0\)。对任意 \(\eta>0\)，存在 \(E,C>0\)，使得
\[
 \begin{gathered}
 n\le AM,\quad M>0,\quad 0\le\epsilon\le E,\quad 0\le t\le Bn
 \quad\Longrightarrow\quad m\in[\nu^2,\nu^2+\eta],\\
 w(t)\max_{i,j}|(E^{qq}(t)K_H^{-1})_{ij}|
 \le C\{1+w(t)P_R(m,t)\}.
 \end{gathered}
\]
左边取未截短 Hartree 板的所有原格点对。这里 \(E^{qq}\) 表示带端面阻尼的传播块。右边使用同一块板的自洽背景。小板也包括在内，利用已有机械能界支付有限穿越窗。

## 剩余的精确前提

[LocalScalarDispersion](../../lean/SlabHeat3D/LocalScalarDispersion.lean) 要求对每个固定 \(R>0\)，存在 \(\eta,K>0\)，对全部 \(m\in[\nu^2,\nu^2+\eta]\)、\(t\ge1\) 和上述盒内整数 \(k\)，有
\[
 w(t)|G_m(t,k)|\le K.
\]
这是**未证命题**。[position_decay_of_local_scalar](../../lean/SlabHeat3D/LocalScalarDispersion.lean) 已严格证明它推出原式 (26)，包括全部小板和 \(0\le t<1\)。这里列的是足够输入，没有断言反向必要性。下一步要对有界速度 \(k/t\) 的驻点作局部分析，尤其要支付 Hessian 降秩处的衰减以及参数变化下的统一常数。

## 如何消除板厚相关的振幅

1. [三变量条带](../../lean/SlabHeat3D/AmplitudeStrip.lean)在另外两个角也可为复数时，对每个单独角验证周期性、复可微性和同一个上界。半径 \(r>0\) 及耦合区间先于板厚和位置选定。对固定往返编号 \(p\)，振幅上界 \(K_p\) 已包括 \(1/(2\omega_m^2)\)。长距离和时间相位始终放在振幅外。
2. [单轴一致尾界](../../lean/SlabHeat3D/UniformHarmonics.lean)来自已证的 \(K_p e^{-r|j|}\) 系数估计。[有限取样](../../lean/SlabHeat3D/FiniteHarmonics.lean)先选保留集 \(S\)，再取更大的有限集 \(T\)，使 \(T\) 外的误差还能承受乘以 \(|S|\)。选一个使 \(T\) 中不同整数在取模后仍不同的辅助网格。它对 \(T\) 上的三角多项式精确提取每个系数。归一化特征平均对一致范数是压缩，所以完整函数在同一网格上的系数误差也受 \(T\) 外的尾控制。
3. [各轴迭代](../../lean/SlabHeat3D/HarmonicSlices.lean)使用有限取样，保留其他变量的复可微性。令 \(W=1+\sum_{j\in\mathbb Z}e^{-r|j|}\)。[bounded_amplitude_polynomials](../../lean/SlabHeat3D/AmplitudePolynomials.lean)证明对任意正容差，都有有限三角多项式在整个实环面上一致逼近原振幅，且
\[
 \sum_k |c_k|\le K_p W^3.
\]
   这个结论足以代入积分。证明只使用有限逼近，不要求同一组取样系数在所有容差下固定。辅助网格与实际横周期 \(M\) 无关，物理端层、自洽质量和原横模和没有被替换。
4. [消去振幅](../../lean/SlabHeat3D/AmplitudeRemoval.lean)把多项式中的每个谐波并入整数频率。由[原像恒等式](../../lean/SlabHeat3D/ScalarLatticeKernel.lean)，初始频率为 \((L,-l,-h)\)，平移后为 \((L,-l,-h)+k\)。归一化积分对一致误差的放大因子至多为一，令逼近误差任意小即可。该步骤对所有整数平移使用常振幅核的上界，因而不需要对混合实偏导另作换算。

## 为何只剩单符号和有界速度

[共轭与坐标换序](../../lean/SlabHeat3D/AverageCoordinates.lean)证明同时反转时间符号和整数频率得到共轭值，也允许在三个坐标中任择一维先积分。时间小于一时，常振幅核的模至多为一。

[常振幅的单轴移线](../../lean/SlabHeat3D/ScalarStrip.lean)只需质量在固定正紧区间内。保持另外两个角为实数，平移一个角到条带边界。时间相位的模至多是 \(\exp((1+1/r)t)\)，整数相位贡献 \(\exp(-r|k_\alpha|)\)。故取 \(R=(2+1/r)/r\) 后，[盒外估计](../../lean/SlabHeat3D/ScalarVelocity.lean)给出
\[
 \max_\alpha |k_\alpha|>Rt \quad\Longrightarrow\quad |G_m(t,k)|\le e^{-t}.
\]
此处半径来自常振幅的质量区间，允许与振幅逼近所用半径不同。\(w(t)e^{-t}\le4\)，因此盒外项可并入统一常数。最后，[实际质量与像和](../../lean/SlabHeat3D/ScalarImageBound.lean)使用 \(0<c_{\rm per}\le\nu^{-2}\)，取 \(\epsilon\le\eta\nu^2/3\) 即保证所需单侧质量范围。整个接合没有把固定质量的色散界外推到变化质量。

这些结果处理 (26) 的 Hartree 传播输入。后续真实非线性输运、至⑥.6的其他依赖和⑥.7累计漂移仍开放。

[秩一驻点的后续证明](CORNER_SPLITTING.md)已完成 Hessian 最低秩分类、横向平方分裂、真实剩余相位的三次项及其参数稳定性。局部振荡积分界仍是待证输入。

[原三角度积分的后续证明](RANK_ONE_ANGLES.md)已完成实际 Jacobian、横向平方、混合导数和全部秩一邻域的有限覆盖。原标量色散前提现已等价归约到一个在这些驻点附近恒为零的光滑振幅所对应的核。剩余估计仍开放。

[剩余支撑的有限阶证明](RIDGE_ORDER.md)已在全部剩余驻点上构造两方向临界图，并得到图上一元积分的一致局部估计。[完整局部三角度积分](STATIONARY_DECAY.md)已取得两个横向因子，覆盖所有驻点。[非驻点局部估计、周期拼接、有限覆盖与原归一化](SLAB_DISPERSION.md)也已完成。
