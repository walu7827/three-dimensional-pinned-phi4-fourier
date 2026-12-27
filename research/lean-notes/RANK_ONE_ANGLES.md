# 原三角度积分的秩一部分

[第四轮第六节式 (35)](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)中的秩一驻点现已从[原标量核](SCALAR_DISPERSION.md)分离。对固定 \(\nu>0\)，[scalar_without_corners](../../lean/SlabHeat3D/CornerReduction.lean) 给出一个光滑复振幅 \(w(m,v,y)\) 和常数 \(K>0\)。写
\[
 \Phi(m,v,y)=\sqrt{m+6-2\sum_j\cos y_j}-v\cdot y,\qquad
 D=[-\pi,\pi]\times[0,2\pi]^2,
\]
\[
 G_w(m,t,k)=(2\pi)^{-3}\int_D e^{-it\Phi(m,k/t,y)}w(m,k/t,y)\,dy.
\]
这里 \(m\) 是完整质量平方。取 \(w=1\) 得原来的单符号核 \(G_1\)。对所有 \(t\ge1\) 和整数三元组 \(k\)，有
\[
 (1+t)^{7/6}|G_1-G_w|\le K.
\]
差的估计甚至允许任意实参数 \(m\)。关于剩余支撑的结论限于 \(m\in[\nu^2,\nu^2+1]\)。在此区间的每个秩一驻点，\(w\) 在质量、速度、角度的联合邻域中恒为零。改动 \(1-w\) 紧支撑在角度盒内部，因此各面附近 \(w=1\)。

## 局部证明

固定真实参考驻点 \(z\) 和控制参数 \(b=(m_0,v_0)\)，其中 \(m_0>0\)，三个余弦均为零。[rank_one_angle_decay](../../lean/SlabHeat3D/AngleIntegral.lean) 先选联合邻域。对支撑在其中的任一固定联合 \(C^2\) 复振幅 \(a\)，存在 \(C_a\)，对全部移动参数 \(u=(m,v)\) 和 \(t>0\)，原三角度被积函数可积且
\[
 \left|\int_{\mathbb R^3} e^{-it\Phi(u,y)}a(u,y)\,dy\right|
 \le C_a t^{-7/6}.
\]
该常数依赖振幅。实际应用用一组预先选定的光滑函数分解常振幅。此前的[谐波展开](SCALAR_DISPERSION.md)已将随板厚变化的散射振幅归入整数频率平移。

### 换元和支撑

[CornerChart](../../lean/SlabHeat3D/CornerChart.lean) 将[真实角度局部逆](CORNER_SPLITTING.md)按 \(r=(q,X)\in\mathbb R\times\mathbb R^2\) 排列。写 \(y=T_u(r)\)，逆为 \(U_u\)。在有效邻域内，
\[
 \Phi(u,T_u(q,X))=f_u(X)-q^2.
\]
[AngleDeterminant](../../lean/SlabHeat3D/AngleDeterminant.lean) 只对三个积分变量求导。将联合导数限制在固定控制参数的方向，按基展开行列式，得到 \(J(u,r)=\det D_rT_u(r)\) 的联合光滑性至所需阶数。由 \(U_u\circ T_u\) 的局部恒等式，中心处行列式非零，故其绝对值在小邻域中仍为 \(C^2\)。

取光滑截断 \(\chi\)，闭支撑落在换元、相位恒等式、行列式光滑性同时成立的区域内，且满足 \(|q|<1\) 和[二维定理](PLANAR_DECAY.md)要求的联合支撑条件。再缩小原角度邻域，使 \(U_u\) 把它送到 \(\chi=1\) 处，且 \(T_u\circ U_u\) 在该邻域恒等。[AngleWeight](../../lean/SlabHeat3D/AngleWeight.lean) 构造
\[
 B(u,q,X)=\chi(u,q,X)|J(u,q,X)|\,a(u,T_u(q,X)).
\]
这是全空间紧支集 \(C^2\) 函数。截断支撑外局部恒零，无须全局延拓解析逆。[AngleWindow.integral](../../lean/SlabHeat3D/AngleIntegral.lean) 在每个固定 \(u\) 的闭支撑切片上验证单射并应用 Lebesgue 换元公式。像集外原振幅为零，切片外新振幅为零，得到全空间积分的精确等式。

### 横向平方只分部一次

令 \(H_t(q)=\int_{-1}^q e^{it r^2}\,dr\)。[TransverseParts](../../lean/SlabHeat3D/TransverseParts.lean) 由二阶振荡估计得 \(|H_t(q)|\le12t^{-1/2}\) 于 \([-1,1]\)。由于 \(B\) 在两端均为零，[TransverseFubini](../../lean/SlabHeat3D/TransverseFubini.lean) 证明原积分等于
\[
 -\int_{-1}^1 H_t(q)
    \left(\int_{\mathbb R^2}e^{-it f_u(X)}\partial_q B(u,q,X)\,dX\right)dq .
\]
两次换序均先验证可积性。[TransverseWeight](../../lean/SlabHeat3D/TransverseWeight.lean) 证明 \(\partial_q B\) 的支撑仍在原支撑内。它及两项 \(\partial_{X_j}\partial_q B\) 的统一上界由紧支撑和连续性给出。因此可以直接对每个 \(q\) 调用二维定理。若二维常数是 \(K_2\)，振幅预算为 \(A\)，[split_corner_decay](../../lean/SlabHeat3D/SplitCornerDecay.lean) 给出
\[
 2\cdot12 t^{-1/2} K_2 A t^{-2/3}=24K_2 A t^{-7/6}.
\]
这条证明直接估计完整积分，未另行断言先积横向变量后所得函数的逐点导数定理。

## 回到原核

[AngleCube](../../lean/SlabHeat3D/AngleCube.lean) 在闭盒上验证原三次角平均的积分次序和 \((2\pi)^{-3}\) 因子。秩一要求三个余弦全为零，盒面上至少有一个余弦为 \(1\) 或 \(-1\)，因此每个相关角度都在内部。

[CornerSet](../../lean/SlabHeat3D/CornerSet.lean) 将全部相关驻点表示成紧集的连续像。质量在上述闭区间，角度在盒内且三个余弦均为零，速度由驻点方程
\(v_j=\sin y_j/\sqrt{m+6-2\sum_i\cos y_i}\)
确定。正质量保证分母远离零。

[CornerPiece](../../lean/SlabHeat3D/CornerPiece.lean) 为每个中心构造一个在其邻域恒为 1 的光滑截断。截断乘任意固定光滑联合函数后仍满足局部估计。[CornerCover](../../lean/SlabHeat3D/CornerCover.lean) 选择有限子覆盖，从 \(P=0\) 开始，逐块加入 \((1-P)\chi_j\)。这保留先前已经等于 1 的区域，逐项累加的是实际积分上界。令 \(w=1-P\)。[CornerKernel](../../lean/SlabHeat3D/CornerKernel.lean) 将 \(G_1-G_w\) 精确写成 \(P\) 的积分并乘回原归一化。对 \(t\ge1\)，权重换算只损失 \(2^{7/6}\)。

## 剩余关口

对这个固定 \(w\)，[CornerReduction](../../lean/SlabHeat3D/CornerReduction.lean) 证明原 LocalScalarDispersion 与下述命题等价。对每个 \(R>0\)，存在 \(0<\eta\le1\) 和 \(C>0\)，对所有 \(m\in[\nu^2,\nu^2+\eta]\)、\(t\ge1\)、\(\max_j |k_j|\le Rt\) 的整数频率，有
\[
 (1+t)^{7/6}|G_w(m,t,k)|\le C.
\]
上限 1 只用于选定一个紧质量区间。原命题只要求存在正邻域，双向证明中已核对缩小邻域的量词。

在 \(w\) 的支撑中，若梯度没有非零方向，则 Hessian 至少有一个非零二阶子式。下一项要处理秩二块，验证消去两个非退化方向后剩余一元相位至多六阶的非零导数，以及实际换元和振幅所需的统一界。还须处理满秩、非驻点、盒面周期接合及有限覆盖。[物理命题核对](../../lean/PhysicalStatementChecks.lean)将剩余估计作为明确前提接回原未截短 Hartree 板。式 (35)、式 (26)、后续真实非线性输运和⑥.7 累计漂移均未由本次证明关闭。

### 秩二的待验路线

可以尝试沿消去两维后的实际驻点曲线做反证。若剩余相位的一至六阶导数全为零，需先用坐标逆的微分证明沿曲线原梯度为 \(o(|s|^5)\)，且曲线切向量非零。将这个误差带入式 (36)。三个余弦全非零时，若标量消元函数在中心的零点阶数至多四，应能推出能量变化为 \(o(|s|)\)。恰有两个余弦为零时，可用原文两支因子的乘积，目标是用至多五阶的下界推出第一余弦为 \(o(|s|)\)。两种情形都还要把误差传回三个角，才能与非零切向量矛盾。这只是下一步的候选证明，尚未计入 Lean 结果。

[秩二消元的后续证明](RIDGE_ORDER.md)已沿实际临界曲线直接求导，验证至多六阶的非零导数和移动参数下的一元振荡估计。上述小误差路线未被调用。[两维换元和积分](STATIONARY_DECAY.md)也已完成，现在全部驻点都满足同一局部衰减指数。
