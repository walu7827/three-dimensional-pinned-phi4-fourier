# 秩一局部二维积分的外区闭合与内区缩放

[第四轮第六节](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)需要在质量和三维速度一起变化时控制退化驻点。[上一步](PLANAR_SUBLEVEL.md)已估计小梯度部分。本轮处理全部外区，包括大梯度，得到 [fixed_box_reduction](../../lean/SlabHeat3D/FixedBoxReduction.lean)。

## 已经证明的范围

固定正质量平方 \(m_0\)、速度 \(v_0\) 和实际秩一驻点 \(z\)。设 \(u=(m,v)\)，\(f_u(X)\) 是[原角度换元](../../lean/SlabHeat3D/AngularChart.lean)消去横向变量后得到的真实相位。取
\[
 s=\sqrt{m_0+6}/6,\quad G=s\nabla f_u,\quad
 sD^2 f_u(C(u))=h I,\quad R=4|h|,\quad a=t^{-1/3}.
\]
中心 \(C(u)\) 随参数移动。参考点处 \(h=0\)。平面距离取最大范数，记 \(r=\|X-C(u)\|\)。

存在联合邻域、中心函数和常数 \(K\)，先于移动参数、时间和振幅选定。对 \(t>0\) 及支集落在该邻域切片中的紧支集 \(C^1\) 复振幅 \(b\)，令 \(A\) 同时控制振幅及两个坐标一阶导数。写
\[
 J=\int_{\mathbb R^2}e^{-it f_u(X)}b(X)\,dX.
\]
[InnerRemainder](../../lean/SlabHeat3D/InnerRemainder.lean) 与 [FixedBoxReduction](../../lean/SlabHeat3D/FixedBoxReduction.lean) 证明以下两种情形。

* 若 \(R\le a\)，完整局部积分满足 \(|J|\le KA t^{-2/3}\)。这包括所有时间的参考参数，以及满足该不等式的移动参数。
* 若 \(R>a\)，有 \(|J-R^2 J_{\rm box}|\le KA t^{-2/3}\)。只剩下文定义的固定方块积分。

这里的完整局部积分是消元后的二维积分。原三角度核还需要横向振荡衰减、实际 Jacobian 和局部截断的振幅界。

## 一次分部积分如何处理大梯度

[OuterIntegral](../../lean/SlabHeat3D/OuterIntegral.lean) 先处理支集满足 \(r\ge a,\ r\ge R\) 的振幅。此时允许 \(|\partial_j b|\le A/r\)。[OuterHessian](../../lean/SlabHeat3D/OuterHessian.lean) 从上轮同参数两点估计推出 \(|\partial_i G_j|\le 3r\)。

令 \(D=a^4+G_1^2+G_2^2>0\)，取两个紧支集通量
\[
 F_j=b\,e^{-it f_u}\frac{is}{t}\frac{G_j}{D}.
\]
[CompactFlux](../../lean/SlabHeat3D/CompactFlux.lean) 逐项证明其偏导积分为零。只在振幅闭支集上要求系数光滑。在其余点，乘积局部恒零。先对整个平面做分部积分，随后才对绝对值估计分环带，因此没有跨环带的边界抵消假设。

指数求导贡献恰好为 \(b e^{-it f_u}G_j^2/D\)。两项合并后余下 \(b e^{-it f_u}a^4/D\) 和系数导数。[RegularizedRatio](../../lean/SlabHeat3D/RegularizedRatio.lean) 证明
\[
 |G_j/D|\le r^2/B,\qquad
 |\partial_j(G_j/D)|\le15r/B,\qquad B=\min(D,r^4).
\]
只在估计中截断分母。由 \(ta^3=1,\ a\le r\)，[FluxDerivative](../../lean/SlabHeat3D/FluxDerivative.lean) 与 [PlanarFlux](../../lean/SlabHeat3D/PlanarFlux.lean) 得到
\[
 \left|b e^{-it f_u}-\sum_j\partial_jF_j\right|
 \le \frac{(1+32s)A}{t}\frac{r}{B}.
\]
该估计保留振幅导数、正则化残项和归一化因子。

## 有限层数与无对数损失的总和

在 \(\rho=2^n a\le r\le2\rho\) 上，将右侧的 \(r/B\) 放大到 \(2\rho/\min(D,\rho^4)\)。[ReciprocalLayers](../../lean/SlabHeat3D/ReciprocalLayers.lean) 用已证的梯度分离和环带面积界，得到截短分母不超过 \(L\) 的面积至多 \(K_0 L/\rho^2\)。当 \(L\ge\rho^4\) 时直接用整个方块面积。

截短分母介于 \(a^4\) 与 \(2^{4n}a^4\) 之间。逐层积分一次倒数的代价至多 \(1+8n\) 倍基本费用。[OuterSummation](../../lean/SlabHeat3D/OuterSummation.lean) 验证
\[
 \sum_{n\ge0}(1+8n)2^{-n}=18,\qquad
 (ta)^{-1}=t^{-2/3}.
\]
因此完整外区达到所需速率。这条证明不需要上轮二次倒数权重的点态前提。

## 移动截断与剩余的固定方块

[SquareCutoff](../../lean/SlabHeat3D/SquareCutoff.lean) 取两个一维光滑截断之积 \(\chi\)。它在单位方块上等于 1，在半径 2 之外为零。令 \(L=\max(a,R)\)，用 \(\chi((X-C)/L)\) 切出内区。[CutAmplitude](../../lean/SlabHeat3D/CutAmplitude.lean) 证明外部乘积振幅满足上述 \(1/r\) 导数预算，常数与 \(L\) 无关。若 \(L=a\)，内区直接由面积 \(16a^2\) 控制。

若 \(R>a\)，[InnerScaling](../../lean/SlabHeat3D/InnerScaling.lean) 精确代换 \(X=C+RY\)，包含面积因子 \(R^2\)。设
\[
 \tau=tR^3>1,\qquad F(Y)=f_u(C+RY)/R^3,\qquad
 J_{\rm box}=\int e^{-i\tau F(Y)} b(C+RY)\chi(Y)\,dY .
\]
保留完整常数项与线性项。已证 \(R^2\tau^{-2/3}=t^{-2/3}\)。

[ZoomDerivatives](../../lean/SlabHeat3D/ZoomDerivatives.lean) 核对二阶链式法则。[ZoomCurvature](../../lean/SlabHeat3D/ZoomCurvature.lean) 在整个 \(\|Y\|\le2\) 上证明，对任意预定误差，缩小参数邻域后，在 \(R>0\) 时
\[
 sD^2F(Y)\ \text{逐项接近}\
 \begin{pmatrix} q+Y_1 & -Y_2\\-Y_2&q-Y_1\end{pmatrix},
 \qquad q=h/R,\quad |q|=1/4.
\]
误差取 \(1/8\) 时，归一化迹的绝对值至少 \(1/4\)。这排除零秩，但允许秩一。

## 本轮结束时仍需证明

固定方块上还需高阶导数的统一控制、秩一方向消元和三阶或四阶振荡估计。尤其要检查核方向三次项退化时，消元产生的四次项及其扰动。若内区需要更高阶振幅界，须从实际横向积分和 Jacobian 验证。外区的一阶预算没有证明内区也只需一阶。原核的其余秩二和非退化块、全局拼接、式 (26) 及后续真实非线性输运仍开放。

[后续的固定方块证明](FIXED_BOX_TYPE.md)已完成所需三阶和四阶比较、局部法向图与消元公式，并给出每块固定阶数的下界。实际积分估计仍开放。

[完整二维积分](PLANAR_DECAY.md)已补齐内区，并对同一个原固定截断证明所需衰减。内外两区均只需一阶振幅预算。
