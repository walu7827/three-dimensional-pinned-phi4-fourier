# 秩一驻点附近的移动中心与小梯度积分

[第四轮第六节](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)需要秩一驻点分裂后二维积分的一致 \(t^{-2/3}\) 衰减。本轮已证明这个速率适用于整个中心小方块和外环带上的小梯度部分，并把其余部分显式留在积分中。主定理是 [actual_corner_estimates](../../lean/SlabHeat3D/PlanarIntegral.lean)。

## 从三个原角到二维相位

沿用[上一轮的横向分裂](CORNER_SPLITTING.md)。固定质量平方 \(m_0>0\)、速度 \(v_0\) 和一个秩一驻点 \(z\)。让 \(u=(m,v)\) 变化。在平面坐标 \(X=(x,y)\) 中，两个自由角等于
\[
 b=z_2+\sin z_2(x-\sqrt3\,y),\qquad c=z_3-2\sin z_3\,x .
\]
记 \(A\) 为已解出的第一角驻点，\(f(u,X)=\Phi_{m,v}(A,b,c)\)。[PlanarPhase](../../lean/SlabHeat3D/PlanarPhase.lean) 验证自由角的线性行列式绝对值为 \(2\sqrt3\)。[FreeCoordinates](../../lean/SlabHeat3D/FreeCoordinates.lean) 和 [AngularChart](../../lean/SlabHeat3D/AngularChart.lean) 给出保持 \(m,v\) 的联合光滑局部逆。在完整局部坐标 \((X,\xi)\) 上有
\[
 e^{-it\Phi_{m,v}}=e^{it\xi^2} e^{-it f(u,X)} .
\]
这是相位恒等式。下文在 \(dX\) 下估计积分。要回到原角度积分，还需引入完整换元 Jacobian 和局部截断，证明横向积分产生所需的振幅界。

## 移动中心和曲率

取固定尺度 \(s=\sqrt{m_0+6}/6\)，设 \(H=s D_X^2 f\)。定义
\[
 T=(H_{11}+H_{22})/2,\qquad
 B=((H_{11}-H_{22})/2,-H_{12}).
\]
[SpatialJets](../../lean/SlabHeat3D/SpatialJets.lean) 证明混合偏导交换与沿线求导公式。[PlanarPolarization](../../lean/SlabHeat3D/PlanarPolarization.lean) 用四个方向恢复完整三阶张量。[PlanarCurvature](../../lean/SlabHeat3D/PlanarCurvature.lean) 得到参考点处 \(H=0,\ D_X B=I,\ D_X T=0\)。负号来自 \(x^3-3xy^2\) 的混合偏导。

[MovingCenter](../../lean/SlabHeat3D/MovingCenter.lean) 对 \((u,X)\mapsto(u,B)\) 求局部逆，得到随参数光滑变化、局部唯一的中心 \(C(u)\)。在此处 \(B=0,\ H=h I\)，其中 \(h=T(u,C(u))\)。不要求中心是梯度零点。

记 \(d=X-C(u),\ r=\|d\|_\infty\)。[CenteredEstimates](../../lean/SlabHeat3D/CenteredEstimates.lean) 用同参数两点间的严格微分余项证明，对任意 \(\epsilon>0\)，缩小联合邻域后逐项有
\[
 \left|H-\begin{pmatrix}h+d_1&-d_2\\-d_2&h-d_1\end{pmatrix}\right|_{ij}
 \le \epsilon r .
\]
即使参数偏移远大于 \(r\)，误差仍由 \(r\) 控制。[CurvatureRegions](../../lean/SlabHeat3D/CurvatureRegions.lean) 因而得到
\[
 r\ge4|h|\ \Longrightarrow\ \det H\le-r^2/2,\qquad
 r\le4|h|\ \Longrightarrow\ |T-h|\le |h|/2 .
\]

## 小梯度区域的面积和积分

记 \(G=s\nabla_X f\)。[GradientModel](../../lean/SlabHeat3D/GradientModel.lean) 和 [GradientPatch](../../lean/SlabHeat3D/GradientPatch.lean) 比较梯度的导数与上述矩阵的无迹部分，并沿线段使用均值估计。在外区 \(r\ge4|h|\) 有
\[
 \|Y-X\|_\infty\le r/32\quad\Longrightarrow\quad
 r\|Y-X\|_\infty\le8\|G(Y)-G(X)\|_\infty .
\]
这个局部结论足以估计面积，无须假设全环带上的梯度单射。

对任意 \(w\in\mathbb R^2,\ t>0,\ L\ge0\)，在外区保留
\(t\|G-w\|_\infty^2\le Lr\) 的点。在半径 \(R\le r\le2R\) 的环带上，用固定个数 \(N\) 的小块覆盖。每块保留集的直径至多 \(16\sqrt{2LR/t}/R\)，故总面积至多 \(2048NL/(tR)\)。[AnnulusArea](../../lean/SlabHeat3D/AnnulusArea.lean) 证明覆盖数独立于尺度。[GradientArea](../../lean/SlabHeat3D/GradientArea.lean) 从任意起始半径向外作二进求和，不损失对数。

令 \(P\) 为固定联合邻域在参数 \(u\) 的切片，取
\[
 S=P\cap\left(\{r\le t^{-1/3}\}\ \cup\
 \{r\ge4|h|,\ t\|G-w\|_\infty^2\le Lr\}\right).
\]
[CornerSublevel](../../lean/SlabHeat3D/CornerSublevel.lean) 加上整个中心方块后得到 \(|S|\le K(1+L)t^{-2/3}\)。邻域和 \(K\) 在移动质量、三维速度、\(w,t,L\) 和振幅之前选定。对 \(|a|\le M\) 且可积的实际平面被积函数 \(g=e^{-it f}a\)，已证明
\[
 \left|\int_P g\,dX-\int_{P\setminus S}g\,dX\right|
 \le MK(1+L)t^{-2/3}.
\]
应用时可取 \(w=0,L=1\)。上式没有把补集费用丢掉。

## 加权估计及尚未接合的部分

[WeightedSublevel](../../lean/SlabHeat3D/WeightedSublevel.lean) 给出可供分部积分使用的绝对积分界。在中心方块上令 \(Q=1\)，方块外令 \(Q=1+t\|G-w\|_\infty^2/r\)。在中心方块与外区的并集内，限制到 \(P\) 后，任意满足 \(|g|\le M/Q^2\) 的项，其范数的非负积分至多 \(4MKt^{-2/3}\)。证明对 \(Q\) 再作二进分层。

大梯度区尚需建立分部积分恒等式，包含截断导数和所有边界项，并对实际余项取得上述权重或等效控制。不能把原单位模指数直接当成具有该权重的函数。内区超出中心方块时，还需处理秩一退化方向的三阶或四阶振荡。横向积分、秩二情形及全局接合也未完成。[原式 (26)](SCALAR_DISPERSION.md) 仍待证明。

[后续外区证明](OUTER_INTEGRAL.md)用一次正则化分部积分和有限梯度分层完成大小梯度的联合估计，保留移动内区的固定方块积分。
