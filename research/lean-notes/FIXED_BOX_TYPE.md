# 固定方块上消去法向后的统一导数下界

[第四轮第六节的秩一内区](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)需要在参数变化时选定有限多个振荡积分局部块。[上轮](OUTER_INTEGRAL.md)已经把该区缩放到固定方块。本轮在同一相位上证明了以下结论，主声明为 [fixed_box_type](../../lean/SlabHeat3D/FixedBoxType.lean)。

存在固定半径 \(\rho>0\) 和有限个中心，半径 \(\rho/2\) 的开方块覆盖 \(\|Y\|_\infty\le2\)。对任意正参考质量平方、参考秩一驻点和上轮使用的中心函数，在联合参数充分接近参考值且 \(R>0\) 时，每个半径 \(\rho\) 的方块与原方块的交集上，能选定坐标顺序 \(e,n\) 和阶数 \(j=3\) 或 \(4\)。在整块上
\[
 1/8\le |sF_{nn}|\le 3,\qquad |sF_{en}|\le3 .
\]
每一点附近都存在光滑的法向导数等值图。更一般地，对任意落在块内的光滑图
\[
 X(t)=Y_0+te+b(t)n,\qquad F_n(X(t))=L,\qquad
 \phi(t)=F(X(t))-L b(t),
\]
在图的整个开定义域上有同一个下界
\[
 j=3\ \Longrightarrow\ |s\phi'''|\ge1/16,\qquad
 j=4\ \Longrightarrow\ |s\phi''''|\ge1/512 .
\]
坐标顺序和阶数可随参数与块变化，独立于块内位置、图和 \(L\)。取 \(L=0\) 就得到原相位在法向驻点图上的结论。这里的图存在性是局部的，下界适用于任意满足上述条件的整段图。

## 与实际相位的接合

沿用 \(s=\sqrt{m_0+6}/6\)、\(R=4|h|\) 和 \(F(Y)=f_u(C(u)+RY)/R^3\)。保持全部线性项。若 \(P=(u,C(u)+RY)\)，以 \(\widehat d=(0,d)\) 表示只沿空间求导，[ZoomTensor](../../lean/SlabHeat3D/ZoomTensor.lean) 验证
\[
 D^3F[a,b,c]=D^3 f(P)[\widehat a,\widehat b,\widehat c],\qquad
 D^4F[a,b,c,d]=R D^4 f(P)[\widehat a,\widehat b,\widehat c,\widehat d].
\]
[BoxJets](../../lean/SlabHeat3D/BoxJets.lean) 在位置和方向的紧集上同时取邻域。先比较右侧，它们在 \(R=0\) 的参考参数处仍连续，再在 \(R>0\) 时使用缩放公式。对任意预定误差，以下比较在 \(\|Y\|_\infty\le2\)、\(\|n\|_\infty,\|d\|_\infty\le25\) 上一致成立
\[
 sF_{ndd}\longrightarrow B(n,d)=n_1(d_1^2-d_2^2)-2n_2d_1d_2,\qquad
 sF_{dddd}\longrightarrow0.
\]
实际估计取误差 \(1/1024\)。初次尝试直接比较高阶算子范数，Lean 在嵌套连续线性映射的类型核对上超出计算预算。现有证明对方向求值后使用联合连续性，方向也在统一量词之内。

## 四次项的来源

[NormalLevel](../../lean/SlabHeat3D/NormalLevel.lean) 对映射
\((t,w)\mapsto(t,F_n(Y+te+wn))\) 使用局部逆函数定理。只需 \(F_{nn}(Y)\ne0\)，无需假定已知驻点图。令 \(d=e+b'n\)，等值条件给出
\[
 F_{dn}=0,\qquad b'=-F_{en}/F_{nn},\qquad b'' F_{nn}=-F_{ddn}.
\]
[PathTensor](../../lean/SlabHeat3D/PathTensor.lean)、[LevelDerivatives](../../lean/SlabHeat3D/LevelDerivatives.lean) 和 [LevelQuartic](../../lean/SlabHeat3D/LevelQuartic.lean) 对移动方向一起求导。由 \(\phi'=F_e\) 和 \(F_{dn}=0\) 得
\[
 \phi''=F_{dd},\qquad \phi'''=F_{ddd},\qquad
 \phi''''=F_{dddd}+3b''F_{ddn}
          =F_{dddd}-3F_{ddn}^2/F_{nn}.
\]
最后一步只在分母非零处使用。法向消元项解释了原四次导数很小时仍可获得四阶下界的原因。

## 固定整块的阶数

[ShearCubic](../../lean/SlabHeat3D/ShearCubic.lean) 验证两种坐标顺序下，对每个实数 \(p\) 和 \(d=e+pn\)，
\(\max(|B(d,d)|,|B(n,d)|)\ge1/8\)。
两对多项式分别为 \((p^3-3p,p^2-1)\) 和 \((1-3p^2,-2p)\)。[BoxNormal](../../lean/SlabHeat3D/BoxNormal.lean) 与 [LevelType](../../lean/SlabHeat3D/LevelType.lean) 给出逐点估计。

要在整块固定阶数，[PatchNormal](../../lean/SlabHeat3D/PatchNormal.lean) 在块中心使用上轮极限矩阵，选取绝对值至少 \(1/4\) 的对角元。另一坐标为自由方向。[StableShear](../../lean/SlabHeat3D/StableShear.lean) 控制实际斜率的偏移。若中心模型的法向和混合元与实际值各相差至多 \(\eta\le1/8\)，两个斜率都在 \([-24,24]\) 内，相差至多 \(200\eta\)。取 \(\eta=2\rho\)，同时吸收 Hessian 比较误差和块内位置变化。多项式在该斜率区间一致连续，故可先选 \(\rho\)，让中心选出的同一个多项式在整块上绝对值至少为 \(3/32\)。

[PatchOrder](../../lean/SlabHeat3D/PatchOrder.lean) 把误差代回，得到 \(|sF_{ddd}|\ge1/16\) 或 \(|sF_{ddn}|\ge1/16\)。后一情形下，修正项乘 \(s\) 后绝对值至少为 \(1/256\)，减去至多 \(1/1024\) 的原四次项后足以给出所述下界。[LevelInterval](../../lean/SlabHeat3D/LevelInterval.lean) 逐点平移图和参数，核对常数差对导数无影响。最后才取有限覆盖。该证明也适用于块内满秩点，无需选择随位置变化的特征向量。

## 剩余积分

这一步消除了选择统一阶数的前提。还要把二维积分实际分解成法向振荡和图上振荡，控制图的可用范围、无驻点部分、局部截断、Jacobian 及振幅导数，再证明相应积分界。尚未得到固定方块积分随 \(\tau=tR^3\) 的衰减。上轮换元只需一致的 \(O(\tau^{-2/3})\)，原文预计法向二阶与图上最差四阶合起来给出 \(O(\tau^{-3/4})\)。原三角度的横向积分、秩二及其他块、式 (26) 和后续非线性输运仍需独立核对。

[后续的驻点带积分证明](STRIP_DECAY.md)已将统一导数下界转成实际图上积分及法向带估计。整个固定方块还需构造可统一求和的区域分解。
