# 初始动量的两次变分与原净热响应

[首轮式 (5)](../rounds/ROUND1_CROSSING.md) 已在真实 Gibbs 准备和原两端热浴上证明，并代回式 (1)。固定有限板，$M>0$，$\nu>0$，$g,\epsilon\ge0$。取 $n>0$ 时，对每个 $s\ge0$ 有

$$
\frac{\langle\sigma,P_s\sigma\rangle_\mu}{M^2}
=\frac{1}{2M^2}\sum_{b,d\in F}\eta_b\eta_d\,
  \mathbb E_{\mu,\mathrm{bath}}\!\left[J_{db}(s)^2+p_d(s)Z_{db}(s)\right].
$$

两处导数都只改变初始动量 $p_b(0)$，分别为终点动量 $p_d(s)$ 对它的一、二阶导数。同一样本的其余初态坐标和整条热浴历史固定。$F$ 保留端口标签，左正右负。$J^2$ 和 $pZ$ 分别绝对可积。此处未要求 $3\epsilon<\nu^4$，也没有把初态换成谐参考律。

[transition_variation_identity](../../lean/SlabHeat3D/MomentumWindow.lean) 给出上式。[source_variation_identity](../../lean/SlabHeat3D/MomentumCorrelation.lean) 对路径相关量的版本还允许 $n=0$。记右端为 $C_{\rm var}(s)$。对 $T>0$，同一文件组中的 heat_variation_window 给出
$$
\frac{\partial_\Delta\mathbb E_\Delta Q_T|_{\Delta=0}}{M^2 T}
=\frac12-\int_0^T(1-s/T)C_{\rm var}(s)\,ds.
$$
这里的温差导数沿原来的两浴温度变化，初态保持固定的 Gibbs 准备。由原源相关量在有限窗的连续性，整个带号和连续，三角权积分存在。这个接合无需对单个变分期望再求时间导数。

## 固定热浴时如何得到两条变分方程

写 $B$ 为原相空间漂移，$X$ 为原解，$\mathcal I$ 为从零时刻到当前时刻的积分。在一致范数的连续记录空间考虑
$$
F(X)=X-\mathcal I B(X).
$$

1. [时间积分](../../lean/SlabHeat3D/RecordPrimitive.lean)的算子范数至多为 $T$。[原漂移的多项式表示](../../lean/SlabHeat3D/RecordPolynomial.lean)把非线性写成逐点三次幂的有限和。因此 $F$ 光滑，导数为 $Y-\mathcal I(DB(X)Y)$。
2. [线性记录方程](../../lean/SlabHeat3D/RecordLinearSolve.lean)对**任意连续右端**有解。存在性调用 linear_record_variation，零解唯一性对积分原函数用 Grönwall。于是导数在记录空间上双射。[记录方程](../../lean/SlabHeat3D/RecordEquation.lean)还用原有限窗唯一性证明 $F$ 自身单射。对任意相同的右端，零时刻值给定初态，其余增量给定同一连续驱动。
3. [逆函数定理](../../lean/SlabHeat3D/RecordInverse.lean)提供光滑局部逆。把实际右端 $x+W(t)-W(0)$ 代入，单射性逐点识别该局部逆与真实解。[initial_flow_smooth](../../lean/SlabHeat3D/InitialFlow.lean)因此得到初态到整段轨道的光滑性。这个推理没有预设解随初态连续，也不对布朗时间路径求导。

取 $v=(0,e_b)$，$Y=\partial_v X$，$Z=\partial_v^2 X$。[一次变分](../../lean/SlabHeat3D/InitialFlow.lean)、[漂移乘积求导](../../lean/SlabHeat3D/DriftVariation.lean)和[二次变分](../../lean/SlabHeat3D/InitialCurvature.lean)给出
$$
Y=v+\mathcal I(DB(X)Y),\qquad
Z=\mathcal I\left(DB(X)Z-(0,(6\epsilon X_i^q(Y_i^q)^2)_i)\right).
$$
[端点读数](../../lean/SlabHeat3D/MomentumRead.lean)用连续线性取值映射识别两条轨道导数的动量分量。physical_momentum_slice 还用直接替换一个初始动量坐标的实函数核对两次普通导数。沿固定正步长序列取差商极限给出样本联合可测性，第二次对第一次得到的函数重复此论证。

## 为什么可以对真实准备分部

令 $u\ge0$ 控制整段 $\sqrt{H(X(t))}$，$D_\nu=\max(\sqrt2/\nu,\sqrt2)$，$L_0$ 为谐漂移。置
$$
K=1+\|L_0\|+6\sqrt\epsilon\,u,\qquad E=e^{KT}.
$$
[initial_bounds](../../lean/SlabHeat3D/InitialBounds.lean)使用原四次势的 Hessian 界和上述线性方程，得到
$$
\|X\|_\infty\le D_\nu u,\quad
\|Y\|_\infty\le\|v\|E,\quad
\|Z\|_\infty\le T\,6\epsilon D_\nu u\|v\|^2 E^3.
$$
最后一个因子中的两次 $E$ 来自 $Y^2$，另一次来自求解二阶方程。对 $\epsilon=0$ 该上界为零。

[有限窗增长界](../../lean/SlabHeat3D/WindowGrowth.lean)和[各动量读数的界](../../lean/SlabHeat3D/MomentumGrowth.lean)将所需有限乘积控制为 $C e^{a u}$。先确定乘积所需指数，再用 [physical_sqrt_energy_exponential](../../lean/SlabHeat3D/ThermalEnergyTail.lean) 取具有相应指数矩的共同可测上界。允许不同目标指数使用不同上界。所有常数都可以依赖板、耦合和时间窗。

[真实 Gibbs 分部](../../lean/SlabHeat3D/GibbsMomentumParts.lean)从带权导数 $\partial_{p_b}e^{-H}=-p_b e^{-H}$ 出发，在全相空间应用可积版本的分部。对 $Df$ 和 $p_b f$ 各用一次，要求 $f,Df,D^2f,p_bf,p_bDf,p_b^2f$ 可积。[prepared_twice](../../lean/SlabHeat3D/PreparedParts.lean)通过乘积律和 Fubini 同时支付这六个条件，对几乎每个浴样本分部，再取浴期望。这里 $p_b$ 取初值。

[逐对等式](../../lean/SlabHeat3D/MomentumPair.lean)取 $f=p_d(s)^2$，故 $D^2f=2(J^2+p_d Z)$。终点中心化的常数在两端带号和中抵消。两个源原有系数 $1/4$，乘上二阶求导的 2 后得 $1/2$。最后按横截面积除一次。完整的展开核对在 [PhysicalStatementChecks](../../lean/PhysicalStatementChecks.lean) 末尾。

## 式 (6) 与中窗

[真实切向迭代](ORDERED_INSERTION.md)已在自洽 Hartree 条件下把两次插入代回 (5)，保留三次及以上回返、全部交叉项和 $pZ$。只删去参考图中的 (7) 时，原净热响应的中窗变化趋零。上述固定窗指数界没有给出其余项在穿越尺度上的极限。至⑥.6 的其余依赖和⑥.7 累计漂移保持开放。
