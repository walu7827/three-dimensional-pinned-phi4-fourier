# 原法向坐标中的驻点带积分

[第四轮第六节](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)的秩一内区需要二维衰减。[上轮](FIXED_BOX_TYPE.md)已在固定方块上选定有限覆盖，每块有统一法向及图上导数阶数。本轮在原法向坐标中直接估计带状区域，保留端点，只需复振幅的一阶导数。

## 结论及适用范围

沿用[外区证明](OUTER_INTEGRAL.md)中的中心 \(C\)、半径 \(R=4|h|>t^{-1/3}\)、时间 \(\tau=tR^3>1\)、相位 \(F(Y)=f_u(C(u)+RY)/R^3\) 和 \(s=\sqrt{m_0+6}/6\)。方块上的实际振幅为
\[
 W(Y)=a(C(u)+RY)\chi(Y).
\]
[fixed_oscillation_cover](../../lean/SlabHeat3D/FixedBoxIntegrals.lean) 给出与参数无关的覆盖半径和中心。每块可选坐标顺序 \(e,n\)，法向曲率满足 \(1\le8s|F_{nn}|\)。在一段开区间内有光滑图 \(P(x)=o+xe+g(x)n\)，满足 \(F_n(P(x))=0\) 且图落在块内时，取其中闭区间 \([a_0,b_0]\)。若全部 \(P(x)+yn,\ |y|\le r\) 也在块内，[original_strip_bound](../../lean/SlabHeat3D/FixedBoxIntegrals.lean) 证明
\[
 \left|R^2\int_{a_0}^{b_0}\!\int_{-r}^{r}
 e^{-i\tau F(P(x)+yn)} W(P(x)+yn)\,dy\,dx\right|
 \le C(s,r,b_0-a_0)\,A\,t^{-2/3}.
\]
这里 \(A\) 控制上轮局部振幅和两个坐标一阶导数。常数由下文给出，含 \(1/r\)。定理直接估计写出的迭代积分。尚须把整个方块的积分分解成这些区域，并核对换元、边界和截断。

另一路局部估计 [weighted_away_decay](../../lean/SlabHeat3D/PatchIntegrals.lean) 适用于坐标矩形。若整块矩形上 \(|F_n|\ge\delta>0\)，横向长度为 \(\ell\)，法向长度为 \(L\)，振幅及其坐标导数上界分别为 \(A,B\)，则积分至多为
\[
 4\ell(A+LB)/(\tau\delta).
\]
两个定理都验证了迭代积分的外层可积性。

## 一维振荡估计

[IntervalParts](../../lean/SlabHeat3D/IntervalParts.lean) 和 [FirstOscillation](../../lean/SlabHeat3D/FirstOscillation.lean) 对 \(e^{-i\tau f}\) 分部积分。当 \(\tau d|f'|\ge1\) 且 \(f''\ne0\)，倒数导数的变差由两端控制。常振幅积分至多 \(4d\)。

对 \(k\ge2\)，若 \(\tau d^k|f^{(k)}|\ge1\)，在闭区间上取 \(|f^{(k-1)}|\) 的最小点 \(c\)。由中值定理和最小性，
\[
 |x-c|\le2\tau d^k |f^{(k-1)}(x)|.
\]
删去半径 \(2d\) 的中心区，余下至多两段可降一阶，尺度仍为 \(d\)。降到一阶时，所需二阶导数非零已由前一步保证。[DerivativeCut](../../lean/SlabHeat3D/DerivativeCut.lean)、[IntervalCut](../../lean/SlabHeat3D/IntervalCut.lean) 和 [OscillationInduction](../../lean/SlabHeat3D/OscillationInduction.lean) 包括端点最小值和退化成单点的区间。常数满足 \(C_1=4,\ C_{k+1}=2C_k+4\)。

当 \(1\le M|f^{(k)}|\) 时，[weighted_oscillation](../../lean/SlabHeat3D/OscillationScale.lean) 对复振幅 \(w\) 给出
\[
 \left|\int_a^b e^{-i\tau f(x)}w(x)\,dx\right|
 \le C_k M^{1/k}\tau^{-1/k}
 \left(|w(b)|+\int_a^b|w'(x)|\,dx\right).
\]
取原函数从左端点起算，故只剩右端振幅。[OscillationAmplitude](../../lean/SlabHeat3D/OscillationAmplitude.lean) 核对这一点。[GraphOscillation](../../lean/SlabHeat3D/GraphOscillation.lean) 在驻点图及扣除相应线性项的其他等值图上取 \((k,M)=(3,16s)\) 或 \((4,512s)\)。[NormalOscillation](../../lean/SlabHeat3D/NormalOscillation.lean) 在法向直线上取 \((2,8s)\)，也给出上述远离驻点的估计。

[RectangleParts](../../lean/SlabHeat3D/RectangleParts.lean)、[RectangleBound](../../lean/SlabHeat3D/RectangleBound.lean) 和 [SplitOscillation](../../lean/SlabHeat3D/SplitOscillation.lean) 另外证明已分离出纯平方时的矩形积分界。两次分部积分和 Fubini 允许振幅耦合两个坐标，在控制混合导数时得到 \(\tau^{-3/4}\)。直接用于本题还要支付换元与混合导数。下面的证明绕开这两项。

## 只用一阶振幅导数的法向比较

在一条真实法向线上写 \(f(y)=F(P(x)+yn)\)，暂时固定 \(x\)。设
\[
 f'(0)=0,\quad 1\le M|f''|,\quad |f'''|\le D,\quad
 |w|\le A,\quad |w'|\le B,\quad H=f''(0).
\]
记 \(Q(H,r)=\int_{-r}^r e^{-i\tau H y^2/2}\,dy\)。
[stationary_comparison](../../lean/SlabHeat3D/StationaryComparison.lean) 对所有 \(\tau>0,\ r\ge0\) 证明
\[
 \left|\int_{-r}^r e^{-i\tau f(y)}w(y)\,dy-
 Q(H,r)e^{-i\tau f(0)}w(0)\right|\le E\tau^{-2/3},
 \quad E=8M(2A+2rB)+2(B+4MAD).
\]

取 \(d=\tau^{-1/3}\)。[StationarySlope](../../lean/SlabHeat3D/StationarySlope.lean) 用中值定理给出 \(|y|\le M|f'(y)|\) 和 \(|f'(y)-Hy|\le Dy^2\)。在 \(|y|\ge d\) 两侧分别对原波和二次波用一阶估计，费用合计至多 \(8M(2A+2rB)d^2\)。

中心区的关键是把原波和二次波的差写成二次波乘
\[
 u(y)=e^{-i\tau(f(y)-Hy^2/2)}w(y)-e^{-i\tau f(0)}w(0).
\]
[FrozenWeight](../../lean/SlabHeat3D/FrozenWeight.lean) 验证 \(u(0)=0\) 和 \(|u'|\le B+AD\tau y^2\)。在每侧从外端点 \(z=\pm\min(r,d)\) 开始取二次波的原函数 \(P_z\)。由 [QuadraticTail](../../lean/SlabHeat3D/QuadraticTail.lean)
\[
 |P_z(y)|\le d,\qquad \tau |y|\,|P_z(y)|\le4M .
\]
分部积分后两端分别由 \(u(0)=0\) 和 \(P_z(z)=0\) 消去。于是 \(|u'P_z|\le(B+4MAD)d\)，积分再得一个 \(d\)。[AnchoredParts](../../lean/SlabHeat3D/AnchoredParts.lean)、[FrozenIntegral](../../lean/SlabHeat3D/FrozenIntegral.lean)、[FourIntervals](../../lean/SlabHeat3D/FourIntervals.lean) 处理两侧和全部拼接，包括 \(r<d\)。

[PatchStationary](../../lean/SlabHeat3D/PatchStationary.lean) 在实际缩放相位上给出 \(M=8s,\ D=2/s\)。这里直接计算相位导数，无需对法向逆映射求导。

## 沿图积分时如何保留变化的曲率

写 \(H(x)=F_{nn}(P(x))\)。在同一连通区间取一个带号常数 \(m\)，满足 \(|m|=M,\ mH(x)\ge1\)。这里 \(m\) 只是辅助乘数，与物理质量无关。设 \(p(x)=\sqrt{mH(x)}\)。[CommonQuadratic](../../lean/SlabHeat3D/CommonQuadratic.lean) 先精确伸缩，再对新增的两段尾部使用一阶估计，得到
\[
 Q(H(x),r)=p(x)^{-1} Q(1/m,r)+E_x,\qquad
 |E_x|\le8M/(\tau r),\qquad
 |Q(1/m,r)|\le12\sqrt M\,\tau^{-1/2}.
\]
整个证明只用有限区间，保留截断误差。不能直接对一个随 \(x\) 快速改变端点相位的积分套用图上振幅估计。

[GraphCurvature](../../lean/SlabHeat3D/GraphCurvature.lean) 从等值图方程得到 \(|g'|\le24\)。对 \(H\) 沿 \(e+g'n\) 求导，由统一三阶比较得 \(|H'|\le26/s\)。若图上振幅 \(w(x,0)\) 的导数上界为 \(C\)，则 [CurvatureWeight](../../lean/SlabHeat3D/CurvatureWeight.lean) 给出
\[
 |p^{-1}w(x,0)|\le A,\qquad
 |(p^{-1}w(x,0))'|\le C+M(26/s)A.
\]
[StationaryStrip](../../lean/SlabHeat3D/StationaryStrip.lean) 核对逐线误差与外层可积性。[StripLeadingTerm](../../lean/SlabHeat3D/StripLeadingTerm.lean) 将共同二次积分乘图上三阶或四阶估计。令
\[
 S=12\bigl(28(16s)^{1/3}+60(512s)^{1/4}\bigr),\qquad
 L=S\sqrt M\,[A+\ell(C+M(26/s)A)].
\]
主项至多 \(L\tau^{-3/4}\)。当 \(\tau\ge1\)，[StripDecay](../../lean/SlabHeat3D/StripDecay.lean) 得到全带上界
\[
 \underbrace{\bigl[L+\ell(E+8MA/r)\bigr]}_{
 \operatorname{stripCost}(s,r,\ell,A,B,C)}
 \,\tau^{-2/3}.
\]
其中 \(B\) 是法向振幅导数上界，\(\ell=b_0-a_0\)。

## 返回原积分与未付条件

[ZoomWeight](../../lean/SlabHeat3D/ZoomWeight.lean) 在 \(0<R\le1\) 时证明，真实乘积振幅的大小至多 \(A\)，坐标导数至多 \(KA\)，其中 \(K\) 只依赖固定截断。中心高度在参考点为零，缩小参数邻域即可保证半径上界。[StripWeight](../../lean/SlabHeat3D/StripWeight.lean) 用图的斜率界将图上导数控制为 \(25KA\)。代入
\[
 R^2\tau^{-2/3}=t^{-2/3}
\]
后，开头的常数就是 \(\operatorname{stripCost}(s,r,\ell,1,K,25K)\)。

**尚未闭合的几何步骤。** 上轮给出的图是逐点局部图。还需在实际方块上构造可求和的分解，确定哪些区域有足够长的驻点图和可用的正带宽，哪些区域有统一的法向梯度下界。必须核对方块边缘、图的延拓、支集、换元、区间数量以及新截断带来的导数，并计入 \(1/r\) 与 \(1/\delta\)。本轮没有证明任意给定块本身就是这样一条带，也没有假设每一点都是法向驻点。

因此尚未得到整个固定方块积分的目标衰减。回到原三角度核还需横向积分、Jacobian 和实际振幅接合、秩二及其他驻点和全局覆盖。式 (26)、真实非线性输运及⑥.7 仍开放。

## 后续接合

[完整二维积分](PLANAR_DECAY.md)已构造统一宽度的驻点图和非驻点矩形，处理有限覆盖的重叠、换元和方块边缘。原振幅保持一阶预算。原截断下的整方块结论见 [whole_box_decay](../../lean/SlabHeat3D/PlanarDecay.lean)。
