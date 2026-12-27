# 从原板两条竖线到式 (34) 的整圆积分

[第四轮](../rounds/ROUND4_REFLECTED_PROPAGATION.md)的式 (26) 要控制未截短 Hartree 位置协方差。继[时间反演和共同选参](TIME_INVERSION_AND_BANDS.md)之后，Lean 已将主项写成只含实角度、两个时间符号和有限横模之和的普通积分。这里给出可以直接代回的式子，以及距离三维色散估计还差哪一步。

## 代回原模型的结果

固定钉扎强度 \(\nu>0\)、穿越窗系数 \(B\ge0\)，沿用单位弹簧、两端原阻尼和截止半径 \(\lfloor n/5\rfloor\)。对第 \(k\) 个横模，令
\[
 \omega=\sqrt{d_k+2-2\cos\theta},\qquad
 \rho=e^{i\theta},\qquad z_\sigma=i\sigma\omega,\quad \sigma=\pm1.
\]
\(d_k\) 包含自洽周期背景质量和横向符号。\(G^{[J]}_k(z,\rho)\) 是保留往返次数 \(p=0,\ldots,J-1\) 的完整法向矩阵元，按接收点和源点取值。令 \(P\) 表示带原格点相位和 \(M^{-2}\) 的有限横模合成。实际代回的主项为
\[
 S_J(t)=P\left[
 \frac1{2\pi}\int_{-\pi}^{\pi}
 \sum_{\sigma=\pm1}
 \frac{e^{i\sigma t\omega}}{2\omega^2}
 (\rho^{-1}-\rho)G^{[J]}_k(z_\sigma,\rho)\,d\theta
 \right].
\]
[原板整圆重建](../../lean/SlabHeat3D/HartreeCircleReading.lean)证明，存在正数 \(\eta,E,c,D,K\) 和整数 \(J>0,N\)，使得 \(n\ge N\)、任意正横周期 \(M\)、\(0\le\epsilon\le E\)、任意格点对及 \(0\le t\le Bn\) 上都有
\[
 |[E^{qq}(t)H_*^{-1}]_{ji}-S_J(t)|
 \le D e^{-cn}+K e^{-\eta t}.
\]
左侧读数使用未截短的 Hartree 刚度。右侧主项已无复轮廓待选。[加权误差定理](../../lean/SlabHeat3D/WeightedCircleError.lean)给出同一类参数选择下的尺寸一致界
\[
 (1+t)^{7/6}|[E^{qq}(t)H_*^{-1}]_{ji}-S_J(t)|\le C.
\]
该结论允许把 (26) 的剩余工作集中到 \(S_J\) 上。它没有给出 \(S_J\) 本身的同权界，也没有把非线性演化替换为 Hartree 演化。

## 两个半矩形和零频项

取 \(G=P[G^{[J]}]\)，\(F(z)=-e^{zt}G(z)\)。[两岸延拓](../../lean/SlabHeat3D/SlitTrace.lean)先在两个半条带内分别处理
\[
 H(z)=\frac{F(z)-F(0)}{z},\qquad H(0)=F'(0).
\]
靠近零点时钉扎给出谱隙。对虚轴上其余点，先证明从对应开半条带到该点的极限，再用连续延拓定理取得闭半矩形上的连续性。位于带边的双根取完整有限核的零极限。各横模可以有重叠的谱带，延拓逐模完成后再作有限和。

[半条带积分](../../lean/SlabHeat3D/HalfStripIntegral.lean)对左右两个闭矩形各用一次 Cauchy–Goursat。固定板、时间和宽度，令共同高度趋于无穷。此处直接复用[高频有限核极限](../../lean/SlabHeat3D/HorizontalMirrorEdges.lean)，对减去常数后的 \(H\) 重新控制水平边。只要求同一矩形的两条竖边之差收敛。

[极点配对](../../lean/SlabHeat3D/VerticalPoleMass.lean)在有限高度先相减。两边均向上参数化，故
\[
 \frac1{\eta+iy}-\frac1{-\eta+iy}=\frac{2\eta}{\eta^2+y^2}.
\]
右侧在整轴的积分为 \(2\pi\)。从 \(H\) 恢复 \(F/z\) 时得到 \(2\pi F(0)=-2\pi G(0)\)。这也独立核对了上一节零频小圆的方向。单独的两条极点线没有被当作绝对可积函数。

[带号移线](../../lean/SlabHeat3D/SignedSlitIntegral.lean)及[归一化反演](../../lean/SlabHeat3D/InversionByBanks.lean)于是把 \(G(0)+I_{-\eta}-I_\eta\) 精确写成
\[
 \frac1{2\pi}\int_{\mathbb R}
 \frac{-e^{iyt}}{iy}\bigl(G_R(iy)-G_L(iy)\bigr)\,dy .
\]
零点的跳跃密度取零。两岸在带外相同，整条密度连续且有紧支撑。[实际格点恒等式](../../lean/SlabHeat3D/PhysicalSlitInversion.lean)将这一步与原线上的绝对可积性、静态抵消和时间误差放在同一组参数下。

## 从两岸换到整圆

在正谱带内，右岸取 \(\rho^{-1}\)，左岸取 \(\rho\)。负谱带交换两岸。这里先取 \(0<\theta<\pi\)。[根的方向](../../lean/SlabHeat3D/PhysicalSlitTrace.lean)使用趋近点的实部与虚部乘积的符号，因而适用于整个开半条带的趋近路径。[格点迹](../../lean/SlabHeat3D/SiteSlitBanks.lean)保留了各模不同的 \(d_k\)。

[频率换元](../../lean/SlabHeat3D/BandFrequencyChange.lean)先把负带反射到正带，再用 \(d\omega/d\theta=\sin\theta/\omega\)。[两岸配对](../../lean/SlabHeat3D/AngularBankPair.lean)同时处理负带的方向与 \(1/(iy)\) 的符号。由 \(\rho^{-1}-\rho=-2i\sin\theta\)，两个半圆合并后恰得 \(1/(2\omega^2)\)。[单模支撑](../../lean/SlabHeat3D/ModeSlitDensity.lean)和[整圆连续性](../../lean/SlabHeat3D/PhysicalModeCircle.lean)保证换元和有限合成中的积分均有通常意义。没有除以带边的 \(\sin\theta\)。

[原式检查](../../lean/PhysicalStatementChecks.lean)单独输入式 (33) 的零长度单位振幅直达项，得到 \(\cos(t\omega)/\omega^2\)。还检查了两个掠射角的完整角密度，以及明确写出两种时间符号、格点相位和归一化的加权误差。

## 还需要分离哪些相位

[往返展开](../../lean/SlabHeat3D/RoundTripAngles.lean)对实际有限和给出式 (34) 的第一层相位。设 \(l\le r\) 为两个法向位置，\(w_j=\rho^j u_j\) 为按物理格点编号的缩放传递列，\(A,B_*\) 为端面系数。第 \(p\) 项的长度和剩余系数为
\[
 L_p=r-l+2np,\qquad
 a_p=\frac{(1-\rho^2)^2w_l w_{n-r}}{A^2}
       \left(\frac{B_*}{A}\right)^{2p}.
\]
被积项就是 \(e^{i(L_p\theta+\sigma t\omega)}a_p/(2\omega^2)\)。该恒等式在双根也成立。它仍把传递列内的其他长度保留在 \(a_p\) 中，不能据此声称它对尺寸有一致的光滑性。

[后续的四路径分解](ANGULAR_PATHS.md)已经把这些长度从系数中分离。同半板时穿过远端层的部分用两支波的归一化递推处理。所得三个角的周期振幅满足各阶复方向导数界。[有限横周期的像和及远像误差](TRANSVERSE_IMAGES.md)也已接合。尚须处理带质量参数的三维色散 (35)，再返回 (26) 和原四顶点项。
