# ① 穿越时间所需的增长阶估计

按 [R21 第二节](../rounds/ROUND21_MACRO_DENSITY.md#L32-L49) 及其引用核对。纸面目标是在
$\epsilon\exp(C(J+1)^4)\le 1/10$ 时，对最高次数 $J$ 统一证明
[R20 (173)–(176)](../rounds/ROUND20_TRUE_ENDPOINT.md) 的预算 $\exp(C(J+1)^4)$。
[R21 第四节](../rounds/ROUND21_MACRO_DENSITY.md#L82) 最后代入 $J=2k+4=O(\log\log n)$。
这保留了次数与尺寸的关系。任意有限标签数的恒等式本身不能推出这个预算。

**进度入口。** ①的当前进度和其余五行见[六阶段总图](PROOF_MAP.md#本轮按六阶段核对)。本节以下按验证顺序记录，各处待办对应当时的证明位置。

**早期验证范围。** 在上述预算内已验证正阶输入的 [R20 (176) 完整估计](../../lean/SlabHeat3D/FullGradeComparison.lean)。现已证明 (177)、(183) 从任意二次系数出发的两条迭代界，并将其[代回 (176)](../../lean/SlabHeat3D/LayerGradeError.lean)。由 (178) 的真实源等式和 (184)，已按第四节选层得到 (185)，并在明确的输入条件下证明 (182)、(186)。已接上 (181) 的时间密度，按第五节得到 (187)–(189)、弱极限表示和固定有限合并估计。已按 R13 (111) 和 R15 (130) 将[矩阵和标签公式](../../lean/SlabHeat3D/LabelledDensity.lean)代入上述密度。现已从原谐轨道补上 [R9 的任意阶 Wick 传播](../../lean/SlabHeat3D/ConditionalWick.lean)。已从原力识别[逐时](../../lean/SlabHeat3D/HarmonicSixthProjection.lean)和[积分后](../../lean/SlabHeat3D/IntegratedSixthProjection.lean)的六次谐投影，接到第一层真实读数的系数。[R12 的帧量化](../../lean/SlabHeat3D/PacketQuantization.lean)已在任意归一周期包络与连续测试上接入体内输入。现已核对原包络的归一化、[体内向量比较](../../lean/SlabHeat3D/PhysicalEnvelope.lean)及[固定法向平移](../../lean/SlabHeat3D/NormalTranslation.lean)。已证[固定矩阵三角多项式的作用](../../lean/SlabHeat3D/PolynomialPacketAction.lean)和两极化求和的逐点计算。已将单元积分代回，完成 [R12 投影前矩阵与有限平移的 HS 比较](../../lean/SlabHeat3D/BranchPolynomial.lean)。仍缺端面传播、逼近、投影后符号识别、时钟、传播镜像、四次返回和真实替换等依赖。后文的历史待办以[所选路径](PROOF_MAP.md)为准。

## 第 1 步已验证统一矩、乘积估计和 R7 辅助流协方差界

[R7 第二节](../rounds/ROUND7_STATIC_GIBBS.md#L29-L49) 固定自洽的 $c$，令
$W_i=q_i^4/4-3c_iq_i^2/2$，势能为 $U_H+h\epsilon\sum_i W_i$。
[插值密度](../../lean/SlabHeat3D/StaticInterpolation.lean)、[归一化](../../lean/SlabHeat3D/StaticNormalization.lean)
和[谐端](../../lean/SlabHeat3D/StaticHarmonic.lean)已验证。$h=0$ 是相同能量根的参考律，
$h=1$ 是原相空间 Gibbs 律。自洽构造沿用 $\nu>0,g\ge0,\epsilon\ge0,3\epsilon<\nu^4$。
以下单点矩与乘积估计对任意逐点非负的 $c$ 成立，无需自洽或小量条件。

### 插值上的单点矩

[相空间分部](../../lean/SlabHeat3D/StaticParts.lean)保留每个 $h$ 自己的配分函数。
[插值力](../../lean/SlabHeat3D/StaticScore.lean)的位置分量为
$(Kq)_i+3(1-h)\epsilon c_iq_i+h\epsilon q_i^3$，动量分量为 $p_i$。
这里 $K$ 是裸刚度。对 $m\ge1$ 取 $2m$ 次矩最大的格点 $i$，用 $q_i^{2m-1}$ 作测试。
后两项乘测试后非负。[等指数 Hölder](../../lean/SlabHeat3D/EqualExponent.lean)使列
$V_j=\mathbb E_h[q_i^{2m-1}q_j]$ 也在 $i$ 取最大值。对 $-V$ 应用原板最小值原理，
[得到 R7 的递推](../../lean/SlabHeat3D/StaticMaximum.lean)
$$
 \nu^2\max_j\mathbb E_h q_j^{2m}\le (2m-1)\mathbb E_h q_i^{2m-2}.
$$
[各偶次矩](../../lean/SlabHeat3D/StaticEvenMoments.lean)中，位置矩至多为 $(2m-1)!!/\nu^{2m}$，动量矩恰为 $(2m-1)!!$。
后者由相同密度的动量分部得到，本项只使用单点矩。
[实数指数](../../lean/SlabHeat3D/StaticRealMoments.lean)取 $m=\lceil p\rceil$，
证明可积性并给出对所有 $p\ge1$、板、格点和 $0\le h\le1$ 一致的
$$
 \|q_i\|_p+\|p_i\|_p\le 4\sqrt{5(1+\nu^{-2})}\sqrt p .
$$

### 子集、重复格点和两组支撑

[单点测试](../../lean/SlabHeat3D/SiteTests.lean)用 $R_i=\max(1,|q_i|,|p_i|)$
控制函数和一阶导数。函数上界为 $D R_i^4$，沿 $v$ 的导数另乘
$|v_i^q|+|v_i^p|$。[四次以内多项式](../../lean/SlabHeat3D/LocalQuartics.lean)
可取 $D$ 为系数绝对和的四倍，固定单项式基时由系数上界统一控制。
对自洽 $W_i$ 可取 $1+6/\nu^2$。[两次插入](../../lean/SlabHeat3D/StaticRankCluster.lean)
共用两种预算的最大值，阶数按实际标签总数计算。

对总共 $r$ 个标签，令
$$
 B_r=3D\big[(1+\nu^{-2})(8r+1)\big]^2.
$$
[单标签偶矩](../../lean/SlabHeat3D/SiteTestMoments.lean)配合 Hölder，
给出[任意子集](../../lean/SlabHeat3D/SubsetSquares.lean) $u$ 的乘积二范数和期望的绝对值均至多 $B_r^{|u|}$。
[逐标签微分](../../lean/SlabHeat3D/MarkedDerivative.lean)保留每次出现。
若 $m_u(i)$ 是 $i$ 在 $u$ 中的出现次数，[位置及动量偏导的二范数](../../lean/SlabHeat3D/SubsetGradients.lean)
各至多 $m_u(i) B_r^{|u|}$，空集与支撑外也成立。

### R4 证明 (28) 所用的自由板行和已验证

按 [R4 第二节](../rounds/ROUND4_REFLECTED_PROPAGATION.md#L33-L40) 展开。令
$H=K+3\epsilon\,\mathrm{diag}(v)$，$v_i\ge0$，$L_i=\nu^2+3\epsilon v_i+6g$，
$D_*=\mathrm{diag}(1/L_i)$，$T=1-D_*H$。
[板距离](../../lean/SlabHeat3D/SlabDistance.lean)等于法向差的绝对值加两条横向的最短周期距离。
[最短路证明](../../lean/SlabHeat3D/SlabPaths.lean)只用原板的键。
由[刚度的行和、符号与支撑](../../lean/SlabHeat3D/SlabStiffnessRows.lean)，
[一步矩阵](../../lean/SlabHeat3D/SlabGreenStep.lean)非负，至多跨一条键，行和为
$6g/L_i\le6g/(\nu^2+6g)$。在原文参数下即 $6/7$ 的上界。
自由端缺少的方向留在对角线上，横向短周期的重边和自环按原模型计算。

取 $a=\log(1+\nu^2/(1+6g))>0$，$q=6g e^a/(\nu^2+6g)<1$。
按[加权行和乘法](../../lean/SlabHeat3D/WeightedRows.lean)和[有限展开](../../lean/SlabHeat3D/WeightedNeumann.lean)，
$$H^{-1}=\sum_{\ell<k}T^\ell D_*+T^k H^{-1}.$$
先在每块固定板上令 $k\to\infty$。余项由 $q^k$ 乘该板逆矩阵全部加权行和控制。
留下的[一致估计](../../lean/SlabHeat3D/SlabWeightedGreen.lean)为
$$\sum_j (H^{-1})_{ij}e^{a d(i,j)}\le C=\frac{1}{(\nu^2+6g)(1-q)}.$$
取零增量就得到这里需要的 $K^{-1}$ 估计。本步只处理 (28) 证明中的自由板行和。

[支撑计数](../../lean/SlabHeat3D/SupportPairs.lean)和[两组界](../../lean/SlabHeat3D/StaticPairBound.lean)
使用 R7 的梯度协方差不等式。它以 $K^{-1}_{ij}$ 配对位置偏导二范数，以
$\delta_{ij}$ 配对动量偏导二范数。因此相距至少 $L$ 的两组乘积的协方差绝对值至多
$(C+1)r^2 e^{-aL}B_r^{|u|+|v|}$。其中 $r^2$ 来自对两个标签的计数，未乘体积。

### R7 证明 (58) 时的辅助梯度流

[R7 第二节](../rounds/ROUND7_STATIC_GIBBS.md#L46)只在静态证明中使用全相空间扩散。
记 $H_h=U_h+|p|^2/2$，$X_s^w(x)$ 为初态 $x$、连续加性驱动 $w$、漂移
$b=-\nabla H_h$ 的轨道。生成元 $\Delta+b\cdot\nabla$ 对应所有位置及动量坐标上独立的
$\sqrt 2$ 倍标准布朗运动。以下逐路径结果允许任意连续驱动。原板仍只在两面接浴。

**轨道与初值微分已验证。** [实际漂移](../../lean/SlabHeat3D/GradientDrift.lean)来自同一插值密度。
先用光滑截断求解。令 $z_s=x+w_s-w_0$，$B=\sup_{s\le L}\|b(z_s)\|_\infty$。
[极值比较](../../lean/SlabHeat3D/GradientBarrier.lean)给出
$\|X_s-z_s\|_\infty\le(B+1)s$。该界与截断半径无关，因此在每个有限区间
[可撤去轨道截断](../../lean/SlabHeat3D/GradientExistence.lean)。
[多项式漂移](../../lean/SlabHeat3D/GradientCurve.lean)在连续记录空间光滑。
[积分方程](../../lean/SlabHeat3D/GradientInput.lean)对每个输入唯一可解，线性化由已有的 Volterra 逆解出。
由此[初值导数](../../lean/SlabHeat3D/GradientPath.lean)存在且满足实际变分方程。

**逐元比较与时间核已验证。** 位置变分的额外对角耗散是
$3(1-h)\epsilon c_i+3h\epsilon q_i(s)^2\ge0$。
[时空最小值原理](../../lean/SlabHeat3D/SlabParabolic.lean)保留闭区间右端点，
[正比较](../../lean/SlabHeat3D/SlabHeatOrder.lean)和[裸热核](../../lean/SlabHeat3D/BareHeatKernel.lean)
给出[实际初值导数](../../lean/SlabHeat3D/GradientComparison.lean)
$$
 0\le (J_s^{qq})_{ij}\le(e^{-sK})_{ij},\qquad
 J_s^{qp}=J_s^{pq}=0,\qquad J_s^{pp}=e^{-s}I.
$$
裸热核逐元至多 $e^{-\nu^2s}$。用 $-K^{-1}e^{-sK}$ 作原函数，
[半轴积分](../../lean/SlabHeat3D/IntegratedBareHeat.lean)逐元等于 $K^{-1}$。

**混合如何使用下文证明的平稳性。** [同噪声耦合](../../lean/SlabHeat3D/GradientCoupling.lean)
用两轨道的割线系数，位置差与动量差的最大范数分别按 $e^{-\nu^2s}$、$e^{-s}$ 收缩。
若从 $\mu_h$ 独立于驱动取初值后各时刻仍有分布 $\mu_h$，
则再取一个独立初值并共用驱动。[多项式控制](../../lean/SlabHeat3D/GradientMixCost.lean)
与[耦合估计](../../lean/SlabHeat3D/GradientMixing.lean)推出
$$
 |\mathbb E[f(X_s)l(X_0)]-\mu_h(f)\mu_h(l)|
 \le C_{f,l,\mathrm{slab}} (e^{-\nu^2s}+e^{-s}).
$$
此处先固定板令辅助时间趋于无穷。该常数不会进入空间界。

**布朗驱动、重启和支配已验证。** [取每个相坐标独立的实布朗运动](../../lean/SlabHeat3D/GradientNoise.lean)，
令 $w_s=\sqrt2 B_s$，初值 $x\sim\mu_h$ 与驱动独立。写 $Y_s(x,w)=X_s^w(x)$。
[过去的整段记录与未来增量独立](../../lean/SlabHeat3D/GradientFresh.lean)。
[重启](../../lean/SlabHeat3D/GradientRestart.lean)保留初始权重 $l(x)$。对固定 $u,t\ge0$ 和独立副本 $w'$，
[相关函数](../../lean/SlabHeat3D/GradientTransition.lean)满足
$$
 C(t+u)=\mathbb E[f(Y_{t+u}(x,w))l(x)]
       =\mathbb E[F_t(Y_u(x,w))l(x)],\qquad F_t(y)=f(Y_t(y,w')) .
$$
[布朗上确界](../../lean/SlabHeat3D/GradientMaximum.lean)的矩只复用一维实布朗坐标的既有估计。
[轨道矩](../../lean/SlabHeat3D/GradientPathMoments.lean)同时覆盖有限窗和初值球，允许球半径随机且有所有矩。
据此[证明](../../lean/SlabHeat3D/GradientCorrelation.lean)对缓增光滑的 $f,l$，$C(t)$ 和
$D(t)=\mathbb E[\nabla F_t(x)\cdot\nabla l(x)]$ 在闭时间窗连续。以上均未用平稳性。

**生成元的漂移项已验证。** 记 $V_u=x+w_u-w_0$。
[逐路径](../../lean/SlabHeat3D/GradientDriftLimit.lean)利用 $Y_u-V_u$ 在零点的右导数是 $b(x)$。
[对短时位移和后续测试作一致估计](../../lean/SlabHeat3D/GradientShortBounds.lean)，
[在期望中取极限](../../lean/SlabHeat3D/GradientDriftAverage.lean)得到
$$
 \lim_{u\downarrow0}\frac{\mathbb E[(F_t(Y_u)-F_t(V_u))l(x)]}{u}
   =B(t),\qquad B(t)=\mathbb E[l(x)\,\nabla F_t(x)\cdot b(x)] .
$$
[精确换元](../../lean/SlabHeat3D/GradientGaussianStep.lean)给出
$G_t(u)=\mathbb E[F_t(V_u)l(x)]=\mathbb E[F_t(x+\sqrt{2u}\,Z)l(x)]$，
其中 $Z$ 的所有位置、动量分量都是相互独立的标准正态，并与 $x,w'$ 独立。等式包含 $u=0$。

**拉普拉斯项的弱极限已验证。** 以下展开原文对相关函数求导所需的分部。固定 $t$，
记 $A(r)=\mathbb E[F_t(x+rZ)l(x)]$，故 $G_t(u)=A(\sqrt{2u})$。
令 $R_l(x)[z]=D_xl[z]-l(x)D_xH_h[z]$。对 $|r|<1$，
[求导并分部](../../lean/SlabHeat3D/HeatShiftParts.lean)得到
$$
 A'(r)=\mathbb E[D_xF_t(x+rZ)[Z]\,l(x)]
       =-\mathbb E[F_t(x+rZ)R_l(x)[Z]] .
$$
这里先固定板与时间。[一致支配](../../lean/SlabHeat3D/HeatTransportBounds.lean)在半径
$\|x\|+\|Z\|$ 的初值球上控制轨道，结合收缩对初值导数的界。
由此可对振幅求导并使用 Fubini。[整空间分部](../../lean/SlabHeat3D/HeatStaticParts.lean)
在原来的 $x$ 上作用于 $l e^{-H_h}$。对几乎每个固定的 $Z,w'$，
[三项可积性](../../lean/SlabHeat3D/HeatSections.lean)覆盖两函数的乘积及分别对其中一个求导的乘积，
足以处理无穷远边界。没有假设 $F_t$ 是多项式。

由[所有相坐标的高斯矩](../../lean/SlabHeat3D/PhaseNormals.lean)，$A'(0)=0$。
对分部后的右端再求一次导数，只用 $F_t$ 的一阶微分。
[单位协方差收缩](../../lean/SlabHeat3D/HeatTrace.lean)和[积分换序](../../lean/SlabHeat3D/HeatScoreAverage.lean)给出
$$
 A''(0)=-\mathbb E[D_xF_t(x)[Z]R_l(x)[Z]]=-D(t)-B(t).
$$
此处用 $b=-\nabla H_h$，故漂移项带负号。
[从振幅回到热时间](../../lean/SlabHeat3D/HeatAmplitude.lean)，分母是 $r^2/2$，从而
$$
 \lim_{u\downarrow0}\frac{G_t(u)-G_t(0)}u=-D(t)-B(t).
$$
[gradient_heat_limit](../../lean/SlabHeat3D/StaticGradientBound.lean)证明了上一轮保留的 GradientHeatLimit。

**平稳性和协方差恒等式已验证。** 漂移项相消，故 $C'_+(t)=-D(t)$。
[闭窗积分](../../lean/SlabHeat3D/GradientDerivative.lean)得
$$
 \mu_h(fl)-\mathbb E[f(Y_L)l(x)]=\int_0^L D(t)\,dt .
$$
取 $l=1$，右侧为零。[特征函数判别](../../lean/SlabHeat3D/StaticLawTests.lean)
和轨道在不同时间窗上的一致性[推出平稳性](../../lean/SlabHeat3D/GradientInvariance.lean)。
于是可用[逐路径链式法则](../../lean/SlabHeat3D/GradientPair.lean)、
[平稳边缘上的 Cauchy–Schwarz](../../lean/SlabHeat3D/GradientStationary.lean)、
[时间费用](../../lean/SlabHeat3D/GradientTimeCost.lean)和[有限窗估计](../../lean/SlabHeat3D/GradientWindow.lean)
得到与 $L$ 无关的上界。[令整数窗长趋于无穷](../../lean/SlabHeat3D/GradientCovariance.lean)
推出所需的[梯度协方差不等式](../../lean/SlabHeat3D/StaticGradientBound.lean)。

原文的半轴等式也已逐式验证。令 $T_t f(x)=\mathbb E_{w'}F_t(x)$。
[对初值球使用支配微分](../../lean/SlabHeat3D/StaticSemigroup.lean)，得到
$D_xT_t f=\mathbb E_{w'}D_x F_t$。[逐元可积时间核](../../lean/SlabHeat3D/StaticTimeIntegral.lean)
控制时间尾。[半群协方差恒等式](../../lean/SlabHeat3D/StaticCovarianceIdentity.lean)给出
$$
 \operatorname{Cov}_{\mu_h}(f,l)=
 \int_0^\infty\mu_h(\nabla T_t f\cdot\nabla l)\,dt
$$
及时间被积函数的绝对可积性。平稳、上述恒等式和梯度协方差界均已消去辅助假设。
这些是静态证明所需的结论。这里没有单独断言任意可测测试的半群可逆性。

## 第 2 步已验证任意标签数的分组消去、插值微分与绝对求和

- [矩分拆](../../lean/SlabHeat3D/MomentPartitions.lean)按出现位置给标签。不同标签可取同一观测量。
  分拆数至多 $r^r$，系数为 $(-1)^{b-1}(b-1)!$，其中 $b$ 是块数。
  [逐块相减](../../lean/SlabHeat3D/CumulantDifference.lean)用各块大小之和 $r$ 计误差。
- [两组独立替换](../../lean/SlabHeat3D/IndependentCumulant.lean)将每个子集矩换为两侧限制矩之积，
  证明混合累积量严格为零。其代数依据是[带标记块的分拆](../../lean/SlabHeat3D/MarkedPartition.lean)、
  [子集乘积](../../lean/SlabHeat3D/SubsetProduct.lean)和[逆元恒等式](../../lean/SlabHeat3D/MomentReciprocal.lean)。
- [按距离分组](../../lean/SlabHeat3D/DiameterSplit.lean)和[累积量界](../../lean/SlabHeat3D/CumulantClustering.lean)
  适用于任意两个不同标签 $x,y$，可选直径端点，允许直径为零。
  若每个子集矩的绝对值至多 $B^{|t|}$，相距至少 $L$ 的两组子集乘积协方差绝对值至多
  $D_0 e^{-aL}B^{|u|+|v|}$，则
  $$|\kappa_h|\le r^r r!\,r\,D_0 B^r\exp(-a d(x,y)/r).$$
  [static_cumulant_cluster](../../lean/SlabHeat3D/StaticCumulant.lean) 已将此步应用到真实插值矩，明确保留上述两个假设。
- [闭区间积分微分](../../lean/SlabHeat3D/ClosedIntervalIntegral.lean)控制差商，
  [未归一化积分](../../lean/SlabHeat3D/StaticDerivative.lean)和[商的导数](../../lean/SlabHeat3D/StaticMomentDerivative.lean)
  给出真实协方差。再按[标记插入](../../lean/SlabHeat3D/CumulantInsertion.lean)和[矩分拆微分](../../lean/SlabHeat3D/MomentDifferentiation.lean)得到 R7 (58) 的导数式。
  [重标记](../../lean/SlabHeat3D/CumulantLabels.lean)和 [hartree_cumulant_variations](../../lean/SlabHeat3D/HartreeVariations.lean)
  在同一路径上证明，对任意非空有限组不随 $h$ 变化的缓增光滑测试 $P$，
  $$\partial_h\kappa_h(P)=-\epsilon\sum_i\kappa_h(P,W_i),\qquad
    \partial_h^2\kappa_h(P)=\epsilon^2\sum_{i,j}\kappa_h(P,W_i,W_j).$$
  Lean 对原函数和显式一阶导数分别给出闭区间内导数，端点为单侧。两个新增标签来自不同副本，$i=j$ 的项完整保留。

[代回任意阶累积量](../../lean/SlabHeat3D/StaticRankCluster.lean)已消去上面单独假设的子集矩及两组界。
代入第 1 步的自由板行和及已证明的 R7 梯度协方差界。取 $B=B_r$ 和 $D_0=(C+1)r^2$，
[合并次数费用](../../lean/SlabHeat3D/RankCost.lean)后得到
$$
 |\kappa_h|\le (A r^7)^r e^{-a d(x,y)/r},\qquad
 A=(C+1)3D[9(1+\nu^{-2})]^2 .
$$
这里的 $A=A(D)$ 只记静态上界系数。

### 固定一个标签后的绝对求和

[选取距该标签最远的点](../../lean/SlabHeat3D/SlabRankDecay.lean)，用最大距离控制到固定点的距离之和除以 $r$。
于是每个自由位置可分到指数率 $a/r^2$。
[三维格点求和](../../lean/SlabHeat3D/SlabExponentialSum.lean)把三个坐标分别单射到整数，
每个位置的费用至多 $[2(1+r^2/a)]^3$。
[对所有赋值求和](../../lean/SlabHeat3D/AnchoredSum.lean)允许不同标签重合。
[一次与两次插入](../../lean/SlabHeat3D/InsertedDecay.lean)、
[位置重排](../../lean/SlabHeat3D/InsertedSums.lean)和[绝对和](../../lean/SlabHeat3D/PinnedCumulantSums.lean)
把绝对值放在新增位置的求和之内，保留 $i=j$。按[次数合并](../../lean/SlabHeat3D/SummedRankCost.lean)
可取 $A'(D)=A(D)[2(1+1/a)]^3$。

在前述自洽插值上，固定原来的 $m\ge2$ 个标签中的一个位置。令 $z$ 遍历其余位置的全部赋值。
每个赋值可选满足同一 [SiteTest](../../lean/SlabHeat3D/SiteTests.lean) 界 $D$ 且不随 $h$ 改变的测试。
对每个 $h\in[0,1]$，[static_pinned_variations](../../lean/SlabHeat3D/StaticRankBounds.lean) 给出
$$
 \sum_z |\partial_h^p\kappa_h(P(z))|
 \le \epsilon^p\big(A'(D_p)\,r^{13}\big)^r,\qquad
 p=0,1,2,\quad r=m+p,
$$
其中 $D_0=D$，$D_1=D_2=\max(D,1+6/\nu^2)$，端点取单侧导数。
这里 $p$ 只数插值微分，$m$ 可随板尺寸增长。位置和已包含所有新增点。
[分量选择](../../lean/SlabHeat3D/SlotComponentSum.lean)将每个自由标签的取值拆成格点和位置或动量选择。
插入点只取位置，故额外选择数为 $2^{m-1}\le 2^r$。
[全坐标绝对和](../../lean/SlabHeat3D/SlotCumulantBounds.lean)只需将 $A'$ 换成 $2A'$，
也给出了绝对值放在一次和两次插入求和内部的估计。
以上覆盖 R21 所用的单点测试类，包括系数一致有界的至多四次多项式。
未将这一次数限制推广到 R7 另述的任意固定局部多项式次数。

## 第 3 步已验证单个跨槽块的绝对行列和

取两侧非空有限标签集 $I_1,I_2$，每个标签选原坐标 $q_i$ 或 $p_i$。
$M_h(a,d)$ 记两套赋值 $a,d$ 合在一起的一个联合累积量。
在 Lean 中用已有的 $\mathrm{energyChart}(1)$ 读取原坐标。固定整行时可在第一侧任选一个标签作锚点。
其余固定坐标只限制求和范围。[限制赋值的单射](../../lean/SlabHeat3D/RawCumulantBlock.lean)
避免为这些坐标重复计体积。固定整列时交换两侧。
令 $m=|I_1|+|I_2|,\ r=m+p,\ D=4$，沿用上面的 $D_p$。
[两向估计](../../lean/SlabHeat3D/MixedCumulantRows.lean)对 $p=0,1,2$ 同时给出
$$
 \max\left\{\sup_a\sum_d|\partial_h^p M_h(a,d)|,\quad
             \sup_d\sum_a|\partial_h^p M_h(a,d)|\right\}
 \le \epsilon^p\big(2A'(D_p)\,r^{13}\big)^r .
$$

## 第 3 步已验证两槽展开与原坐标下每对次数的未微分算子界

[R15 第三节](../rounds/ROUND15_SIXTH_WINDOW.md#L57-L65)只比较有限系数。
给每次出现一个标签，令 $P_x(b)=\prod_{i\in b}F_i(x)$，$m(b)=\mu_h(P_x(b))$。
在标签集上的乘法为 $(f*g)(s)=\sum_{b\subseteq s}f(b)g(s\setminus b)$。
[归一化系数](../../lean/SlabHeat3D/AppellCoefficient.lean)取 $\mathcal A_x=P_x*m^{-1}$。
Lean 验证了 $\mathcal A_x*m=P_x$ 和正阶零均值。乘法已计入重复坐标的全部重数。
这里直接实现形式混合导数，未要求解析生成函数收敛。

把左右标签放在 $s$ 中，左槽为 $s\cap A$。按[分槽乘法](../../lean/SlabHeat3D/SplitSeries.lean)，
两槽乘积取期望后得到 $m*(m_{\rm split})^{-1}$，其中
$m_{\rm split}(b)=m(b\cap A)m(b\setminus A)$。
[对数加法](../../lean/SlabHeat3D/LabelledLog.lean)和[纯槽消去](../../lean/SlabHeat3D/CrossLog.lean)
说明这个商的正阶对数系数在纯槽上为零，在跨槽上为原联合累积量。
[按分拆取指数](../../lean/SlabHeat3D/LabelledExponential.lean)并代回
[真实插值律](../../lean/SlabHeat3D/StaticAppell.lean)，得到
$$
 \mu_h\!\left[\mathcal A_x(s\cap A)\mathcal A_x(s\setminus A)\right]
 =\sum_{\substack{\pi\in\Pi(s)\\
   \forall b\in\pi,\ b\cap A\ne\varnothing,\ b\setminus A\ne\varnothing}}
   \prod_{b\in\pi}\kappa_h(F_i:i\in b).
$$
此式含可积性，对任意温和增长的光滑测试成立。两边均为正阶时，它给出协方差。

取 $F_i$ 为原 $q,p$ 分量，左右次数 $k,l$，记矩阵为 $G_{kl}(h)$，总数 $r=k+l$。
[重标号](../../lean/SlabHeat3D/AppellLabels.lean)允许两侧采用独立标签类型。
固定整行时，把每个右槽赋值映到它在各块的限制。各块覆盖全部标签，故这个映射是单射。
[按块求和](../../lean/SlabHeat3D/PartitionRows.lean)把每项的绝对和控制为各块绝对和的乘积。
每块都能固定一个左槽标签，代入上面的 $p=0$ 界。
[分拆预算](../../lean/SlabHeat3D/CrossingSum.lean)使用 $\sum_b|b|=r$ 和 $|\Pi(s)|\le r^r$。
换侧后同样成立，故[两向绝对和](../../lean/SlabHeat3D/RawAppellGram.lean)满足
$$
 \max\{\sup_a\sum_d |G_{kl}(h)_{ad}|,\ \sup_d\sum_a |G_{kl}(h)_{ad}|\}
 \le r^r(2A'(4)r^{13})^r.
$$
[行列和检验](../../lean/SlabHeat3D/AbsoluteRows.lean)给出[算子界](../../lean/SlabHeat3D/RawGramOperator.lean)。
对 $0\le k,l\le J$、任意板、$h\in[0,1]$ 和任意系数数组 $X$，
$$
 \|G_{kl}(h)X\|_2^2\le \exp(C(J+1)^2)^2\|X\|_2^2.
$$
这里沿用自洽构造条件，$C$ 只依赖 $\nu,g$。范数是原坐标数组的欧氏范数。
两个阶数都可增长，尚未合并不同次数的直和。

## 第 3 步已验证原坐标下的两次变分及 Taylor 余项

仍取 $r=k+l$。记 $\kappa_b(h)$ 为块 $b$ 的真实插值累积量。对全跨槽分拆 $\pi$，
[乘积微分](../../lean/SlabHeat3D/BlockProductDerivatives.lean)给出
$$
 \partial_h^2\prod_{b\in\pi}\kappa_b(h)
 =\sum_{u,v\in\pi}\prod_{b\in\pi}
   \partial_h^{\mathbf1_{b=u}+\mathbf1_{b=v}}\kappa_b(h).
$$
一阶只标记 $u$。二阶允许 $u=v$，异块按有序对计入。Lean 在闭区间上先证明真实的
[两次可微性](../../lean/SlabHeat3D/RawBlockDerivatives.lean)，再用区间内导数的唯一性识别各项。
这包括两端的单侧导数。由 R15 得到的分拆公式只需在该区间上相等。

设 $E=\max(4,1+6/\nu^2)$，$B=1+|2A'(4)|+|2A'(E)|$，$K=B(r+2)^{13}$。
对一个标记配置，设 $m_b$ 是落到块 $b$ 上的标记数，$\sum_bm_b=p\in\{1,2\}$。
[逐块限制赋值](../../lean/SlabHeat3D/VariedPartition.lean)后，两向绝对和都至多
$$
 \prod_b \epsilon^{m_b}K^{|b|+m_b}
 =\epsilon^p K^{r+p}.
$$
[对全部分拆求和](../../lean/SlabHeat3D/CrossingDerivatives.lean)只另付分拆数与至多 $(r+2)^2$ 种标记。
因此[真实 Gram 的两向绝对和](../../lean/SlabHeat3D/RawGramDerivatives.lean)满足
$$
 \max\left\{\sup_a\sum_d|\partial_h^p G_{kl}(h)_{ad}|,
            \sup_d\sum_a|\partial_h^p G_{kl}(h)_{ad}|\right\}
 \le \epsilon^p (r+2)^r (r+2)^2 K^{r+2}
 \le \epsilon^p \exp(C(J+1)^2)
$$
对所有 $k,l\le J$ 和 $0\le h\le1$ 成立。[增长界](../../lean/SlabHeat3D/VariationCost.lean)中的 $C$ 只依赖 $\nu,g$。

[整行 Taylor 估计](../../lean/SlabHeat3D/RowTaylor.lean)先固定目标差值各分量的符号，
对带这些符号的行和用中值界。这样每次估计都在同一个 $h$ 上调用导数绝对和。
先控制 $G'(h)-G'(0)$，再控制 $G(1)-G(0)-G'(0)$。列同理。
[行列和转算子界](../../lean/SlabHeat3D/RawGramTaylor.lean)后，原坐标下已验证
$$
 \|G(1)-G(0)\|_{\rm op}\le\epsilon e^{C(J+1)^2},\qquad
 \|G(1)-G(0)-G'(0)\|_{\rm op}\le\epsilon^2 e^{C(J+1)^2}.
$$
这里 $G=G_{kl}$。$G(1)$ 使用原 Gibbs 律，$G(0)$ 使用同一个自洽剖面的谐参考律。
上式保留 $\epsilon=0$。在 $\epsilon>0$ 时也已验证除去相应幂后的算子界。

### 代入 R20 (174) 前的一阶项

[谐端插入](../../lean/SlabHeat3D/HarmonicInsertion.lean)把 $G'(0)$ 写成 $\epsilon H$，其中
$$
 H_{ad}=-\sum_{\pi\ {\rm 全跨槽}}\sum_{b\in\pi}
 \left(\prod_{q\in\pi,\ q\ne b}\kappa_q(0)\right)
 \sum_i \kappa_{\rm harm}\big((F_j)_{j\in b},W_i\big).
$$
$W_i=q_i^4/4-3c_i q_i^2/2$，这里 $q_i$ 指物理位置。负号来自归一化 Gibbs 微分。
此等式和含 $\epsilon H$ 的余项估计允许零耦合。对 $\epsilon>0$ 另有
$\|H\|_{\rm op}\le\exp(C(J+1)^2)$。上述结论均针对任意一对次数的实系数原坐标矩阵。

## 第 3 步已验证能量坐标下的整块预算

按 [R20 (173)–(174)](../rounds/ROUND20_TRUE_ENDPOINT.md#L15-L33) 取 $U=\sqrt{K_H}$，
$D_H=\operatorname{diag}(U,I)$。沿插值固定同一个自洽剖面和能量根。
$\mathcal G(h)$ 包含所有 $0\le k,l\le J$ 的阶乘归一 Gram 块。

### 真实系数换基

在 R15 形式生成式中固定一次出现。分子与倒数相乘时，每个子集乘积中这个标签只属于一侧。
在倒数的分拆式中也恰有一个块含这个标签。因此[归一化系数对每个标签线性](../../lean/SlabHeat3D/AppellLinearity.lean)。
[展开所有标签](../../lean/SlabHeat3D/EnergyAppell.lean)得到
$$
 \mathcal A^E_a(x)=\sum_b P_k(a,b)\mathcal A^{q,p}_b(x),\qquad
 P_k(a,b)=\prod_{u=1}^k D_H(a_u,b_u).
$$
$a,b$ 是允许重复的有序坐标列。零阶空积为一。
[两槽期望](../../lean/SlabHeat3D/FactorialGram.lean)包含可积性，给出
$$
 \mathcal G_{kl}(h)=\frac{P_k G_{kl}(h)P_l^T}{\sqrt{k!}\sqrt{l!}}.
$$
[系数与物理范数](../../lean/SlabHeat3D/DegreeEvaluation.lean)使用 $y_{k,a}=\sqrt{k!}K_k(a)$。
它与归一化基 $\mathcal A^E_a/\sqrt{k!}$ 配对恢复原多项式。
$\langle y,z\rangle/V$ 恰为已有各阶 slotMetric 之和。两多项式的实际积分等于整块 Gram 双线性型。

### 张量积与直和的算子费用

[正向能量根](../../lean/SlabHeat3D/ForwardEnergyRoot.lean)的估计用到 $c_i\le1/\nu^2$ 和 $3\epsilon<\nu^4$。
刚度矩阵非对角项非正且行和已知，故从对角上界得到绝对行列和界。
用 $U^TU=K_H$ 估计二次型并保留动量恒等块，得 $\|D_H\|\le D(\nu,g)$，其中 $D\ge1$。
[逐腿作用](../../lean/SlabHeat3D/TensorArrayBound.lean)给 $\|P_k\|,\|P_k^T\|\le D^k$。
[各阶直和](../../lean/SlabHeat3D/DegreeDirectSum.lean)用 Cauchy–Schwarz 合并输入阶数并对输出阶数求和，
算子范数至多为最大块界乘 $J+1$。阶乘分母至少为一。
[总费用](../../lean/SlabHeat3D/ChartGrowth.lean)满足
$$
 (J+1)D^{2J}\exp(C_0(J+1)^2)\le\exp(C(J+1)^2)
$$
且 $C$ 仅依赖 $\nu,g$。该估计作用于全部有序数组，也控制对称张量上的双线性型。

### 代回原插值和真实两端

令 $\mathcal H$ 为上述换基、归一和合并作用于谐端插入和 $H$ 的结果。
[整块微分](../../lean/SlabHeat3D/DegreeDerivatives.lean)给 $\mathcal G'(0)=\epsilon\mathcal H$，
一、二次导数在整个闭区间上的算子界分别带 $\epsilon,\epsilon^2$。
[两端估计](../../lean/SlabHeat3D/DegreeGramTaylor.lean)已代入原 Gibbs 律和自洽谐参考律。
对 $\epsilon>0$，[统一预算](../../lean/SlabHeat3D/DegreeBudget.lean)对所有 $J$ 和 $0\le h\le1$ 给出
$$
 \max\left\{\|\mathcal G(h)\|,\|\mathcal H\|,
 \left\|\frac{\mathcal G(1)-\mathcal G(0)-\epsilon\mathcal H}{\epsilon^2}\right\|\right\}
 \le\exp(C(J+1)^2).
$$
实矩阵作用于复数组的同一界由实部和虚部平方相加得到。
$\|\mathcal G(1)-\mathcal G(0)\|\le\epsilon\exp(C(J+1)^2)$ 和带 $\epsilon^2$ 的余项界
包括零耦合。零耦合时没有用除法推断独立的 $\mathcal H$ 范数界。

## 第 4 步已验证谐端单位阵、低阶主块逆和投影系数

[R20 (173)](../rounds/ROUND20_TRUE_ENDPOINT.md#L19-L27) 的 $K$ 是对称张量。
在全部有序数组上，同一单项式有多个排列，直接断言单位阵会出错。
[复对称张量直和](../../lean/SlabHeat3D/SymmetricDegreeGram.lean) 在每个次数要求槽置换不改变系数，
保留第 3 步的全部有序坐标与平方和度量。

**谐端。** [真实参考律分部](../../lean/SlabHeat3D/HarmonicScore.lean)先核对能量为
$\sum_i x_i^2/2$，再沿解码后的单位方向分部，得到[带标签的高斯配对](../../lean/SlabHeat3D/HarmonicMoments.lean)。
在 R15 两槽生成式中标记一个左标签，同槽项与左分母的对应项相消，
[只留下跨槽配对](../../lean/SlabHeat3D/PairedAppell.lean)。
[删除配对标签](../../lean/SlabHeat3D/HarmonicPairGram.lean)时保留右槽每个位置，
坐标重复也分别计数。空槽归一和非空槽中心化给出递推边界。
因此[异阶为零，同阶作用为 $j! I$](../../lean/SlabHeat3D/HarmonicFactorial.lean)。
除以两侧平方根阶乘后，harmonic_degree_identity 对任意最高次数、任意复对称系数给出单位阵。

**一次求逆。** 记 $G_{\le L}$ 为真实 Gibbs 归一 Gram 的低阶主块。
槽置换不改变 Appell 系数，故该矩阵保持复对称空间。
取 $C\ge\max(0,\mathrm{degreeExponent}(\nu,g))$，设 $\epsilon e^{C(J+1)^4}\le1/10$。
第 3 步的端点差界对所有 $L\le J$ 同时给出
$\|(G_{\le L}-I)y\|_2\le\|y\|_2/2$。
[principal_gram_inverse](../../lean/SlabHeat3D/PrincipalGramInverse.lean)证明双侧逆存在，
且 $\|G_{\le L}^{-1}z\|_2^2\le4\|z\|_2^2$。这包括零耦合。

**投影系数。** 对 $L<j\le J$，记 $F_{\le L,j}$ 为真实归一 Gram 的对应矩形块。
谐端该块在对称输入上消失。[列补零、行限制](../../lean/SlabHeat3D/GramRestriction.lean)
直接沿用整块端点差界。令 $D$ 为第 3 步端点差中的指数常数，只依赖 $\nu,g$。
[low_gram_coefficients](../../lean/SlabHeat3D/LowDegreeCoefficients.lean)给出唯一解及其界
$$
 z=G_{\le L}^{-1}F_{\le L,j}y,\qquad
 \|z\|_2\le 2\epsilon e^{D(j+1)^2}\|y\|_2 .
$$
这里 $y,z$ 都配归一后的基多项式，故原输入张量 $K$ 对应 $y=\sqrt{j!}K$。
两侧平方和同除板体积不改变界。
[low_appell_projection](../../lean/SlabHeat3D/LowDegreeOrthogonality.lean)将方程逐行等价地写为
真实 Gibbs 积分为零，并验证各项可积。取 $L=j-1$ 时，一次减去这组低阶系数，
残差与从常数到 $j-1$ 阶的每个 Appell 测试正交。

## R20 (173) 已在 R21 第 4 步的增长阶范围内验证

[原文定义和式 (173)](../rounds/ROUND20_TRUE_ENDPOINT.md#L15-L26)要求与全部低阶多项式正交。
[相空间多项式](../../lean/SlabHeat3D/PhaseFiltration.lean)取原位置和动量上所有次数不超过 $L$
的实多项式的复线性张成，含常数和两种奇偶。实多项式沿用项目的
[ParityPolynomial](../../lean/SlabHeat3D/PolynomialLayers.lean)，允许任意实线性因子。
能量坐标可逆，所以每个因子都能按能量坐标展开。

**最高项与张成。** 按 [R15 第三节](../rounds/ROUND15_SIXTH_WINDOW.md#L57-L65)，
生成式乘回分母恰为指数。对 $j$ 个带标签的位置取系数，只有取全体标签时保留
$j$ 次项，分母的常数项为一。其余子集均严格降阶。
[最高项](../../lean/SlabHeat3D/AppellLeading.lean)和[双向张成](../../lean/SlabHeat3D/AppellFiltration.lean)
还核对了子集重编号与非零的平方根阶乘。因而上面的全部低阶 Appell 测试张成
原相空间的整个低阶多项式空间。

**真实正交分阶。** [IsGibbsGrade](../../lean/SlabHeat3D/GibbsPolynomialGrade.lean)直接要求
$f-K:x^{\otimes j}$ 属于次数至多 $j-1$ 的空间，且对其中每个复多项式 $p$，
$\overline p f$ 在真实 Gibbs 律下可积且积分为零。
[投影残差](../../lean/SlabHeat3D/AppellGradeIdentification.lean)满足这两个条件。
任意两个解的差是低阶多项式，可用自身作测试。其模平方积分为零，连续性和
Gibbs 密度严格为正给出逐点唯一。下文用 $O_jK$ 记这一唯一函数。
[常数阶](../../lean/SlabHeat3D/ConstantGibbsGrade.lean)直接核对生成式、指定常数和配对。

**函数范数。** 采用 [R12 的星号范数](../rounds/ROUND12_TRUE_QUADRATIC.md#L17)
$\|f\|_*^2=V^{-1}\int |f|^2\,d\mu$ 和 $|K|_V^2=V^{-1}\sum_a |K_a|^2$。
[真实低阶多项式的均方](../../lean/SlabHeat3D/ComplexAppellPair.lean)至多为系数平方和的两倍。
令 $E_j=\exp(D(j+1)^2)$，其中 $D$ 是上面的端点差指数常数。
将 $y=\sqrt{j!}K$ 代回投影后，[实际误差](../../lean/SlabHeat3D/GibbsGradePower.lean)满足
$$
 \|(\mathcal A_j-O_j)K\|_*^2
 \le 8 j!\,(\epsilon E_j)^2 |K|_V^2.
$$
这里没有用尺寸吸收阶乘。Lean 用 $j!\le\exp((j+1)^2)$ 支付这一费用。

**正交 Gram。** 令 $P$ 表示全部低阶，$Q$ 表示第 $j$ 阶，$G$ 是上述归一 Gram。
[同一个线性算子](../../lean/SlabHeat3D/ProjectedGramMap.lean)
$$
 M_j=G_{QQ}-G_{QP}G_{PP}^{-1}G_{PQ}
$$
保持复对称张量空间。[内积恒等式](../../lean/SlabHeat3D/ProjectedGramPair.lean)使用左槽共轭，
正交性消去左槽的低阶修正，恢复两侧平方根阶乘后恰得
$\langle O_jH,O_jK\rangle_\mu=j!\langle H,M_jK\rangle$。
[两个异阶块](../../lean/SlabHeat3D/TopGramEstimates.lean)在谐端均为零，因此投影项的
算子范数至多 $2(\epsilon E_j)^2$。由小量条件和第 3 步的整块估计，
[正交 Gram 的两项误差](../../lean/SlabHeat3D/ProjectedGramBounds.lean)满足
$$
 \|M_j-I\|\le 2\epsilon E_j,\qquad
 \|M_j-I-\epsilon\mathcal H_{jj}\|\le 2\epsilon^2(E_j+2E_j^2).
$$

**统一结论。** [orthogonal_degree_norm 和 orthogonal_degree_gram](../../lean/SlabHeat3D/OrthogonalDegreeBudget.lean)
取 $C\ge2\,\mathrm{gradeExponent}(\nu,g)$，在原条件
$\epsilon R\le1/10,\ R=\exp(C(J+1)^4)$ 下对每个 $1\le j\le J$ 给出唯一的
$O_jK$、(173) 两个误差界 $\epsilon R$ 及上述未化简一阶项的余项界 $\epsilon^2 R$。
这也覆盖零耦合。对每一个固定次数，原文所需的小耦合范围随即得到。

## R20 (174) 已验证，含指定两腿算子与二阶余项

按 [R20 (174)](../rounds/ROUND20_TRUE_ENDPOINT.md#L27-L33)、
[R17 (147)](../rounds/ROUND17_RIGHT_SOURCE.md#L28) 和 R21 第二节第 4 步，
以下只取插值的一次微分。最高次数 $J$ 任意，所有标签都按出现位置计数。

**单次插入。** [标记累积量](../../lean/SlabHeat3D/MarkedAppellIntegral.lean)等于标记观测量
与其余标签的 Appell 系数的积分。这是 R15 归一化生成式的有限系数恒等式。
[谐端分部](../../lean/SlabHeat3D/HarmonicDirections.lean)沿线性函数 $l$ 对应的协方差方向
$u_l$ 进行。自洽条件给 $q_i(u_{q_i})=v_i$。
[对 Appell 系数求导](../../lean/SlabHeat3D/AppellDirection.lean)每次删除一个标签，故
$$
 \mu_H[(lP-\partial_{u_l}P)\mathcal A_s]
 =\sum_{a\in s}F_a(u_l)\,\mu_H[P\mathcal A_{s\setminus\{a\}}].
$$
这就是谐端 Wick 配对中扣掉内部配对的递推。空系数为一，非空系数均值为零。
[四次顶点](../../lean/SlabHeat3D/WickVertex.lean)的四条腿依次取走四个不同的外部标签，
在任意标签集上只留下 $|s|=4$ 的 $4!$ 种配对。
真实插入势 $q_i^4/4-3v_iq_i^2/2$ 与 Wick 四次式的四分之一只差常数，
常数对非空连通块无贡献。[单块结论](../../lean/SlabHeat3D/HarmonicVertexCumulant.lean)
因此同时给出普通块只剩配对、插入块只剩四点。结合 R7 (58) 的负号，
[谐端插值导数](../../lean/SlabHeat3D/EnergyVertexDerivative.lean)为
$$
 -6\epsilon\,{\bf1}_{|s|=4}\sum_i\prod_{a\in s}(a_i)_{\lambda(a)}.
$$
这里 $\lambda$ 是标签的能量坐标，$a_i$ 是解码原位置 $q_i$ 的行。
这也验证了本式所用的二点一阶消去。

**两槽选腿。** 从每个跨槽分拆中[删去被微分的块](../../lean/SlabHeat3D/MarkedCrossingSum.lean)，
对补集上的所有跨槽分拆求和，恰好恢复补集的谐端 Gram。
两槽原本同阶，剩余次数必须相等。结合被删块大小为四，
[每槽只能取两个标签](../../lean/SlabHeat3D/TwoPairSelection.lean)。
[同一导数](../../lean/SlabHeat3D/TwoPairSlope.lean)一边由原坐标变分换基得到，
另一边直接用能量坐标的跨槽展开计算。两边等同后，原有整块 Taylor 预算仍然适用。

固定一侧无序标签对 $s$。另一侧每种二元选择都可用置换对齐到 $s$，
其余位置的系数仍对称。[剩余配对和](../../lean/SlabHeat3D/TwoLegContraction.lean)
由谐端 Gram 给出 $(j-2)!$。[两侧归一与选腿合并](../../lean/SlabHeat3D/TwoLegFactor.lean)给
$$
 -6\,\binom j2 (j-2)!/j!=-3.
$$
只有存在标签对时才使用这个等式。一阶没有标签对，零阶沿用常数恒等式。

**算子与预算。** 每个无序标签对恰对应一个 $r<l$。在这两腿上，
矩阵为 $\sum_i(a_i\otimes a_i)(a_i\otimes a_i)^T$，其余位置原样保留。
[两腿算子界](../../lean/SlabHeat3D/TwoLegBound.lean)按原文限制逆坐标矩阵张量平方的同点位置行，
再作用其转置，得到 $\|\mathsf D_{rl}\|\le(1+1/\nu)^4$，独立于板体积和次数。
[orthogonal_two_leg_expansion](../../lean/SlabHeat3D/OrthogonalTwoLegExpansion.lean)对表示真实
$O_j$ 配对的同一个 $M_j$ 给出
$$
 \left\|M_j-I+3\epsilon\sum_{r<l}\mathsf D_{rl}\right\|
 \le \epsilon^2 R,\qquad R=\exp(C(J+1)^4).
$$
条件与 (173) 相同，$1\le j\le J$，$\epsilon R\le1/10$。
复对称输入使用通常平方和范数。正耦合下另有去掉 $\epsilon$ 的一阶系数恒等式。
零耦合下直接使用带 $\epsilon$ 的等式，未以零作除数。

## R20 (175) 前的分部、逐腿求导和低阶投影

按 [R20 第二节](../rounds/ROUND20_TRUE_ENDPOINT.md#L39-L56) 继续 R21 第二节第 4 步。
这里的 $L$ 是原微观时间的零偏置生成元。对两个不同的测试函数，
[真实分部](../../lean/SlabHeat3D/InteractingGreen.lean)分别沿动量和位置积分。
混合二阶导数抵消，位置导数作用在真实能量上。两个浴各保留一次摩擦项。
[能量换基](../../lean/SlabHeat3D/EnergyGreenMatrix.lean)用原自洽能量根及其逆。
[多项式增长](../../lean/SlabHeat3D/GradeGrowth.lean)与[复数分部](../../lean/SlabHeat3D/GradeGreen.lean)
给出左右次数可以不同的可积配对
$$
 \langle a,Lf\rangle_\mu
 =\int\sum_{r,i}C_{ri}\overline{\partial_i a}\,\partial_r f\,d\mu .
$$
$\partial_i$ 沿解码后的第 $i$ 个能量单位向量。右槽上的矩阵为 $C^T$。

令 $K_i(t)=K(i,t)$，$B_j=\exp(c_g(j+1)^2)$，其中 $c_g$ 为
`gradeExponent ν g`。仍取 $1\le j\le J$ 和原小量条件。
[逐腿求导](../../lean/SlabHeat3D/EnergyAppellGradient.lean)先删去一个标签，再对称化，
得到 $\partial_i\mathcal A_jK=j\mathcal A_{j-1}K_i$，重复坐标保留全部重数。
[归一化低阶展开](../../lean/SlabHeat3D/LowerAppellGradient.lean)把 $r$ 阶系数变成
$\sqrt r\,z_r(i,\cdot)$。由[精确平方和](../../lean/SlabHeat3D/LowerSlicePower.lean)，
对所有 $i$ 和剩余腿求和后恰为 $\sum_r r\|z_r\|_2^2$。
因此[梯度误差](../../lean/SlabHeat3D/GradeGradientPower.lean)
$e_i=j\mathcal A_{j-1}K_i-\partial_i O_jK$ 的次数至多为 $j-2$，且
$$
 \frac1V\sum_i\mu |e_i|^2\le (j-1)(\epsilon B_j)^2 |K|_V^2 .
$$
$j=1$ 时误差恒为零。这里 $|K|_V^2=V^{-1}\sum_t|K(t)|^2$。

$j\ge2$ 时，令 $P_i=O_{j-1}K_i$。
[低阶投影](../../lean/SlabHeat3D/SliceProjection.lean)证明两侧低阶测试都只读到
$\mathcal A_{j-1}K_i-P_i$，并将 (173) 的估计对全部切片求和。
置 $u_i(K)=\partial_i O_j K-jP_i$。它是两项低阶投影贡献之差。
[向量余项](../../lean/SlabHeat3D/OrthogonalGradientPower.lean)满足
$$
 V^{-1}\sum_i\mu |u_i(K)|^2
 \le (2j^2+2(j-1))(\epsilon B_j)^2 |K|_V^2 .
$$
[正交消去](../../lean/SlabHeat3D/OrthogonalGradient.lean)给出
$$
 \langle\partial_i O_jH,\partial_r O_jK\rangle_\mu
 =j^2\langle O_{j-1}H_i,O_{j-1}K_r\rangle_\mu
  +\langle u_i(H),u_r(K)\rangle_\mu .
$$
这样两个小因子的来源和求和范围都已明确。

## R20 (175) 第一行已在 R21 第 4 步的增长阶范围内验证

[最终命题](../../lean/SlabHeat3D/DiagonalDriftFirstLine.lean)为
`diagonal_drift_first_line`。在原板、原 Gibbs 律和原微观时间下，
对任意 $1\le j\le J$ 及复对称张量 $K$，同一组线性映射
$O_j,M_j,\mathsf L_{jj}$ 满足 (173) 的 Gram 估计、(174) 和
$$
 \left\|M_j\mathsf L_{jj}K-
 \left(\sum_h(C^T)_h K
 -3\epsilon\sum_{r<l}\mathsf D_{rl}
     \sum_{h\notin\{r,l\}}(C^T)_h K\right)\right\|_2
 \le\epsilon^2 e^{c(J+1)^4}\|K\|_2 .
$$
这里 $c\ge$ `driftExponent ν g` 且 $\epsilon e^{c(J+1)^4}\le1/10$。
这是普通系数平方和范数。两边同时除以 $\sqrt V$ 即为原体积归一。
以下对应 [R20 第二节](../rounds/ROUND20_TRUE_ENDPOINT.md#L39-L56) 的具体步骤。

1. [漂移矩阵](../../lean/SlabHeat3D/DriftMatrixBound.lean)由能量根和两个端面摩擦得到
   $\|C\|\le F=4(1+4\nu^2+12g)$。[积分配对](../../lean/SlabHeat3D/IntegratedDrift.lean)
   在每个相点先作用整个矩阵，再取模并对两侧向量用柯西不等式。
   [真实生成元配对](../../lean/SlabHeat3D/GeneratorSlices.lean)据此控制上节的双低阶项。
   在除以 $j!$ 之前，其误差至多
   $F\epsilon^2(2j^2+2(j-1))B_j^2\|H\|_2\|K\|_2$。

2. 对剩余 $j-1$ 腿使用同一 (174) 的算子界。
   [切片求和](../../lean/SlabHeat3D/TailDriftForm.lean)恢复完整张量范数。
   [阶乘换算](../../lean/SlabHeat3D/TailGramError.lean)给出 $j^2(j-1)!/j!=j$。
   若求导后没有剩余腿，常数 Gram 精确，选对之和为空。
   [统一预算](../../lean/SlabHeat3D/DriftBudget.lean)在指数中保留 $2c_g+6F$，
   同时吸收两项误差和次数因子，得到[指定一条微分腿的估计](../../lean/SlabHeat3D/SlicedDriftEstimate.lean)。

3. [插回标签](../../lean/SlabHeat3D/UndifferentiatedPair.lean)按原顺序把尾部的两条腿
   映到避开 $h$ 的全部无序对，一一对应。[两腿替换](../../lean/SlabHeat3D/LiftTailPair.lean)
   保持 $h$ 和其余未选择标签。[交换有限求和](../../lean/SlabHeat3D/ExcludedDriftLeg.lean)
   把 $j$ 倍首腿配对还原成上式的求和。矩阵下标为 $C_{ri}$，即右槽系数上的 $C^T$。
   [双槽估计](../../lean/SlabHeat3D/DiagonalDriftForm.lean)对独立的 $H,K$ 成立。
   [置换选对](../../lean/SlabHeat3D/PermutedLegPair.lean)同时处理两条腿次序翻转，
   保证[显式主项保持对称](../../lean/SlabHeat3D/SymmetricDrift.lean)。

4. [线性分阶](../../lean/SlabHeat3D/LinearGibbsGrade.lean)和[生成元配对](../../lean/SlabHeat3D/GeneratorDual.lean)
   在真实相空间定义有限阶对偶泛函。由 (173) 的小量条件，
   [对称系数空间的 Gram 配对](../../lean/SlabHeat3D/SymmetricTensorDual.lean)非退化。
   因此存在唯一的[对角系数输出](../../lean/SlabHeat3D/DiagonalCoefficient.lean)，满足对每个 $H$
   $$
     \langle O_jH,L O_jK\rangle_\mu
       =\langle O_jH,O_j\mathsf L_{jj}K\rangle_\mu
       =j!\langle H,M_j\mathsf L_{jj}K\rangle .
   $$
   两侧可积性已验证。以对称误差本身测试得到上述算子界。这里只用有限阶投影。

## R20 (175) 第二行和 (176) 对角项

沿用 [R21 §2 第 4 步](../rounds/ROUND21_MACRO_DENSITY.md#L32-L46)。
在上述模型假设下取 $1\le j\le J$，$R=\exp(c(J+1)^4)$，$\epsilon R\le1/10$。
下述 $c$ 可按原文统一增大，只依赖模型参数。$K$ 为任意复对称系数，
$|K|_V=\|K\|_2/\sqrt V$。所有估计保留 $\epsilon=0$。

### 同一 Gram 矩阵左乘求逆

由 (173) 和小量条件，[对称空间上的 Gram 矩阵](../../lean/SlabHeat3D/GradeGramEquiv.lean)
在有限维上可逆，$\|M_j^{-1}\|\le2$。写
$$
 H=\mathsf C_jK,\quad T=\sum_{r<l}\mathsf D_{rl},\quad
 Z=\sum_{r<l}\mathsf D_{rl}\big((C^T)_r+(C^T)_l\big)K .
$$
[分开已选与未选腿](../../lean/SlabHeat3D/SelectedDrift.lean)后，(175) 第一行的显式部分为
$B_1=H-3\epsilon TH+3\epsilon Z$。
[乘积误差恒等式](../../lean/SlabHeat3D/InverseDriftError.lean)给出
$$
 M_j(\mathsf L_{jj}K-H-3\epsilon Z)
 =(M_j\mathsf L_{jj}K-B_1)
 -(M_jH-H+3\epsilon TH)-3\epsilon(M_jZ-Z).
$$
三项分别用 (175) 第一行、(174) 和 (173)。
令 $P=1+1/\nu$，$F=4(1+4\nu^2+12g)$。
[系数范数](../../lean/SlabHeat3D/CoefficientLength.lean)下的[整块界](../../lean/SlabHeat3D/SelectedDriftBound.lean)
为 $\|H\|_2\le jF\|K\|_2$ 和 $\|Z\|_2\le2j^2P^4F\|K\|_2$。
[统一预算](../../lean/SlabHeat3D/InverseDriftBudget.lean)吸收逆范数和三项乘积。
于是 [(175) 两行](../../lean/SlabHeat3D/DiagonalDriftSecondLine.lean)对同一真实投影、同一 $M_j$ 成立，第二行为
$$
 \|\mathsf L_{jj}K-H-3\epsilon Z\|_2\le\epsilon^2 R\|K\|_2 .
$$

### 同点读取与真实 Gibbs 范数

[读取方向](../../lean/SlabHeat3D/PositionDriftSign.lean)满足 $Ca_i=-b_i$ 和 $C^Ta_i=b_i$。
故 $a_i^TC^T=-b_i^T$。[指定两腿](../../lean/SlabHeat3D/ReadingLegs.lean)后，
[两项混合读取](../../lean/SlabHeat3D/MixedSiteDrift.lean)各带负号。
[零时刻的 $p_2(K;0)$](../../lean/SlabHeat3D/SameSiteReading.lean)对两腿分别任选位置或动量，
在同一 $i$ 读取，先对 $i$ 和所有剩余腿平方求和、开根、除以 $\sqrt V$，
再对选腿及两种读取的组合取最大值。空选对时为零。这里只需 $h=0$。

[两条位置行的伴随](../../lean/SlabHeat3D/SameSiteReturn.lean)送回系数空间的代价至多 $P^2$。
取上式可用的 $c_d=\mathtt{diagonalExponent}(\nu,g)$，由此得到[对角系数界](../../lean/SlabHeat3D/DiagonalReading.lean)
$$
 |(\mathsf L_{jj}-\mathsf C_j)K|_V
 \le 6j^2P^2\epsilon p_2(K;0)+\epsilon^2 e^{c_d(J+1)^4}|K|_V .
$$
再由[真实 Gram 配对](../../lean/SlabHeat3D/GradeStarTransfer.lean)得
$\|O_jY\|_*\le\sqrt{2j!}\,|Y|_V$。
[吸收阶乘和次数因子](../../lean/SlabHeat3D/DiagonalStarBudget.lean)后，
取 $c\ge c_d+2+6P^2$。[(176) 的对角部分](../../lean/SlabHeat3D/DiagonalStarComparison.lean)已验证平方可积性和
$$
 \|O_j\mathsf L_{jj}K-O_j\mathsf C_jK\|_*
 \le R\big(\epsilon p_2(K;0)+\epsilon^2 |K|_V\big).
$$

## R20 (176) 完整估计

[FullGradeComparison.lean](../../lean/SlabHeat3D/FullGradeComparison.lean) 的
`full_grade_comparison` 对原三维板 $n>0$、上述参数和任意复对称 $K$ 给出
$$
 \|L O_j K-O_j\mathsf C_j K-\epsilon O_{j+2}\mathsf R_j K\|_*
 \le e^{C(J+1)^4}\big(\epsilon p_2(K;0)+\epsilon^2 |K|_V\big).
$$
这里 $1\le j\le J$，$\epsilon e^{C(J+1)^4}\le1/10$。
$O_j,M_j,\mathsf L_{jj}$ 同时满足上面的 (173)–(175)。
上阶函数由最高系数 $\mathsf R_j K$ 和对所有低阶的真实正交性唯一确定。
结论含平方可积性，星范数为原 Gibbs 平方积分除以 $V$ 后开根。
即使 $j=J$ 也只需到 $J$ 的小量条件。以下按
[R20 第二节](../rounds/ROUND20_TRUE_ENDPOINT.md#L35-L66)及
[R21 第二节第 4 步](../rounds/ROUND21_MACRO_DENSITY.md#L46)说明。

### 真实反演、奇偶性与精确升阶

1. [动量反演](../../lean/SlabHeat3D/GradeReversal.lean)在能量坐标中对每条动量腿乘 $-1$。
   记其张量幂为 $T_j$。测度不变，低阶测试空间在反演下封闭，最高项变为 $T_j K$。
   由唯一性，$(O_j K)\circ\Theta=O_j(T_j K)$。
   [复配对](../../lean/SlabHeat3D/ReversedGenerator.lean)将已有实生成元伴随逐分量接到原 Gibbs 积分，
   得 $\langle a,Lf\rangle_\mu=\langle L(a\circ\Theta),f\circ\Theta\rangle_\mu$。
   此处 $n>0$ 来自原板时间反演恒等式。

2. [实投影](../../lean/SlabHeat3D/RealGradeParity.lean)消去同奇偶的低阶测试，
   原 Gibbs 整体取负不变消去异奇偶测试。
   [复系数识别](../../lean/SlabHeat3D/AllParityGrades.lean)和[分量换算](../../lean/SlabHeat3D/GradeParts.lean)
   得到与 (173) 逐点相同的 $O_j$，整体取负时乘 $(-1)^j$。
   当 $j\ge2$ 时，去掉最高齐次项后次数至多 $j-2$。一次时最高项就是全部。
   这个有限维识别也给出上阶函数的存在性，无需上阶的定量逆界。

3. [原生成元最高项](../../lean/SlabHeat3D/ExactGradeRise.lean)使用已有的
   [三位置替换](../../lean/SlabHeat3D/EnergyInsertion.lean)，保留负号、所有可升阶标签和对称平均。
   因此 [精确升阶](../../lean/SlabHeat3D/GibbsRise.lean)给出
   $L O_j K-\epsilon O_{j+2}\mathsf R_j K$ 的次数至多 $j$，奇偶与 $j$ 相同。

4. [有限多项式分解](../../lean/SlabHeat3D/PhaseTopSplit.lean)用能量坐标对称单项式取出最高项。
   [消去整个正交阶](../../lean/SlabHeat3D/StripOrthogonalGrade.lean)只用真实 Gibbs 的正密度。
   [扣除对角投影](../../lean/SlabHeat3D/AfterDiagonal.lean)后，第 $j$ 阶由投影定义消失，
   第 $j-1$ 阶由奇偶性消失。[更低阶测试](../../lean/SlabHeat3D/DeepGradeTests.lean)经真实伴随至多升二阶，
   故严格低于 $j-2$ 的全部测试也消失。
   [三个正交阶](../../lean/SlabHeat3D/ThreeGibbsGrades.lean)的分解是原相空间上的逐点等式。
   当 $j=1,2$ 时下降项为零，常数测试使用 $L^*1=0$。全程只在有限多项式空间内分解。

### 真实下降项及二阶误差

设 $j\ge3$，$d=j-2$。把阶乘比写进
$A_d=(j!/d!)\mathsf R_d^*$，其中星号使用系数空间的普通 HS 内积。
[阶乘换算](../../lean/SlabHeat3D/FactorialReturn.lean)逐实虚分量接到三位置收缩的伴随。
以 $O_d H$ 测试下降项 $O_d D$ 得
$$
 d!\langle H,M_d D\rangle
 =\epsilon j!\langle \mathsf R_d T_d H,M_j T_j K\rangle .
$$
因而[精确系数](../../lean/SlabHeat3D/TrueGradeReturn.lean)为
$$
 D=\epsilon M_d^{-1} T_d A_d M_j T_j K,\qquad Z=T_d A_d T_j K .
$$
这一步保留了两个真实度量。取 $B_j=j(j-1)(j-2)/\nu$、$P=1+1/\nu$。

- [指定两腿](../../lean/SlabHeat3D/FrontPairRead.lean)通过标签置换恢复原对称输入。
  [三位置收缩](../../lean/SlabHeat3D/ThreePositionBound.lean)调用第三行的平方界及送回动量行的对称平均。
  [反演下的读取](../../lean/SlabHeat3D/ReversedPositionRead.lean)只给剩余腿乘符号，保留完整平方和。
  [两腿算子界](../../lean/SlabHeat3D/PositionReadBound.lean)用张量积矩阵的同行限制。
  [主项](../../lean/SlabHeat3D/ReturnLeading.lean)因此满足
  $|Z|_V\le B_j p_2(K;0)$ 和 $\|T_d A_d\|\le B_j P^2$。
- 在 [下降展开](../../lean/SlabHeat3D/ReturnExpansion.lean) 中，
  $M_d(D-\epsilon Z)=\epsilon[T_d A_d(M_j-I)T_j K-(M_d-I)Z]$。
  由同一个 (173) 及逆范数界，令 $r=e^{c_d(J+1)^4}$，这里 $c_d$ 沿用上节的对角指数常数，
  得 $|D-\epsilon Z|_V\le4 B_j P^2 r\epsilon^2 |K|_V$。
  这验证了原文在 (176) 前保留两侧反演的下降主项及整个二阶误差。

### 回到原式

[统一预算](../../lean/SlabHeat3D/FullGradeBudget.lean)在对角星范数指数上加 $4P^3$，
吸收 $B_j$、两个度量误差和 $\sqrt{2d!}$。
[下降的真实范数](../../lean/SlabHeat3D/ReturnStarComparison.lean)遂满足与对角项相同形式的界。
[两部分求和](../../lean/SlabHeat3D/GibbsSumPower.lean)再在指数常数上加一，得到上面的完整 (176)。
[物理命题核对](../../lean/PhysicalStatementChecks.lean)展开反演、阶乘、真实分解、最低两阶边界及原归一。
这些估计对任意允许的最高次数成立，代入随尺寸增长的具体 $J(n)$ 仍须验证相应小量条件。

**尚缺的接合。** R20 第一节另述的空间镜像相容性仍待验证。
[R20 (177)](../rounds/ROUND20_TRUE_ENDPOINT.md#L69-L98) 与
[R21 (183)](../rounds/ROUND21_MACRO_DENSITY.md#L50-L65) 需要剩余时间内全部 $h$ 的 $p_2(Y_l;h)$。
下节验证两条标记腿都来自旧层时的单项界。
当前 (176) 仅在生成元误差中使用 $p_2(K;0)$。
后续须按层累计常数，接入实际选层、真实末端、增长阶尾与穿越极限。

## R20 (177)、R21 (183) 中两条标记腿都来自旧层

原文用 [R19 (167)](../rounds/ROUND19_FIRST_FULL_RETURN.md#L41-L48) 的三腿时间平方估计。
下面按 [R20 第三节](../rounds/ROUND20_TRUE_ENDPOINT.md#L69-L98) 的次序，先读旧腿，再把新三腿投影回初态。
[R21 第三节](../rounds/ROUND21_MACRO_DENSITY.md#L50-L65) 正是在这里继承前层的实际常数。
本节用 $D_0$ 表示前层剩余时间，以区别于 R21 中首层时间权的 $L^2$ 范数 $D$。

**传播和读取。** [逐腿传播](../../lean/SlabHeat3D/SlotPropagation.lean)等于 (175) 的谐系数生成元指数。
[两腿读取](../../lean/SlabHeat3D/TimedReading.lean)在同一格点分别选位置或动量，允许任意两条不同的腿。
[最大值](../../lean/SlabHeat3D/TimedPairMaximum.lean)在 $h=0$ 精确等于 (176) 的读取量。
[传播后读取](../../lean/SlabHeat3D/ReadPropagation.lean)等于先在 $t+h$ 读两腿，再对余腿传播 $t$。
[置换](../../lean/SlabHeat3D/TimedPermutations.lean)保持最大值，正时间的未读腿在能量坐标收缩。
这里没有假设张量已经对称。

**保留两种格点标签。** [未平均升阶](../../lean/SlabHeat3D/UnaveragedRise.lean)取
$X=\sum_i a_i^{\otimes3}\otimes K_{b_i}$。实部、虚部分别等于原升阶中的插入项。
对 $0\le t\le R$、$0\le h\le D_0-R$，在旧腿上同点读取后，
[逐时恒等式](../../lean/SlabHeat3D/InheritedRead.lean)给出
$\sum_i(S(t)^Ta_i)^{\otimes3}\otimes T_{ij}(t,h)$，其中 $j$ 是读取点。
若 $\sup_{0\le u\le D_0}p_2(K;u)\le H$，则
[旧腿平方和](../../lean/SlabHeat3D/InheritedMass.lean)满足
$\sum_{ij}\|T_{ij}(t,h)\|^2/V\le H^2$。
选升阶动量坐标只限制已有自由标签的求和，两个点都保留，体积只除一次。

**(167) 的平稳路径投影。** 在任意有限时点与格点上，记平稳两时 Gram 为 $L$，
初态行的 Gram 为 $G$。[初态投影余项](../../lean/SlabHeat3D/InitialTriple.lean)用原板的
lag_form_lower 证明 $L-G$ 半正定。三腿张量积对应逐元积 $\circ$。
[三腿投影](../../lean/SlabHeat3D/TripleGram.lean)用
$(L-G)\circ(L\circ L+L\circ G+G\circ G)$
证明逐元立方的差仍半正定。这在 Gram 上实现原文投影，保留两时协方差的符号。

[积分非负性](../../lean/SlabHeat3D/GramIntegralPositive.lean)把上述有限和传到时间积分。
对归一化时间测度积分 $N$ 个标签，得到 $N$ 个对角项和 $N(N-1)$ 个非对角项。
令 $N$ 任意大即得双重积分非负。[路径投影积分式](../../lean/SlabHeat3D/PathTripleIntegral.lean)
核对对角、乘积和各行可积，允许每个格点有独立的实 $L^2$ 时间系数。
[行列估计](../../lean/SlabHeat3D/CubeRows.lean)保留两种时间次序，负时差取转置。
由位置行列平方和及 (26)，逐元立方的时间核受
$C(1/\nu^2)^2(1+|s-t|)^{-7/6}$ 控制。
[时间 Schur 估计](../../lean/SlabHeat3D/CrossingQuadratic.lean)用该权在两侧的可积性。
[复系数和全部自由标签](../../lean/SlabHeat3D/ThreeFreeLabels.lean)逐坐标相加，代价不含自由标签数。
这里验证了 (177) 调用的 (167) 形式，其他旧腿已经传播并作为固定空间中的系数。

**代回原积分。** 写 $Y=\int_0^R w(t)e^{t\mathsf C}X\,dt$，令 $P_h$ 为上述指定旧腿的读取。
[积分恒等式](../../lean/SlabHeat3D/InheritedSignal.lean)与[平方界](../../lean/SlabHeat3D/InheritedTimeCost.lean)给出
\[
 \frac{\|P_hY\|^2}{V}\le
 12C(1/\nu^2)^2\,H^2\int_0^R |w(t)|^2\,dt .
\]
[统一旧腿估计](../../lean/SlabHeat3D/UniformInheritedRead.lean)调用已验证的原板 (26)。
固定 $\nu>0,A,B\ge0$ 后先取正的阈值和常数，再量化 $n,M,\epsilon$、次数、标记与置换。
在原板 $g=1$、$n\le AM$、非负小耦合和 $0<R\le Bn$ 下，
若 $|w|\le1$ 几乎处处，则归一化读取至多 $L_0\sqrt R\,H$。
允许对升阶单项及其标记一起作任意置换。

上式只处理指定旧腿。下节将它与碰到新腿的情形合并，再按原文迭代。

## 新腿、升阶平均与任意层的 (177)、(183)

**原文与记号。** 依次使用 [R10 (83)](../rounds/ROUND10_LONG_STATIC.md#L25-L30)、
[R20 (177)](../rounds/ROUND20_TRUE_ENDPOINT.md#L69-L98) 和
[R21 (183)](../rounds/ROUND21_MACRO_DENSITY.md#L50-L65)。
在 [LayerSequence](../../lean/SlabHeat3D/LayerSequence.lean) 中，数组从零开始，R 0 是纸面的首段。
$Y_0=K$ 是二次系数，$X_1=\mathsf R_2 K$，第 $l$ 次时间积分给 $Y_l$，
$X_{l+1}=\mathsf R_{2l+2}Y_l$。已核对指数中的生成元、次数 $2l+2$ 及下一次升阶。
下文 $|K|_V=\|K\|_{\rm HS}/\sqrt V$ 不含阶乘。首层的一条旧腿来自二次输入的动量切片。

### (83) 在 (177) 中用到的读数

对出生点 $i$ 和读取点 $j$，记 $u=t+h$。[新腿矩阵元](../../lean/SlabHeat3D/NewLegCovariance.lean)
正是 $a_j^TS(u)^Ta_i$ 或 $b_j^TS(u)^Ta_i$。前者用 (26)。
后者取 $f(s)=a_j^TS(u-s)^Ta_i$ 在 $s=0$ 的导数。
[后向导数](../../lean/SlabHeat3D/BackwardRowBound.lean)逐次把负漂移作用于读取行，
第一次给 $b_j$，因为 $Ca_j=-b_j$。这对应原文 $E^{qp}=-H'(u)$。
对 $0\le s\le u$，第十三次导数由能量漂移界的十三次方乘 $1/\nu^2$ 控制。
这里只调用 (83) 的动量列，未另证该式物理坐标下所有位置列的界。

按原节点取 $\delta=(1+u)^{-7/78}$。当 $u\ge24$，$0\le j\le12$ 时的所有采样时差
$u-j\delta$ 都在 $[0,u]$，且 $1+u-j\delta\ge(1+u)/2$。
[固定 Vandermonde 逆](../../lean/SlabHeat3D/BackwardNodes.lean)提取十二次 Taylor 多项式的线性系数。
[余项](../../lean/SlabHeat3D/NodeRemainder.lean)除以步长后至多为常数乘 $\delta^{12}$。
[步长平衡](../../lean/SlabHeat3D/MarkedTimeScale.lean)精确给出
\[
 \delta^{12}=\delta^{-1}(1+u)^{-7/6}=d(u)=(1+u)^{-14/13}.
\]
小时间直接用一次导数的统一界。常数只依赖固定参数和 (26) 的常数。

### 任意标记和对称升阶

- [坐标选择](../../lean/SlabHeat3D/FreshCoordinates.lean)在标记碰到新腿时取一条已标记新腿及一条未标记新腿。余下坐标的[单射](../../lean/SlabHeat3D/FreshRemainder.lean)保留第三条新腿和所有旧腿。另一条标记可来自其中任一处。
- [逐项恒等式](../../lean/SlabHeat3D/NewTripleRead.lean)把出生点 $i$ 留到自由新腿的求和。该求和与另一标记在 $j$ 上的平方和分别用[传播行矩阵界](../../lean/SlabHeat3D/ReadingFrame.lean)。已标记新腿贡献 $C d(t+h)$，未读旧腿收缩。[绝对时间积分](../../lean/SlabHeat3D/FreshTimeCost.lean)因而只付 $\int |w|d$。模至多一时这项至多 13。
- [旧腿重排](../../lean/SlabHeat3D/MatchOldLayout.lean)证明未碰到新腿的每种布局都可调用上一节的时间平方界。[两种情形](../../lean/SlabHeat3D/BothMarkedCases.lean)取最大，覆盖全部位置、动量及交换标记。首层只有一条旧腿，所以始终可用第一种界。
- [真实升阶](../../lean/SlabHeat3D/RaiseAverage.lean)精确等于对输入先平均、插入三腿、对输出再平均并乘负的输入次数。两次平均对[两腿最大值](../../lean/SlabHeat3D/AverageReading.lean)和完整范数均收缩，且[与时间积分交换](../../lean/SlabHeat3D/AverageLayer.lean)。[全张量平方界](../../lean/SlabHeat3D/FullTripleIntegral.lean)再用 (167)，这次所有旧腿都留在自由标签内。

设前层系数为 $Y$、次数为 $j$，其剩余窗读取界为 $H$。
[完整单层估计](../../lean/SlabHeat3D/RaisedPair.lean)与[全范数界](../../lean/SlabHeat3D/LayerSize.lean)
对本层 $Y'$ 给出
\[
 |Y'|_V\le j C_3\|w\|_2 |Y|_V,\qquad
 p_2(Y';h)\le j\max\left\{C_f\!\int |w|d\,|Y|_V,\ C_3\sqrt R\,H\right\}
\]
（第二式的后续层取 $|w|\le1$）。下一次直接升阶的范数也有当前次数乘固定常数的界。
这些常数都在板尺寸、次数和时间序列之前选取。

### 逐层预算与代回真实分阶

[联合归纳](../../lean/SlabHeat3D/AllLayerBudget.lean)允许 $r>0$ 是后续各段长度的任一下界，
首段仅要求平方可积。读取时间始终满足 $0\le h\le D_0-\sum_{b\le l}R_b$。
新腿项用 $D\le\sqrt{R_l}\max(A,D/\sqrt r)$，旧腿项继承前层的实际界。
[逐层常数](../../lean/SlabHeat3D/LayerBudget.lean)用 $\exp((L+6)l^2)$ 支付各次升阶，
其中 $L$ 汇总单层常数。加上 $X_{l+1}$ 后可按 R21 取 $C_l=\exp(c(l+1)^6)$。
[原板统一量词](../../lean/SlabHeat3D/LayerConclusion.lean)来自 (26)，保留 $g=1$、$n\le A_{\rm aspect}M$、
非负小耦合及固定倍数的穿越时间。以下结论都允许层数随尺寸变化。

- [R20 (177)](../../lean/SlabHeat3D/MinimumWindows.lean)取全部时长的实际最小值，首段也用单位模上界。已得 $|Y_l|_V+|X_{l+1}|_V\le C_l M(l)|K|_V$，读取至多 $13 C_l M(l)|K|_V/\sqrt{r(l)}$。这里 $M(l)=\prod_{b\le l}\sqrt{R_b}$。
- [R21 (183)](../../lean/SlabHeat3D/MacroLayerEstimate.lean)取 $r=R_l$，使用[原三角权和相位](../../lean/SlabHeat3D/TriangularLayerWeights.lean)。首段不超过 $Bn$，其余非增时长至少为一且总和不超过 $n$。全范数和至多 $C_lP_lD|K|_V$。读取首层至多 $C_1 A|K|_V$，以后至多 $C_lP_l(A+D/\sqrt{R_l})|K|_V$。这里 $P_l$ 略去首段，$A,D$ 保留原时间权且与相位无关。
- [代回 (176)](../../lean/SlabHeat3D/LayerGradeError.lean)验证每层 $Y_l$ 对称，下一真实正交观测量的首项恰为同一 $X_{l+1}$。在 $n>0$ 且 $\epsilon\exp(C(2l+3)^4)\le1/10$ 和原指数下界成立时，真实生成元减去谐项与真实升阶项的归一化平方积分开方至多
\[
 e^{C(2l+3)^4}C_l P_l |K|_V\,\epsilon
 \left(G_l+\epsilon D\right),
 \qquad G_1=A,\qquad G_l=A+D/\sqrt r\quad(l\ge2).
\]
这里按本层最高次数 $2l+2$ 调用 Gram 估计。系数迭代本身只需 (26) 的耦合范围，代回真实分阶才用增长阶小量条件。

[二次矩阵输入](../../lean/SlabHeat3D/QuadraticLayerInput.lean)已经证明算子范数至多 $G$ 时 $|K|_V\le\sqrt2 G$。
以下保留此因子，直至具体物理测试的统一界得到验证。

## R20 (178) 与 R21 (184) 的真实源、端点和逐层求和

### 真实源与带号等式

采用 [R13 (110)](../rounds/ROUND13_WEAK_TRANSPORT.md#L17-L24) 的 $T=Bn,\ \xi=\eta/n$。
[oscillatorySource 与 sourceRead](../../lean/SlabHeat3D/OscillatorySource.lean) 使用原非线性转移及反演，
\[
 S_\eta(x)=\int_0^T e^{i\xi t}P_t\sigma(x)\,dt,\qquad
 F(f)=[f,S_\eta]=V^{-1}\int S_\eta(x)f(\Theta x)\,d\mu(x).
\]
两槽均线性。由已验证的 (102)、反演保测度和 Cauchy–Schwarz，
$|F(f)|\le\sqrt{T/(n+1)}\|f\|_*$。这里 $V=(n+1)M^2$。
[交换积分](../../lean/SlabHeat3D/SourceReadTime.lean)用固定板、固定时间的可积支配函数。
对温和增长的光滑复测试，以真实详细平衡求导，得到
\[
 F(Lf)+i\xi F(f)=e^{i\xi T}[f,P_T\sigma]-[f,\sigma].
\]
[初端](../../lean/SlabHeat3D/PhysicalGradeRead.lean)在次数大于二时精确为零。
具体地，动量反演仍在同一真实正交阶内，而 $\sigma$ 属于至多二次的低阶测试。

[三角权分部](../../lean/SlabHeat3D/TriangleGenerator.lean)对每个张量次数验证
$(\mathsf C_j+i\xi)Y_l=\overline Y_l-X_l$。
这里 $\overline Y_l$ 是保留相位并除以 $R_l$ 的平均。上限处三角权为零，下限处为一。
把它与 (176) 代入同一 $O_jY_l$ 的真实分部，得到 [R20 (178)](../../lean/SlabHeat3D/LayerSourceIdentity.lean)
\[
 F(O_j X_l)=F(O_j\overline Y_l)-e^{i\xi T}[O_jY_l,P_T\sigma]
     +\epsilon F(O_{j+2}X_{l+1})+E_l,
\quad
 E_l=F(LO_jY_l-O_j\mathsf C_jY_l-\epsilon O_{j+2}X_{l+1}).
\]
程序的传入下标 $i=l-1\ge1$，物理次数 $j=2l+2$。每次都按真实最高项与正交性唯一确定观测量，
因此改变本层预算不会改变下一次调用中的 $O_{j+2}X_{l+1}$。

### 末端为何在频率积分后消失

[LatePhaseZero](../../lean/SlabHeat3D/LatePhaseZero.lean) 对每个标量系数 $f(\eta)$ 同时记录
$b f\in L^1$ 及所有 $s\ge T$ 上的
$\int e^{i\eta s/n} b(\eta) f(\eta)\,d\eta=0$。
若 $u$ 可积且只用非负时刻，乘以 $\int e^{i\eta t/n}u(t)\,dt$ 保持这一性质。
交换积分前的绝对积分至多 $\|bf\|_1\|u\|_1$，交换后用 $s+t\ge T$。

1. [输入](../../lean/SlabHeat3D/FrequencyInputs.lean)从时钟核在 $[B,\infty)$ 为零开始。
   每个二次坐标取非负时刻可积系数的 Fourier 积分，时域允许半轴或有限窗。
2. [升阶和逐层积分](../../lean/SlabHeat3D/LateLayer.lean)逐坐标保留该性质。
   对称化、带符号的三腿插入和每个固定时间的传播均为有限和。
   首层权 $w$ 只需在固定有限窗平方可积，且不依赖频率。
3. [真实投影与末端配对](../../lean/SlabHeat3D/LinearGradeEndpoint.lean)对输入复线性，
   包括全部低阶修正。在固定板和固定次数上将该泛函按坐标展开，
   由额外的 $e^{i\xi T}$ 在 $s=T$ 处得到[末端的零积分](../../lean/SlabHeat3D/TerminalCancellation.lean)。
   整个有限带号和同样可积且积分为零。
4. 对左侧的六次 Appell 读数也[单独证明可积性](../../lean/SlabHeat3D/AppellFrequencyRead.lean)。
   此处新增的时延来自完整的真实传播源。

### (184) 的实际量词

[首项与余项](../../lean/SlabHeat3D/SourceStepCosts.lean)分别使用 (173) 的六次 Appell 校正和最后一个真实正交读数。
[平均项](../../lean/SlabHeat3D/AverageWindowSize.lean)仅把最后一段的三角权换成单位相位，再除以该段长度，
所以获得 $1/\sqrt{R_l}$。真实范数由同一 Gram 估计还原阶乘。
[带号迭代](../../lean/SlabHeat3D/BeforeFrequencyIntegration.lean)把全部末端移到左侧与首项相加。
[频率积分](../../lean/SlabHeat3D/IntegratedLayerBound.lean)消掉这整个末端和。
[逐层常数](../../lean/SlabHeat3D/LocalLayerConstants.lean)按本层吸收阶乘和 Gram 误差。

[macro_density_sum](../../lean/SlabHeat3D/MacroDensitySum.lean)先固定 $\nu>0,B>0$ 和长宽上界，再选小耦合阈值及常数。
取 $g=1,\ n,M>0,\ n\le A_{\rm aspect}M$ 和原非负小耦合。
允许 $k\ge1$ 随尺寸变化，需 $\epsilon e^{C(2k+5)^4}\le1/10$。
首段为 $T$，其余段非增、至少为一且总长不超过 $n$。
设二次输入的算子范数至多 $G$，保留上面的时间表示、可积性和时钟核支撑条件。
记 $q_l=\epsilon\sqrt{R_l}$，$C_l=\exp(c(l+1)^6)$，$A,D$ 同 (183)。
对由该二次输入两次升阶形成的六次 Appell 读数，已证明其频率积分的绝对值至多
\[
 \|b\|_1\sqrt{T/(n+1)}\,\sqrt2 G
 \left[
 C_1\epsilon D+
 \sum_{l=2}^k C_l\left(
 \frac{D}{\sqrt{R_l}}\prod_{h=2}^{l-1}q_h+
 (A+D/\sqrt{R_l}+\epsilon D)\prod_{h=2}^l q_h
 \right)+C_{k+1}D\prod_{h=2}^k q_h
 \right].
\]
只在最高阶检查小量范围。上式中每个 $C_l$ 都按该层编号取。
[乘积与下标](../../lean/SlabHeat3D/MacroSumCost.lean)包含 $k=1$ 时的空和、空积。

**还缺原对象的哪些步骤。** 需从 [R13 (111)](../rounds/ROUND13_WEAK_TRANSPORT.md#L24-L37) 的
$F_\partial$ 与 $F_g$ 得到具体能量坐标系数，保留后者的 $1/n$，证明时间可积性和一致矩阵界。
还要把第一次升阶与 $W_F$ 的谐 Wick 四次系数、第二次与 [R15 (130)](../rounds/ROUND15_SIXTH_WINDOW.md#L18-L27)
的全部选择、符号及空间镜像对应起来。对 [R11 (88)](../rounds/ROUND11_TWO_TIMES.md#L17-L27) 的 $b_n$
和 R13 的 $\beta_\psi$，需构造并验证实际核、支撑及一致 $L^1$ 界。
因此对原式 (181) 的两类测试，(184) 仍有上述输入待付。

## R21 第四节的增长阶、(185)、(182) 和 (186)

以下只推进①。沿用上节的真实源和两个输入条件，按[原文第四节](../rounds/ROUND21_MACRO_DENSITY.md#L82-L108)
消去 (184) 中的选层、时长、最高阶小量和求和条件。

### 选层与最高次数

[首次达到阈值](../../lean/SlabHeat3D/GrowingCutoff.lean)中的 windowCount 为 $m=k-1$。
取 $\rho=7/5$。论文第 $l=i+2$ 层用 $a_l=2\rho^i$。
$S_m=\sum_{i<m}2\rho^i=5(\rho^m-1)$，$m$ 是使 $S_m\ge(3/2)\log n$ 的最小非负整数。
[时长](../../lean/SlabHeat3D/GrowingDurations.lean)在下标零为 $T=Bn$，在 $i+1$ 为 $ne^{-a_l}$。
后续窗递减，总长至多 $n$，所以只调用到 $(B+1)n$ 的谐估计。
由最小性，所有用过的后续窗至少为 $e^{-2}n^{2/5}$，最终均大于等于一。

[层数增长](../../lean/SlabHeat3D/CutoffGrowth.lean)给出 $m\to\infty$、$k=O(\log\log n)$
以及任意固定次幂 $(m+3)^d=o(\log n)$。取固定 $H\ge1$，使 $0\le\epsilon\sqrt n\le H$。
对 $J=2k+4$，[最高阶检查](../../lean/SlabHeat3D/DegreeSmallness.lean)给出充分大尺寸时
$\epsilon\exp(C(J+1)^4)\le1/10$，并可满足任一固定的正小耦合阈值。
这一步把第二节累积量与整块矩阵估计允许的任意阶范围用于实际增长的次数。

### (185) 与 (182)

写 $C_l=\exp(c(l+1)^6)$。由 $S_m$ 的下界，末项的乘积至多 $H^m n^{-3/4}$。
[末项比例](../../lean/SlabHeat3D/GrowingLastTerm.lean)为
\[
 r_n=\exp(c(m+3)^6+m\log H-\tfrac14\log n)=n^{-1/4+o(1)}\to0.
\]
[physical_last_term](../../lean/SlabHeat3D/PhysicalTailCosts.lean)把它用于最后一次升阶后的完整真实配对。
其范数至多 $\sqrt{T/(n+1)}\,\mathrm{layerSize}(K)(D/\sqrt n)r_n$。
这里 $D=\|w\|_2$。没有由此消去前层。

[共同可求和上界](../../lean/SlabHeat3D/SummableLayerWeights.lean)用恒等式 $a_{i+2}-S_i=5-3\rho^i$。
记 $A_w=\int_0^T (1+s)^{-14/13}|w(s)|\,ds$，则
[每层的两个费用之和](../../lean/SlabHeat3D/GrowingStepBound.lean)至多
\[
 3u_i(A_w+D/\sqrt n),\qquad
 u_i=C_{i+2}H^{i+2}\exp((5-3\rho^i)/2),\qquad \sum_i u_i<\infty .
\]
[求和](../../lean/SlabHeat3D/GrowingSumBound.lean)包括初始修正 $C_1\epsilon D$。
[macro_weight_estimate](../../lean/SlabHeat3D/MacroWeightEstimate.lean)将上述选择代入 (184)。
固定 $\nu,B>0$、纵横比上界 $A$ 与 $H$，取 $g=1$。存在与尺寸无关的常数 $C$，充分大 $n$ 时，
对 $n\le AM$、上述耦合和任意不依赖 $\eta$ 的 $L^2[0,T]$ 权，
能量坐标的频率被积函数可积且满足
\[
 \left|\int \mathrm{densityFrequency}(\eta)\,d\eta\right|
 \le C\|b\|_1\,G\,(D/\sqrt n+A_w).
\]
这里仍要求 $K(\eta)$ 来自非负时间上的逐坐标可积系数，矩阵算子范数至多 $G$。
可积的 $b$ 满足 $\int e^{i\eta t}b(\eta)d\eta=0$ 对所有 $t\ge B$ 成立。
被积函数保留 $\eta/n$、两次升阶、六次 Appell 和完整真实源，定义中已无选层参数。

### (186) 的带号截断

[保留项](../../lean/SlabHeat3D/RetainedLayers.lean)从六次 Appell 减去初始真实六阶配对，留下实际低阶修正。
再加上 $i<p$ 的带号平均与生成元余项，各乘 $\epsilon^i$。这里论文的 $L=p+1$。
逐频率的精确等式仍有末端项。[可积性](../../lean/SlabHeat3D/IncomingFrequency.lean)与上节的端点消去
允许在共同频率积分后去掉它。[略去项估计](../../lean/SlabHeat3D/OmittedLayerBound.lean)
对 $p\le m$ 保留第 $p$ 项起的整段和以及最后真实余项。

当 $|w|\le1$ 几乎处处、$\|b\|_1\le L_b$ 时，
[积分后略去总量的模](../../lean/SlabHeat3D/UnitOmittedBound.lean)至多
\[
 L_b\sqrt B\,\sqrt2 G(13+\sqrt B)
 \left(3\sum_{i\ge p}u_i+r_n\right).
\]
[两重极限](../../lean/SlabHeat3D/SignedTailLimit.lean)先在固定保留层数下对尺寸取上极限，
然后令 $p\to\infty$，结果为零。signed_tail_small 对同一组界下的输入一致。
signed_tail_limit 允许任意趋于无穷的尺寸序列。SignedInput 中的 $3\epsilon<\nu^4$ 用于定义能量根，
由上述尺度条件最终满足，可以从该处开始取序列。结论没有把任何保留项中的真实源换成谐源。

## R21 (181) 的带号密度和第五节

### 原式中已经接上的输入

[DensityInput](../../lean/SlabHeat3D/DensityInput.lean)把上一节的板、耦合、二次系数和时钟条件与时间权分开。
固定 $\nu,B>0$、$g=1$，取 $n\le AM$、$\epsilon\ge0$、$\epsilon\sqrt n\le H$、$H\ge1$，
并在能量根有定义的范围 $3\epsilon<\nu^4$ 内工作。令 $T=Bn$、$\xi=\eta/n$。
$K(\eta)$ 由非负时间集上的逐坐标可积系数乘 $e^{i\xi t}$ 积分产生，矩阵界记作 $G$。
时钟密度满足 $\|b\|_1\le L$，其 Fourier 核在 $[B,\infty)$ 为零。
这里的 $A,H,L,G$ 固定在尺寸之前。时间密度、短段小量和长段平方界均为下述证明的结论。

### (181) 第二个等号

在能量坐标记升阶为 $R$，四阶谐系数传播为 $P_s^{(4)}$。
[signedTimeDensity](../../lean/SlabHeat3D/SignedTimeDensity.lean)直接定义
\[
 j_n(s)=\int b(\eta)e^{i\xi s}
  [\mathcal A_6(RP_s^{(4)}RK(\eta)),S_\eta]\,d\eta .
\]
这里的配对保留整板体积除数、动量反演和完整真实源。$s$ 是左时间，源的积分上限始终为 $T$。
[Appell 读数](../../lean/SlabHeat3D/AppellReadMap.lean)在固定频率上按系数展开为复线性映射。
[传播的坐标展开](../../lean/SlabHeat3D/PropagatedSection.lean)把每项写成 $a(s)e^{i\xi s}f(\eta)$。
其中 $a$ 连续，$f$ 含时钟、输入和真实源。$f$ 的可积性由上节对实际配对的延迟积分结论给出。
对任意 $w\in L^2[0,T]$，$wa$ 可积。
[支配收敛与 Fubini](../../lean/SlabHeat3D/DensityFubini.lean)给出 $j_n$ 连续且加权双重积分绝对可积。
这里的有限坐标分解只在固定尺寸验证交换。
[time_density_identity](../../lean/SlabHeat3D/TimeDensityIdentity.lean)遂得
$I_n(w)=\int_0^T w(s)j_n(s)\,ds$，再将此前尺寸一致的 (182) 用于同一个 $j_n$。

### 短段按 R20 (179) 消去

[原证明](../rounds/ROUND20_TRUE_ENDPOINT.md#L100-L133)取 $0<\delta<1$、
$U=n^{1-\delta}$、$R=n^{1-\delta/2}$。在首个 $[0,T]$ 上将单位有界权延零，
故 $D\le\sqrt U$、$A_w\le13$。这保留 (178) 消去末端所需的 $T$。
后续使用相等的时长 $R$。[时长与固定次数检查](../../lean/SlabHeat3D/ShortLayerSchedule.lean)
给出任意固定 $m=k-1$ 时最终 $mR\le n$，并满足第二节预算。
记 $z=n^{-\delta/4}$，则 $\sqrt{U/R}=z$、$\epsilon\sqrt R\le Hz$。
[逐层和](../../lean/SlabHeat3D/ShortLayerSum.lean)把 (184) 在该选择下的初项及有限和控制到趋零，
末项保留 $H^m n^{(1-\delta)/2-m\delta/4}$，只要 $m>2(1-\delta)/\delta$ 就趋零。
[short_weighted_estimate](../../lean/SlabHeat3D/ShortWeightedEstimate.lean)在完整源上实现这一估计。

[消相位测试](../../lean/SlabHeat3D/ShortPhaseTest.lean)在短段取 $\overline{j_n}/|j_n|$，零点定义为零。
它与 $\eta$ 无关，故可用于原来的末端抵消。得到 $\int_0^U|j_n|\to0$。
按 [R21 第五节](../rounds/ROUND21_MACRO_DENSITY.md#L110-L131)取 $\delta=1/10$，
实现中用 $m=19$、$k=20$，满足原文严格不等式，末项的幂次为 $-1/40$。
这里的固定层数只用于短段。长段沿用第四节随尺寸增长的层数。

### 长段 (187)、缩放 (188) 与任意集合 (189)

写 $u=n^{9/10}$。[衰减平方积分](../../lean/SlabHeat3D/LongDecayMass.lean)给出
$\int_u^T d(s)^2ds\le(13/15)u^{-15/13}$，所以其平方根至多 $1/\sqrt n$。
由 Cauchy–Schwarz，长段权满足 $A_w\le D/\sqrt n$。
[对偶](../../lean/SlabHeat3D/LongDensityDual.lean)取 $w={\bf1}_{[u,T]}\overline{j_n}$。
连续性保证固定板上可用此权，代入 (182) 得
$\int_u^T|j_n|^2\le C^2/n$，包括范数为零的情形。

[缩放恒等式](../../lean/SlabHeat3D/DensityRescaling.lean)取
$g_n(x)=n j_n(nx){\bf1}_{nx\ge u}$，证明
\[
 \int_0^B |g_n|^2=n\int_u^T |j_n|^2,\qquad
 \int_0^B|n j_n(nx)-g_n(x)|\,dx=\int_0^u|j_n|.
\]
[任意集合估计](../../lean/SlabHeat3D/DensityOnSets.lean)把可测 $E\subset[0,T]$ 划为两段，
长段再用 Cauchy–Schwarz。[统一结论](../../lean/SlabHeat3D/MacroDensityConclusion.lean)
给出同一 $C$ 和 $e_n\to0$，使短段误差至多 $e_n$，且
$\int_E|j_n|\le e_n+C\sqrt{|E|/n}$。特别地，沿任意趋于无穷的尺寸序列，
即使 $E_n$ 不连通，$|E_n|/n\to0$ 也推出其上的绝对积分趋零。

### 弱极限、有限合并和仍缺的接合

原文由 (188) 得出弱子列测度极限有平方可积密度。
[闭球紧性](../../lean/SlabHeat3D/DensityDualBall.lean)用 Hilbert 空间表示和弱星紧性取共同聚点。
[连续测试](../../lean/SlabHeat3D/WeakDensityRepresentation.lean)上的短段误差由一致范数乘 $e_n$ 控制。
因此若一条子列在每个连续测试上有极限，则同一个 $L^2[0,B]$ 函数表示全部极限值。
这是以测试积分表达的密度结论，不要求整列收敛。

[有限合并](../../lean/SlabHeat3D/FiniteDensitySum.lean)先对短段用三角不等式，对长段用有限和平方界。
[实际输入的结论](../../lean/SlabHeat3D/MacroDensityLimits.lean)允许固定有限多个输入和一致有界的尺寸相关系数，
可容纳 $n/N$。常数可随测试数改变。尚未把原式 (119) 的具体组合和归一化代入。

在这一步，应用上述结论仍需构造 [R13 (111)](../rounds/ROUND13_WEAK_TRANSPORT.md#L24-L37) 两族输入并验证时间表示、
矩阵与时钟核条件。还要核对 [R15 (130)](../rounds/ROUND15_SIXTH_WINDOW.md#L18-L27) 四个带标签选择、
两次力的符号、Wick 系数和空间镜像。[(190)](../rounds/ROUND21_MACRO_DENSITY.md#L133-L146)
需要 (119)、(128)、(154) 与真实中窗的接合，仍待验证。密度平方可积允许非零带号积分。
在其他表示上删除时间集时还须核对分部端点。

## R13 (111) 与 R15 (130) 代入 R21 (181)

这一步只改变①。沿用上文对任意最高次数和增长阶的估计。这里的四个标签来自原式指定的两次力作用，决定送入该估计的六次系数。

### 二次输入的积分和矩阵界

按 [R9 的二次约定](../rounds/ROUND9_SECOND_COLLISION.md#L77-L83)，在能量坐标写
$W_2(F,z)=\frac12\sum_{ab}F_{ab}(z_a z_b-\delta_{ab})$，取转置对称的复矩阵。
[系数传播](../../lean/SlabHeat3D/QuadraticTransport.lean)把两个槽同时作用的结果写为
$\frac12 S(t)^T F S(t)$。这里 $S$ 作用在状态上，系数行按其转置传播。
[频率积分](../../lean/SlabHeat3D/IntegratedHessian.lean)保留 $\xi=\eta/n$。
[二次 Wick 积分等式](../../lean/SlabHeat3D/WickHessianIntegral.lean)逐项处理常数收缩和可积性。

* [端面](../../lean/SlabHeat3D/FaceQuadraticInput.lean)的初始矩阵是两面动量上的带号对角和，左正右负。代入 $W_2$ 恰为原 $\sigma$。
  按 [R5 (39)](../rounds/ROUND5_SIGNED_PAIR.md#L32-L40) 和 [R6 (44)](../rounds/ROUND6_FIRST_COLLISION.md#L26-L34)，
  [两端耗散](../../lean/SlabHeat3D/FullFaceTrace.lean)在全部能量坐标上给出半轴积分的逐项绝对可积性和
  $\|\int_0^\infty e^{i\xi t}T(t)^*JT(t)\,dt\|\le1/2$。
  这个 $1/2$ 来自耗散。再乘 $W_2$ 的 $1/2$ 才得到二次槽矩阵的界。
* [一般测试](../../lean/SlabHeat3D/BulkQuadraticInput.lean)从初始对称矩阵 $F$ 和 $\|F\|\le G$ 出发。
  收缩性给 $\|n^{-1}\int_0^{Bn} e^{i\xi t} S(t)^T F S(t)\,dt\|\le BG$。
  Lean 用 $(0,Bn]$ 和 $(0,\infty)$，零端点为零测集。
  [双线性界转算子界](../../lean/SlabHeat3D/InputPairBound.lean)只在选对偶向量时取共轭。原输入保持复线性。

所以对满足原尺度的板和给定时钟，[两种 DensityInput](../../lean/SlabHeat3D/QuadraticDensityInput.lean)
已分别给出槽界 $(1/2)/2$ 和 $BG/2$，无需另假设频率积分后的矩阵界。
一般测试的 $G$ 仍须在原 $\mathcal Q_n(g)$ 上证明。

### 两次力的符号与四个标签

按 [R14 第一节](../rounds/ROUND14_FOURTH_RETURN.md#L16-L26) 在能量坐标取位置行 $e_i$，
取 $Y_i$ 为积分 Hessian 的动量行。第一次升阶的系数为
$-\operatorname{Sym}\sum_i e_i^{\otimes3}\otimes Y_i$。
[第一次求导](../../lean/SlabHeat3D/FirstLabelRise.lean)的重数二消去二次约定中的二分之一。
[传播各行](../../lean/SlabHeat3D/FourLabelRows.lean)得到 $f_i=(a_i,a_i,a_i,b_i)$，其中
$a_i=e_i S(s)$，$b_i=Y_i S(s)$。

[按标签拆排列](../../lean/SlabHeat3D/LabelSlice.lean)把首槽的平均乘以槽数，得到所有被选标签上剩余槽平均的和。
[外层对称化](../../lean/SlabHeat3D/AttachSymmetry.lean)吸收余槽的排列，故可把所选标签与首位互换来排列余行。
第二次求导对每个 $d\in\{0,1,2,3\}$ 取 $f_{i,d}$ 在 $l$ 的动量分量，留下另外三行，再接 $e_l^{\otimes3}$。
两次负号相消。[系数等式](../../lean/SlabHeat3D/LabelledSixth.lean)正是 [R15 (130)](../rounds/ROUND15_SIXTH_WINDOW.md#L20-L28)
的对称张量，三次相同的位置行各算一次。

### 代回真实源后还缺什么

[逐频等式与积分](../../lean/SlabHeat3D/LabelledDensity.lean)把该张量放进真实 Gibbs 的六次 Appell 读数。
保留完整源、同一 $\eta$、相位和 $Bn$。对固定 $\nu,B>0$、$A,L\ge0$、$H\ge1$，一般测试另固定 $G\ge0$，
[两族估计](../../lean/SlabHeat3D/LabelledDensityBounds.lean)各自先给出 $C\ge0$、$e_n\to0$，再对所有充分大的 $n$、
$n\le AM$、$0\le\epsilon$、$\epsilon\sqrt n\le H$、$3\epsilon<\nu^4$ 的板和允许的时钟给出
$j_n$ 连续、短段绝对积分至多 $e_n$、长段平方积分至多 $C^2/n$。
分界沿用 $u_n=n^{9/10}$。由[原缩放结论](../../lean/SlabHeat3D/TimeDensityBounds.lean)可取 (188)–(189)。

1. 上述等式已核对能量坐标中的系数。谐转移作用在 Wick 多项式上的等式已在下节接回原 $P^H$。两次力的谐投影及其坐标对应仍须接回原 $D_{64}$。
2. 按 [R12 第五节](../rounds/ROUND12_TRUE_QUADRATIC.md#L104-L108)构造单位帧和单元平均，验证转置对称、整板镜像奇、保实版本和初始界。还要追踪镜像在后续读数上的作用。
3. 时钟输入要求 $b$ 可积、$\int |b|\le L$ 且 $\int e^{i\eta t}b(\eta)\,d\eta=0$ 对 $t\ge B$ 成立。须分别用 [R11 (88)](../rounds/ROUND11_TWO_TIMES.md#L16-L28) 的 $b_n$ 和 [R13](../rounds/ROUND13_WEAK_TRANSPORT.md#L31-L36) 的 $\beta_\psi$ 构造并验证。
4. [R21 (190)](../rounds/ROUND21_MACRO_DENSITY.md#L133-L146) 仍需 [R13 (119)](../rounds/ROUND13_WEAK_TRANSPORT.md#L149-L166)、[R14 (128)](../rounds/ROUND14_FOURTH_RETURN.md#L126-L133)、[R17 (154)](../rounds/ROUND17_RIGHT_SOURCE.md#L114-L121) 对中窗的接合，保留合并中的 $n/N$、外部 $\epsilon^2N$ 和先尺寸后测试近似的次序。宏观带号积分趋零另需原文后续论证。

## R9 第三节的条件期望与 R13 (111)

[R9 第三节](../rounds/ROUND9_SECOND_COLLISION.md#L58-L65) 在谐 Wick 张量的每条腿上作用 $S(t)^T$。
这里证明原端面噪声平均确实给出该算子。用途是把 (111) 的谐转移和 (130) 中间的四次传播接回已经验证的矩阵及标签等式。次数是任意有限的，等式没有随次数或尺寸变化的误差。

### 原轨道与完整协方差

令 $U=K_H^{1/2}$，$z=(Uq,p)$，固定初态 $x$ 和 $t\ge0$。
对能量坐标 $a$、浴端口 $o$，令 $q_o(r)=(S(t-r)e_{p_o})_a$、$p_o=-q_o'$。
[原谐轨道](../../lean/SlabHeat3D/ReferenceEnergyPath.lean)的该坐标等于
$$
 (S(t)z)_a+\sqrt2\sum_o\left[q_o(t)W_o(t)+\int_0^t p_o(r)W_o(r)\,dr\right].
$$
这里 $W_o$ 是原浴路径。等式在一个共同的满测集上对所有初态和时刻成立。
位置读数中 $q_o(t)=0$，动量读数必须保留终点项。

[端点与积分的交叉项](../../lean/SlabHeat3D/TerminalPort.lean)用 Brownian 协方差 $\min(r,s)$ 和分部积分计算。
对两条响应 $q,\tilde q$，同一端口方括号的协方差恰为 $\int_0^t q(r)\tilde q(r)\,dr$。
[单端口](../../lean/SlabHeat3D/TerminalGaussian.lean)的任意有限线性组合位于该布朗路径张成的闭 Gaussian 空间。
[合并端口](../../lean/SlabHeat3D/TerminalNoise.lean)时使用完整端口路径的独立性。
由对偶耗散恒等式，噪声协方差正好补回初态传播失去的部分。
于是初态服从原谐参考律且与浴独立时，[任意标签的联合矩](../../lean/SlabHeat3D/HarmonicTransitionLaw.lean)与标准能量 Gaussian 一致，包括混合位置动量和重复坐标。

### 条件 Wick 生成式

就每个有限标签集取生成式中每个标签各出现一次的系数。以 $\star$ 表示遍历所有标签子集与补集的乘法。
记 $F$ 为传播初态的线性读数，$G$ 为独立的浴项，$M$ 为矩系数，$E_F(x)$ 为未归一化的逐点乘积系数。
由独立性 $M_{F+G}=M_F\star M_G$。固定 $x$ 后积分，分子给 $E_F(x)\star M_G$。
[归一化消去](../../lean/SlabHeat3D/IndependentLabels.lean)给
$$
 (E_F(x)\star M_G)\star M_{F+G}^{-1}=E_F(x)\star M_F^{-1}.
$$
各有限乘积的可积性由 Gaussian 矩给出。这个计算直接处理 R9 所用的混合导数。
[展开每个标签](../../lean/SlabHeat3D/FreeWickExpansion.lean)并回代，得到
[任意阶复张量的转移等式](../../lean/SlabHeat3D/ConditionalWick.lean)
$$
 \int :K:_H\bigl(X_t^H(x,w)\bigr)\,dP_{\rm bath}(w)
 =:\bigl((S(t)^T)^{\otimes k}K\bigr):_H(x).
$$
两边在每个确定初态上相等。左边已证绝对可积，$X^H$ 是已证满足原谐方程且唯一的 referencePath。

### 代回位置

* [二次系数](../../lean/SlabHeat3D/QuadraticWickChart.lean)的收缩是 $\delta_{ab}$。代回 [R13 (111)](../../lean/SlabHeat3D/HarmonicQuadraticInput.lean) 后，原 $P_s^H\sigma$ 的半轴积分恰为端面 Hessian 对应的 Wick 多项式。一般二次测试同样成立，保留 $1/n$、上限 $Bn$ 和 $\xi=\eta/n$。两种时间积分均已证绝对可积。仍需 R12 的具体初始帧矩阵。
* [四次传播](../../lean/SlabHeat3D/HarmonicFourthInput.lean)从第一次升阶给出的 Wick 张量得到 R14 的三条 $a_i$ 和一条 $b_i$，保留第一次负号。这一步只使用已给出的升阶系数。下一步按 R9 的原力作用证明这两次升阶各自等于最高谐投影，才可把 R15 (130) 的系数等式读成原 $D_{64}$。不把谐参考律替换到 R21 的真实源上。

## 从 R1 原力到 R13 (110) 的六次谐投影

设 $U=K_H^{1/2}$，$\rho=\mu_H$。本节用 $:K:_H$ 表示能量坐标的谐 Wick 多项式。固定同一块板、同一自洽 $c_i=(K_H^{-1})_{ii}$ 和同一对原浴。两次作用都用 [R1 的定义](../rounds/ROUND1_CROSSING.md#L36)
$$
 Bf=-\sum_i(q_i^3-3c_iq_i)\partial_{p_i}f .
$$
$\epsilon$ 在 $B$ 外。无需除以 $\epsilon$。

1. [最高投影的检验](../../lean/SlabHeat3D/HarmonicTopProjection.lean)按 [R9 第三节](../rounds/ROUND9_SECOND_COLLISION.md#L60-L65) 的 Gaussian 配对，对每个低次标签列递推到空列，再用归一 Wick 列张成整个低次多项式空间。对 $k+1$ 阶候选 $:K:_H$，证明余项 $r$ 次数至多 $k$，且对每个同阶复张量 $L$，$\overline r:L:_H$ 可积、积分为零。这给出了原谐测度下的正交投影。这里的共轭只用于正交性检验。(110) 的源配对仍按双线性取值。
2. [原力](../../lean/SlabHeat3D/HartreePerturbation.lean)用原相空间的动量方向导数。线性修正保持次数上界，三次乘子和一次微分合计至多升两阶。最高齐次项由既有的三条位置腿插入公式给出，包含负号、被微分腿的重数及对称化。[升阶与传播](../../lean/SlabHeat3D/HarmonicRise.lean)由此对任意输入次数证明最高投影的规则，所有收缩余项留在低次空间。[原谐转移](../../lean/SlabHeat3D/WickFiltration.lean)保持该空间，逐初态的浴积分绝对收敛。
3. 对 $F=:\tfrac12 H:_H$，第一次力留下至多三次的余项，传播后再施力至多五次。于是对所有 $s\ge0$，
$$
 \Pi_6^H B P_s^H B F
 =:\operatorname{Sym} X(s):_H=D_{64}(s).
$$
[逐时命题](../../lean/SlabHeat3D/HarmonicSixthProjection.lean)已代入 (111) 的端面半轴积分和带 $1/n$ 的一般体内二次积分。$H$ 对称时 $X(s)$ 正是 [R15 (130)](../rounds/ROUND15_SIXTH_WINDOW.md#L20-L28) 的四个带标签选择之和，两次负号相消。一般体内输入仍需指定 R12 的帧。
4. [带权积分](../../lean/SlabHeat3D/IntegratedWickForce.lean)把每个相点处的 $B:K:_H$ 写成有限维系数的连续线性函数。[低次余项](../../lean/SlabHeat3D/IntegratedForceLower.lean)用同一个积分规则处理。因此对每个 $w\in L^2[0,T]$ 和固定频率 $\xi$，下式左边的被投影积分在每个初态绝对收敛，右边的系数积分也绝对收敛，
$$
 \Pi_6^H\int_0^T w(s)e^{i\xi s}B P_s^H B F\,ds
 =:X_1:_H,\qquad
 X_1=\int_0^T w(s)e^{i\xi s}\operatorname{Sym} X(s)\,ds .
$$
[积分投影](../../lean/SlabHeat3D/IntegratedSixthProjection.lean)中 $w=1$ 给 (110) 的六次部分及 (129) 的截窗输入。一般权得到 R20 迭代的同一个 nextLayerX 在第 1 层的值。故 [R21 (181)](../rounds/ROUND21_MACRO_DENSITY.md#L17-L25) 的真实源读数使用 $\mathcal A_6(X_1)$，保留原 Gibbs 律、频率积分、时钟权与原 $S_\eta$。

**未付依赖。** 同一系数在两种测度下定义不同多项式。仍需 [R17 (146)、(154)](../rounds/ROUND17_RIGHT_SOURCE.md#L15-L23) 的实际替换控制、[R14 (128)](../rounds/ROUND14_FOURTH_RETURN.md#L126-L132) 的四次项消去以及 [R13 (119)](../rounds/ROUND13_WEAK_TRANSPORT.md#L156-L165)。目前没有据此取得 (190) 或其宏观带号积分的消失。

## R6 (51) 的固定板帧与 R12 第五节的体内测试

### 精确帧

取 $N=n+1$，$V=NM^2$。对一个周期满足 $\sum_{r=0}^{n}|u(r)|^2=1$ 的包络，在能量坐标的格点 $(r,a)$ 上使用 [R6 (51) 后的波包](../rounds/ROUND6_FIRST_COLLISION.md#L93-L99)
$$
 v_{b,p,s,k_1}(r,a)
 =u((r-b)\bmod N)e^{ik_1r}
 \frac{e^{2\pi i p\cdot a/M}}{M}\frac{(1,-is)^T}{\sqrt2}.
$$
$k_1$ 取周长 $2\pi$ 的圆上的概率 Haar 测度。整数中心、两维横波网格和 $s=\pm1$ 各取计数测度，合记 $\nu_n$。[三个因子](../../lean/SlabHeat3D/PacketFactors.lean)分别使用连续 Fourier 正交、原横向离散 Fourier 反演和两极化相消。法向积分先消掉不同层，再对中心求和得一。因此[逐坐标单位分解](../../lean/SlabHeat3D/SlabPacket.lean)和[归一化 HS 平均](../../lean/SlabHeat3D/PacketParseval.lean)对每块板精确成立，
$$
 \|v\|=1,\qquad \int vv^*d\nu_n=I,\qquad
 V^{-1}\int\|Av\|^2d\nu_n=V^{-1}\|A\|_{\rm HS}^2 .
$$
没有对极化再除以二。帧计算包括掠射频率。

### R12 的矩阵界

* 按 [R12 第五节](../rounds/ROUND12_TRUE_QUADRATIC.md#L102-L108)，输入取已投到镜像奇部的标量测试，如 (111) 的 $g$。当前证明覆盖定义在实位置坐标与三个角圆上的连续函数，位置只读取 $[0,1]$。正支读 $g(X,k)$，负支读 $g(X,-k)$。原文未指定单元端点。此处取位置中心 $b$ 对应 $[b/N,(b+1)/N]$，横向频率 $p_j$ 对应 $2\pi[p_j/M,(p_j+1)/M]$，端点零测。法向频率保持连续。用[逐单元 Jensen](../../lean/SlabHeat3D/PacketCell.lean)及[三次求和](../../lean/SlabHeat3D/PacketCellEnergy.lean)，再由 $y\mapsto1-y$ 与 Haar 反演证明[两支贡献相等](../../lean/SlabHeat3D/PacketSymbol.lean)。于是 $\int |g_v|^2d\nu_n\le 2V\|g\|_2^2$，其中 $\|g\|_2^2$ 在 Lean 中用归一角坐标写成 symbolEnergy。
* 令 $A=\int g_v vv^*d\nu_n$。[帧合成收缩](../../lean/SlabHeat3D/PacketSynthesis.lean)逐列给 $\|A\|_{\rm HS}^2\le\int|g_v|^2d\nu_n$，因为每个 $v$ 范数为一。[双线性测试](../../lean/SlabHeat3D/PacketMatrix.lean)给算子界。[取转置对称、整板镜像奇部](../../lean/SlabHeat3D/PacketProjections.lean)均不增大这两个范数。所得 Hessian $H_n(g)$ 满足[尺寸一致界](../../lean/SlabHeat3D/PacketQuantization.lean)
$$
 V^{-1}\|H_n(g)\|_{\rm HS}^2\le 2\|g\|_2^2,\qquad
 \|H_n(g)\|_{\rm op}\le G\quad (|g|\le G).
$$
* 原矩阵对共轭符号取伴随。因此转置对称后，原文保实化的两个加数相等。已验证[共轭相容和复线性](../../lean/SlabHeat3D/PacketReality.lean)。由自洽剖面的镜像不变和非负平方根的唯一性，真正的 $D_H$ 与整板反射相容。[原相空间测试](../../lean/SlabHeat3D/PacketMirrorTest.lean) $\mathcal Q_n(g)=\tfrac12:Z'^T H_n(g)Z':_H$ 在反射下变号。

### 下游与边界

[代回 (111)、(130)、(181)](../../lean/SlabHeat3D/PacketDensityInput.lean)保留 $1/n$、$Bn$、$\eta/n$、真实源及原 Gibbs Appell。对 (187) 的密度界，只需给定标量上界 $G$。常数与趋零序列的选择先于板、归一包络、连续测试和满足原条件的时钟。实际时钟及其条件仍须验证。

以上只完成 (51) 后的精确帧计算。要得到 (51) 本身，仍需 [R6 原宽度](../rounds/ROUND6_FIRST_COLLISION.md#L44-L46)的周期卷绕估计、移动包的端面作用、(50)、有限平移近似和相应极限。R12 也须验证量化矩阵的符号，处理转置和镜像下的有限偏移，再按原文延拓到所需的 $L^2$ 符号。未把一般归一包络或连续输入当作这些极限的证明。初始二次测试的镜像奇性尚须传到传播、力和分阶配对中。

## R6 原包络与固定法向平移

对应 [R6 第二节](../rounds/ROUND6_FIRST_COLLISION.md#L44-L46) 和 [(51) 前后](../rounds/ROUND6_FIRST_COLLISION.md#L93-L101)，下游是 [R12 第五节](../rounds/ROUND12_TRUE_QUADRATIC.md#L102-L108) 的归一化 HS 配对。记 $N=n+1,\ w=n^{3/4}$，取 $\int|g|^2=1$。以下各步适用于原文的 Schwartz 包络。传播时仍需原文的 Fourier 支集条件。

1. [原宽度](../../lean/SlabHeat3D/PacketWidth.lean)与[格点求和](../../lean/SlabHeat3D/PacketMesh.lean)。沿任意 $b_n/n\to X\in(0,1)$，两端在包坐标中趋于负、正无穷。[未卷绕样本](../../lean/SlabHeat3D/EnvelopeSample.lean) $f_n(r-b_n)$ 的平方和趋一，其中 $f_n(y)=g(y/w)/\sqrt w$。用 $|g|^2$ 的导数界逐格比较，误差至多 $C N/w^2$。
2. [非零卷绕](../../lean/SlabHeat3D/EnvelopeDecay.lean)。若 $|y|\le(1-\delta)N$，则 $|y+Nj|\ge\delta N|j|$ 对 $j\ne0$ 成立。Schwartz 二次衰减与 $\sum_{j\ne0}j^{-2}<\infty$ 给出尾的逐点界 $C_{g,\delta}(w/N)^2/\sqrt w$。[全板平方和](../../lean/SlabHeat3D/PacketLengthLimit.lean)至多 $C_{g,\delta}^2(w/N)^3\to0$。每条体内序列最终有共同的 $\delta>0$，不要求中心收敛速度。
3. [周期代表元](../../lean/SlabHeat3D/CyclicEnvelope.lean)与[一周期归一化](../../lean/SlabHeat3D/WrappedWindow.lean)。逐个剩余类取靠近零的代表元保证绝对可和。平移是置换，故只须用中点序列确定归一因子趋一。对充分大的 $n$，归一后的 $u_n$ 精确满足 $\sum|u_n|^2=1$，可直接代回单位帧、连续符号界和 (181)、(187) 的体内密度估计。这里没有断言小板的离散样本必非零。
4. [完整初始向量](../../lean/SlabHeat3D/PhysicalEnvelope.lean)。横向单位平面波和 $e_s$ 的乘积保持法向向量范数。设 $v_n$ 是第二节用 $e^{ik_1(r-b_n)}$ 的原向量，$V_n$ 是 (51) 后用 $e^{ik_1r}$ 的归一帧向量，则 $\|V_n-e^{ik_1 b_n}v_n\|\to0$。这一步允许任意非零横向尺寸序列。
5. [固定整数平移](../../lean/SlabHeat3D/InteriorWindow.lean)。包络平移 $h$ 后，中心换为 $b_n-h$，未卷绕样本的逐点变化至多 $\|g'\|_\infty |h|/w^{3/2}$。连续载波在周期边界可能跳相，[跨端误差](../../lean/SlabHeat3D/CarrierSeam.lean)只涉及 $|r-b_n|\ge\delta N/2$ 的尾。故对 $z_n(r)=u_n(r-b_n)e^{ik_{1,n}r}$，[法向作用](../../lean/SlabHeat3D/NormalTranslation.lean)满足
   $$
   \|z_n(\cdot+h\bmod N)-e^{ik_{1,n}h}z_n\|_{\ell^2}\longrightarrow0 .
   $$
   $h$ 固定，$k_{1,n}$ 可随板变化。

还须处理输出位置、横向字符和两支矩阵，按原文对固定三角多项式取极限。R6 的端面传播、(50) 和 (51) 的 HS 逼近，以及 R12 投影后的符号识别和 $L^2$ 延拓尚未验证。

## R6 固定多项式的波包作用

对应 [R6 第三节 (50)–(51)](../rounds/ROUND6_FIRST_COLLISION.md#L77-L102) 和 [R12 第五节](../rounds/ROUND12_TRUE_QUADRATIC.md#L102-L108)。本步先固定整个多项式 $P$。用 $N=n+1$，令 $b_n/n\to X\in(0,1)$，法向载波 $k_1$ 固定，两横向网格的角坐标趋于 $k_2,k_3$。

[矩阵的每一项](../../lean/SlabHeat3D/SlabPolynomial.lean)由一个输入分量 $j$、输出分量 $i$、三维整数偏移 $h$ 和位置系数 $a$ 给出。允许同一偏移重复出现。符号是 $a(X)e^{ih\cdot k}E_{ij}$，对应板上输出为
$$
 a(r/N)v_j(r+h_1,\alpha+(h_2,h_3))
$$
放在第 $i$ 分量，三坐标均作周期加法。位置三角字符由 $a(X)=c e^{2\pi i dX}$ 代入，本步只用其连续性。全过程允许任意有限项和全部四种矩阵元。

- [位置局域](../../lean/SlabHeat3D/PacketConcentration.lean)用原卷绕误差和远处样本平方和界，得到任意固定中心邻域外质量趋零。[输出位置系数](../../lean/SlabHeat3D/PacketPosition.lean)在邻域内用连续性，在外用有界性，故可换为 $a(X)$。
- [两维横向平移](../../lean/SlabHeat3D/TransverseTranslation.lean)在原合成平面波上精确给出正号字符。先在实际网格取值，再令角坐标收敛。和[法向平移及位置系数](../../lean/SlabHeat3D/PacketShiftCoefficient.lean)合并，得到[单项向量误差](../../lean/SlabHeat3D/ModePacketAction.lean)。
- [完整有限和](../../lean/SlabHeat3D/PolynomialPacketAction.lean)满足 $\|\operatorname{Op}_n(P)V_{n,s}-\psi_n P(X,k)e_s\|_2\to0$。这里 $V_{n,s}=\psi_n e_s$ 是原周期帧，$\psi_n$ 包含归一法向包、载波和归一横波。周期平移是置换，分量选择不增加范数，故[整矩阵算子界](../../lean/SlabHeat3D/SlabPolynomialBound.lean)的常数 $C_P$ 可先于两个尺寸选定。
- [两极化求和](../../lean/SlabHeat3D/PolarSymbolMass.lean)给出 $\sum_s\|D e_s\|^2=\sum_{ij}|D_{ij}|^2$。取 $D=P(X,k)$ 即得 [R12 所需的多项式逐点平方极限](../../lean/SlabHeat3D/PacketSymbolLimit.lean)，这一步不依赖 (50)。
- 对 $L_n$，由 (44) 已证的 $1/2$ 算子界，原包换成帧向量对 (50) 残差的影响至多是 $(1/2+|f_s|)$ 乘以去掉整体相位后的向量误差。因此**若原向量满足 (50)**，就有[逐点差值极限](../../lean/SlabHeat3D/FacePolynomialError.lean)
  $$
  \sum_s\|(L_n-\operatorname{Op}_n(P))V_{n,s}\|^2
  \longrightarrow\sum_{ij}|(L(X,k)-P(X,k))_{ij}|^2,\qquad
  L=\sum_s f_s e_s e_s^* .
  $$
  左端对每个单位帧由 $2(1/2+C_P)^2$ 支配，支配界本身无需 (50)，也不排除墙边或掠射。该结论已在真实双面能量 Hessian 上核对，频率可代入 $\lambda/t$。

还须按 $V=NM^2$ 将求和改写为单元积分，处理零测例外并取极限。传播 (50)、随多项式逼近的误差控制和 R12 的 HS 内积识别均有独立证明义务。

## R6 单元积分与 R12 投影前比较

### 将帧平均代回 (51)

按 [R6 第三节](../rounds/ROUND6_FIRST_COLLISION.md#L93-L102)，固定多项式 $P$，记 $N=n+1$、$V=NM^2$。令 $q=(k_1,X,y,z)$ 服从法向圆上的概率 Haar 与三个单位区间 Lebesgue 测度的乘积，符号在 $(X,k_1,2\pi y,2\pi z)$ 取值。$s$ 仍按两极化求和。

1. [单元索引](../../lean/SlabHeat3D/FrameCell.lean)分别取 $\lfloor NX\rfloor,\lfloor My\rfloor,\lfloor Mz\rfloor$。用半开区间固定边界取值。[每个地址的质量](../../lean/SlabHeat3D/FrameGrid.lean)精确为 $1/V$。由[单元积分](../../lean/SlabHeat3D/FrameCellIntegral.lean)和精确帧，对任意矩阵 $A$ 有
   $$
   V^{-1}\|A\|_{\rm HS}^2=\int\sum_s\|A V_{n,s}(q)\|^2\,dq .
   $$
   这里 $V_{n,s}(q)$ 是对应地址的帧向量。代码中的 [normalizedHSSq](../../lean/SlabHeat3D/FrameMassIntegral.lean)始终指平方。
2. [移动网格](../../lean/SlabHeat3D/MovingFrameGrid.lean)保留了 $\lfloor NX\rfloor/n\to X$ 的两个不同分母。只要 $M\to\infty$，横向两角收敛。墙上端点为零测。[掠射例外](../../lean/SlabHeat3D/FrameGrazing.lean)由 $\sin k_1=0$ 的可数实代表元和 Haar 无原子性消去。没有对趋近掠射的速度要求一致传播。
3. [支配收敛](../../lean/SlabHeat3D/FrameDominated.lean)允许单位归一和支配界从充分大的板开始。由此得到[多项式自身的极限](../../lean/SlabHeat3D/PolynomialHS.lean)
   $$
   V^{-1}\|\operatorname{Op}_n(P)\|_{\rm HS}^2\to\int\sum_{ij}|P_{ij}|^2\,dq .
   $$
   这一步不调用真实端面传播。右边的乘积积分与原来的逐层单位平均由 [Fubini](../../lean/SlabHeat3D/FrameIterated.lean)衔接。
4. [真实端面差值](../../lean/SlabHeat3D/FaceHS.lean)另用 (44) 和 (50)，从而得到 $V^{-1}\|L_n-\operatorname{Op}_n(P)\|_{\rm HS}^2\to\int\sum_{ij}|L_{ij}-P_{ij}|^2\,dq$。若再给出原文的矩阵 $L^2$ 逼近，就得到 [(51) 原次序的两重极限](../../lean/SlabHeat3D/FaceHSApproximation.lean)，每个 $P_j$ 的项数可随 $j$ 变。此推导没有证明实际碰壁符号 (45) 满足 (50)，也没有构造 Fejér 逼近或证明后续随 $j$ 变化的算子控制。

### R12 第五节的复 HS 配对

按 [R12 原文](../rounds/ROUND12_TRUE_QUADRATIC.md#L102-L108)，令 $a$ 为标量三角多项式。[两支构造](../../lean/SlabHeat3D/BranchPolynomial.lean)逐项给出
$$
 P(X,k)=a(X,k)e_+e_+^*+a(X,-k)e_-e_-^* .
$$
负支同时反转三个动量偏移，保留位置字符。记 $B_n=\operatorname{Op}_n(P)$，$Q_n^0=\int a_v vv^*\,d\nu_n$ 为转置、镜像和保实处理前的矩阵。此处 $a_v$ 仍是原定义的单元平均。

- [移动单元平均](../../lean/SlabHeat3D/MovingCellSample.lean)用三个闭单元的直径趋零及连续性，得到每支的极限。端点代表元与积分区间的差异不影响平均。
- [HS 内积恒等式](../../lean/SlabHeat3D/FrameHSPair.lean)把 $V^{-1}\sum_{ij}\overline{B_{n,ij}}Q^0_{n,ij}$ 写成同一单元测度下 $\sum_s a_v\langle B_n v,v\rangle$ 的积分，内积共轭第一项。[向量误差](../../lean/SlabHeat3D/PacketOverlapLimit.lean)使重叠趋于对应支取值的共轭。固定多项式的算子界和符号上界给出支配。
- 由[两支反演与能量](../../lean/SlabHeat3D/BranchSymbolEnergy.lean)，[复配对](../../lean/SlabHeat3D/BranchPairLimit.lean)与 $V^{-1}\|B_n\|_{\rm HS}^2$ 都趋于 $2\|a\|_2^2$。已有 Jensen 界给 $V^{-1}\|Q_n^0\|_{\rm HS}^2\le2\|a\|_2^2$，故[归一化平方差](../../lean/SlabHeat3D/BranchMatrixLimit.lean)趋零。

这部分只用原单位 Schwartz 包络和网格增长，适用于原序列。实际使用时仍按原文先取镜像奇部。[保实共轭恒等式](../../lean/SlabHeat3D/PacketReality.lean)已有证明。仍须识别转置和镜像投影后的符号，并完成所需的 $L^2$ 延拓。

## R12 投影和延拓

[R12 第五节 (106) 前](../rounds/ROUND12_TRUE_QUADRATIC.md#L102-L108)要识别实际谐 Wick 测试的 Hessian。记 $N=n+1$、$V=NM^2$，$d_n(A,D)=V^{-1/2}\|A-D\|_{\rm HS}$。先令
$$
 a^-=\tfrac12(a-a\circ\rho),\qquad
 \rho(X,k_1,k_2,k_3)=(1-X,-k_1,k_2,k_3).
$$
[奇部多项式](../../lean/SlabHeat3D/OddPolynomial.lean)同时反转位置频率和法向偏移。以下对 $a^-$ 做两支构造。

### 固定多项式经过投影

- [位置字符](../../lean/SlabHeat3D/RowCharacter.lean)在循环网格上平移 $h$ 格，精确乘以 $\exp(2\pi i hp/N)$，其中 $p$ 是位置频率。跨接缝时也成立。对每个固定项，该相位趋于一。
- [矩阵元计算](../../lean/SlabHeat3D/PolarModePhase.lean)给出转置的偏移 $h=-d_1$，其中 $d_1$ 是原项的有号法向平移。三个平移都取负，输入与输出指标交换。整板镜像把 $r$ 送到 $n-r$，相对 $1-X$ 的偏移为 $h=-1$，只反转法向平移。镜像奇投影中的负号已放在 [oddMirrorMode](../../lean/SlabHeat3D/ModeSymmetries.lean) 中。
- [两支符号](../../lean/SlabHeat3D/BranchSymmetries.lean)满足 $P(X,-k)^t=P(X,k)$，因为极化共轭互换。又有 $-P\circ\rho=P$。固定项的归一化 HS 范数有极限，故上面的相位误差趋零。对相同符号的两种表示，把差写成同一个有限多项式，代入上轮平方极限，得到[矩阵差趋零](../../lean/SlabHeat3D/SymbolComparison.lean)。这一步允许重复平移。
- 由转置和整板反射的等距性及平均的收缩性，[两次投影后](../../lean/SlabHeat3D/BranchProjection.lean)与原两支有限平移矩阵的距离仍趋零。已有共轭恒等式表明保实平均与所得矩阵逐板相等。这里一直允许复测试。

### 原测度上的延拓

[符号空间](../../lean/SlabHeat3D/SymbolSpace.lean)取精确帧使用的乘积概率测度。法向载波取归一 Haar，位置与两横波取单位区间，横波读数换为弧度。已核对连续输入的范数平方就是原来的逐层平均。极化仍求和。

将位置也暂时换为圆坐标。四个一阶字符分离四维环面上的点。有限和对乘法、加法、共轭封闭，故由 Stone–Weierstrass 得到[一致稠密性](../../lean/SlabHeat3D/SymbolAlgebra.lean)。对原测度的推前，连续函数在 $L^2$ 稠密。[半开区间逆映射](../../lean/SlabHeat3D/FrameTorus.lean)几乎处处恢复三个单位坐标，拉回是满的等距映射。这就给出[每个原输入的逼近列](../../lean/SlabHeat3D/SymbolDensity.lean)，没有要求两个墙面取值相同。

[镜像与反演](../../lean/SlabHeat3D/FrameReflections.lean)保测度。标量奇投影收缩。用原单元平均的 Jensen 界和矩阵投影界，按稠密性得到[复线性延拓](../../lean/SlabHeat3D/PacketExtension.lean)，对单位帧满足
$$
 d_n(Q_n(a),Q_n(b))^2\le 2\|a-b\|_2^2 .
$$
延拓与连续输入的原公式相等，[共轭恒等式](../../lean/SlabHeat3D/PacketExtensionReality.lean)也延拓。对只在物理区间上已为奇的连续输入，[逐板相等](../../lean/SlabHeat3D/PhysicalPacketClass.lean)允许直接使用 R13 的原测试。这里 $Q_n$ 记 Hessian，Wick 多项式本身仍带 $1/2$。

令 $a_j\to a$ 为上述三角多项式，$B_{n,j}$ 为 $a_j^-$ 的两支有限平移矩阵。由三角不等式，距离至多为 $\sqrt 2\|a-a_j\|_2+d_n(Q_n(a_j),B_{n,j})$。固定 $j$ 后第二项趋零。代码先给出上界以保证实数上极限有界。[同一列同时满足](../../lean/SlabHeat3D/ProjectedSymbolLimit.lean)
$$
 a_j^-\to a^-,\qquad a_j^-(X,-k)\to a^-(X,-k)\quad\text{于 }L^2,\qquad
 \lim_j\limsup_n d_n(Q_n(a),B_{n,j})=0 .
$$
原包络的单位条件在充分大尺寸成立。每板的延拓由连续输入的实际平均确定。没有给任意 $L^2$ 代表元指定逐点网格值。

### 代回 R13 的位置

[R13 (113) 后第一步](../rounds/ROUND13_WEAK_TRANSPORT.md#L52-L58)把原矩阵换成有限平移矩阵。[两侧传播](../../lean/SlabHeat3D/TransportHS.lean)用实际能量流的两腿收缩，适用于尚未对称的逼近矩阵。对 $t\ge0$，误差至多原来的 $d_n$。[时间积分](../../lean/SlabHeat3D/BulkHS.lean)保留 [(111)](../rounds/ROUND13_WEAK_TRANSPORT.md#L25-L29) 中的 $1/n$、区间 $(0,Bn]$ 和相位，误差至多 $B d_n$。所以对原连续镜像奇测试，[同一逼近列](../../lean/SlabHeat3D/PhysicalPacketReplacement.lean)既能用于 $S(na)^*Q_n S(na)$，也能用于频率 $\eta/n$ 的体内输入。

这里只替换了传播内的测试。仍须由 [R6 (46)–(49)](../rounds/ROUND6_FIRST_COLLISION.md#L44-L85) 证明到达终点和反向返回，带上每次碰壁的能量权重，才能在 (113) 中读出 $V_0(\ell a)g$。真实响应 (106)–(107)、端面 (50)–(51) 和 R21 后续带号消去也未因此完成。

## R6 反射波包

①本轮推进 [R6 第二节 (46)](../rounds/ROUND6_FIRST_COLLISION.md#L44-L63)。[R13 (113)](../rounds/ROUND13_WEAK_TRANSPORT.md#L52-L58) 中，已经可以在传播内换入有限平移。下一步要把起点包送到终点再送回。这里核对这一步与 R6 (50) 共用的构造。

[积分换元](../../lean/SlabHeat3D/FlightChart.lean)保留原文角频率积分。设 $u=w(h-k_1)/(2\pi)$，则 $\widehat g(w(h-k_1))$ 是 Lean 的 Fourier 变换在 $u$ 的值，$\sqrt w\,dh/(2\pi)=du/\sqrt w$。在实坐标积分，允许跨过圆的接缝。$n>0$ 时已证与 (46) 的逐墙乘积积分相等。[位移和时间导数](../../lean/SlabHeat3D/FlightIntegral.lean)保留逐板周期 Hartree 背景、$1/(\sqrt2\,\omega_m)$ 和两种极化。紧支保证可在积分内求导。

[镜像](../../lean/SlabHeat3D/FlightImages.lean)以实际层 $0,n$ 为墙。每次法向和镜像波数同时换号，所以各次反射因子相同。[墙上振幅](../../lean/SlabHeat3D/WallAmplitude.lean)的分母非零。[常质量方程与相邻抵消](../../lean/SlabHeat3D/FlightEquation.lean)先在被积函数中成立，积分后仍精确成立。[有限和](../../lean/SlabHeat3D/FlightTrain.lean)保留所有反射次数 $0,\ldots,J$。对固定非掠射载波，$\epsilon\to0$ 且横向网格点在圆上收敛时，[载波处乘积的模平方](../../lean/SlabHeat3D/FlightReflectivity.lean)趋于 $R(k)^J$，其中 $R(k)<1$。这只识别振幅，(49) 还需要真实传播。

[逐层限制](../../lean/SlabHeat3D/FlightLayers.lean)和[横向平面波](../../lean/SlabHeat3D/FlightLift.lean)给出[原板残差](../../lean/SlabHeat3D/PhysicalFlight.lean)。记 $Q$ 为 (46) 的和乘归一化横波 $\psi_p$，$E_v$ 为墙 $v$ 上未配对的虚点误差。对每个格点 $(r,x)$ 已证
$$
 (\ddot Q+\Gamma\dot Q+K_H Q)_{r,x}
 =3\epsilon(c_r-\bar c)Q_{r,x}
 +(\mathbf1_{r=0}E_L+\mathbf1_{r=n}E_R)\psi_p(x).
$$
这里 $c_r$ 为实际层值，$\bar c$ 为同尺寸周期值。每面只计初包背后和末包前方属于该面的项，两项同面时相加。每项均为虚点位移减墙上位移再加墙上速度。横波带 $1/M$。全板层势均保留，未提前替换相位中的质量。

还缺 [(47)–(48)](../rounds/ROUND6_FIRST_COLLISION.md#L64-L76)。要从缩放后余相位的导数界得到移动包络，证明初始能量向量的逼近和整段源的积分小量，再以 (44) 和 Duhamel 控制端面输出及能量误差。此后才可用反向极化证明 (49)，接 (50)–(51) 和 (113)。②至⑥未变。

## R6 移动包络和完整源项

①本轮验证 [R6 第二节 (47)、(48)](../rounds/ROUND6_FIRST_COLLISION.md#L64-L76) 及末段 Duhamel 所需的源项小量。下述 $a$ 为微观时间，$T$ 为固定宏观上界，$0\le a\le Tn$。

### 逐板展开与分部积分

[二阶 Taylor 展开](../../lean/SlabHeat3D/FlightTaylor.lean)将 $\omega_m(h)-\omega_m(k_1)-\partial_h\omega_m(k_1)(h-k_1)$ 写成 $(h-k_1)^2$ 乘光滑系数。为在增量为零时也保持光滑，先用余弦的两次差商写平方频率的展开，再除以正的频率和。差商在中心点取导数，Lean 用复余弦的可去奇点验证其光滑性。这一步保留逐板实际质量。

[移动相位](../../lean/SlabHeat3D/MovingPhase.lean)从 (46) 精确提取载波、平移和余相位，反射奇数次时包络坐标也翻转。缩放后参数为逐板法向质量参数、$1/w$ 和 $a/w^2$。在固定 Fourier 紧支上，[余相位及其任意固定阶导数](../../lean/SlabHeat3D/FlightScales.lean)均有 $C_m n/w^2$ 界，且 $n/w^2\to0$。[紧支振幅](../../lean/SlabHeat3D/MovingAmplitude.lean)对这些参数和频率联合光滑，包含反射乘积及动量的时间导数因子。[频率导数](../../lean/SlabHeat3D/MovingDerivatives.lean)在紧集上一致有界，[Fourier 分部积分](../../lean/SlabHeat3D/MovingFourier.lean)给任意固定阶衰减。

[(47)](../../lean/SlabHeat3D/FlightEnvelope.lean)对位移、动量和任意固定范围的相邻格点成立。中心是 $b_j+(-1)^j V_n a$。常数可依赖载波、包络、固定反射次数、衰减阶和宏观时窗等固定参数，独立于板尺寸、横向网格点和初始层。横波在每层的平方范数为一。

### 逐层积分和两个未配对端项

[时间积分](../../lean/SlabHeat3D/FlightTimeIntegral.lean)将 (47) 的二次衰减沿每层作线性换元，代价为 $O(\sqrt w/|V_n|)$。非掠射载波下，逐板频率上界控制 $1/|V_n|$。[两端层势估计](../../lean/SlabHeat3D/FlightLayerMass.lean)给全板 $\sum_r|3\epsilon(c_r-\bar c)|\le C\epsilon$，含两端和中部所有层。[先积时间再对层求和](../../lean/SlabHeat3D/FlightLayerCost.lean)，得到 [(48)](../../lean/SlabHeat3D/PhysicalLayerLimit.lean) 的 $C\epsilon\sqrt w$ 界。因 $n\epsilon^2\to\ell$ 且 $w/n\to0$，该量趋零。

设 $X\in(0,1)$，$b_0/n\to X$，横向网格点在圆上收敛。令 $L$ 为起点到前方第一面的宏观距离，$V$ 为极限法向速度。对固定 $J$ 和满足 $|V|T<L+J$ 的时窗，[逐次镜像的距离](../../lean/SlabHeat3D/FlightGeometry.lean)给出[统一正间隔](../../lean/SlabHeat3D/WallSeparation.lean)。初包背面和末包前面在全段距各自中心至少 $\delta n$。原文选在第 $J$ 与第 $J+1$ 次碰壁之间的停止点满足这个条件。这里估计源项只用停止点的上界。由 (47) 四次衰减和 $w^4=n^3$，[每个未配对虚点项](../../lean/SlabHeat3D/DistantGhost.lean)至多 $C/(n\sqrt w)$，[整段积分](../../lean/SlabHeat3D/UnpairedWalls.lean)趋零。首尾落在同一面时仍计两项。

### 代回原板

令 $Q$ 为 (46) 的有限和乘原横波。[逐项相加](../../lean/SlabHeat3D/FlightForcing.lean)并代回，得到[完整源项极限](../../lean/SlabHeat3D/PhysicalForcingLimit.lean)
$$
 \int_0^{Tn}\|\ddot Q(a)+\Gamma\dot Q(a)+K_H Q(a)\|_{\ell^2(\mathrm{sites})}\,da\longrightarrow0 .
$$
[物理命题检查](../../lean/PhysicalStatementChecks.lean)用实际时间导数、原摩擦和原板刚度重述这一极限。取 $T$ 略大于所需时刻且仍早于下一次碰壁，同一界也控制其内的子时窗。

## R6 单包与能量坐标

本节对应 [R6 (47) 后一段](../rounds/ROUND6_FIRST_COLLISION.md#L64-L69)。记 $Q$ 为 (46) 的整列位移，$\omega_n$、$V_n$ 为逐板背景频率和速度，$a_n/n\to T$。若极限射线在时刻 $T$ 已碰壁 $j\le J_0$ 次且不在墙上，令 $c_{j,n}=b_j+(-1)^j V_n a_n$。记 $\psi_{j,n}$ 为原横波与极化 $e_s$ 乘以下式
$$
 \left(\prod_{l=1}^j\mathfrak r_l(k_1)\right)
 e^{i(-1)^jk_1(r-b_j)-is\omega_n a_n}
 \frac{g((-1)^j(r-c_{j,n})/w)}{\sqrt w}.
$$
相邻两次碰壁时墙法向和入射方向都反号，因此 (46) 的反射乘积在代码里写作同一个复振幅的 $j$ 次幂。即使振幅为零，以下比较也成立。

[能量结论](../../lean/SlabHeat3D/PhysicalImageEnergy.lean)为
$$
 \|(K_H^{1/2}Q(a_n),\dot Q(a_n))-\psi_{j,n}\|_2\longrightarrow0.
$$

- [载波处的 Fourier 反演](../../lean/SlabHeat3D/CarrierInversion.lean)保留逐板质量，只把缩放参数 $1/w,a_n/w^2$ 置零。[逐层误差](../../lean/SlabHeat3D/FrozenFlight.lean)至多 $C(n/w^2)/\sqrt w$，常数可依赖固定时窗、载波、包络、阶数及反射次数。[整板平方和](../../lean/SlabHeat3D/PacketRowError.lean)因此至多 $C'/w$，这里用了 $w^4=n^3$ 和横波归一化。
- 设 $L$ 为起点到前方第一面的宏观距离。$0<L+j-|V|T<1$ 给出[正间隔](../../lean/SlabHeat3D/InteriorRay.lean)。[镜像几何](../../lean/SlabHeat3D/ImageGap.lean)使第 $j$ 个中心远离两墙，其余中心远离整板。将 (47) 用于板内各层和虚点，得到[整列与单包的比较](../../lean/SlabHeat3D/SingleImage.lean)，包括位移、动量和二阶时间导数。
- [原板刚度作用](../../lean/SlabHeat3D/ImageStiffness.lean)用 (46) 的内点方程计算两个相邻键，显式保留两端缺键和全层势。单包的二阶导数恰为其位移乘 $-\omega_n^2$。由 (28)、(47) 和 $n\epsilon^2\to\ell$，[刚度误差](../../lean/SlabHeat3D/ImagePotential.lean)满足 $\|(K_H-\omega_n^2)Q\|_2=o(1)$。对 $U=K_H^{1/2}$，[正性](../../lean/SlabHeat3D/PacketSquareRoot.lean)给 $\omega_n\|(U-\omega_n)Q\|_2\le\|(K_H-\omega_n^2)Q\|_2$。钉扎使频率远离零，故可换回[原能量坐标](../../lean/SlabHeat3D/ReflectedEnergy.lean)。

时间零取 $j=0$、$X\in(0,1)$，即得原初始向量 $v_n$。中心可为实数，供 (49) 的返程使用。格点中心和单位包络下，[周期帧比较](../../lean/SlabHeat3D/FrameImageEnergy.lean)还保留 $e^{ik_1 b_0}$，可用于 [R13 (113)](../rounds/ROUND13_WEAK_TRANSPORT.md#L52-L58) 的输入。[物理命题检查](../../lean/PhysicalStatementChecks.lean)展开核对上述整板向量、原初值和周期帧相位。

## R6 真实传播与端面误差

对应 [R6 (48) 后最后一句及 (49) 的正向传播](../rounds/ROUND6_FIRST_COLLISION.md#L71-L85)。取 $Y(a)=(K_H^{1/2}Q(a),\dot Q(a))$，记 $F=\ddot Q+\Gamma\dot Q+K_H Q$，$e(a)=S(a)v_n-Y(a)$。$P_{\partial}$ 读取左右两端全部动量。对 $B=nT$ 记
$$
 d_n=\|Y(0)-v_n\|_2+\int_0^B\|F(s)\|_2\,ds.
$$
[逐板估计](../../lean/SlabHeat3D/PhysicalFlightBounds.lean)给出
$$
 \sup_{0\le a\le B}\|e(a)\|_2\le d_n,\qquad
 \left(\int_0^B\|P_{\partial}e(a)\|_2^2\,da\right)^{1/2}\le d_n/\sqrt2 .
$$

1. [真实能量传播](../../lean/SlabHeat3D/SlabEvolution.lean)用已有转置系数核，输入指标在前。与实状态流的对偶恒等式确定其方向。[原板能量方程](../../lean/SlabHeat3D/FlightEnergyDrift.lean)逐坐标求导，使用 $(K_H^{1/2})^2=K_H$，源项恰为 $(0,F)$。
2. [Duhamel](../../lean/SlabHeat3D/SlabDuhamel.lean)对 $S(a-s)Y(s)$ 求导，漂移项按转置相消。积分后 $e(a)=S(a)e(0)-\int_0^a S(a-s)(0,F(s))\,ds$。[收缩界](../../lean/SlabHeat3D/ObservedDuhamel.lean)直接给第一式。
3. [端面估计](../../lean/SlabHeat3D/CausalPorts.lean)对初值和每个时刻 $s$ 的注入分别使用 (44)。平移时间后只积 $s\le a\le B$，每个输入到两端输出合计的平方范数系数为 $1/2$。[Minkowski](../../lean/SlabHeat3D/CausalMinkowski.lean)以输出长度自身为测试，在[三角区域交换积分](../../lean/SlabHeat3D/CausalIntegral.lean)后用 Cauchy–Schwarz，得到第二式，常数独立于板尺寸和时窗长度。

对原文固定非掠射射线、内点起始中心、收敛的横向网格点和 $n\epsilon^2\to\ell$，取固定 $J$，停止点满足 $|V|T<L+J$。代入时间零比较及完整源项极限，得 $d_n\to0$。[全段两种极限](../../lean/SlabHeat3D/PhysicalPropagation.lean)都覆盖碰壁时段。[物理命题检查](../../lean/PhysicalStatementChecks.lean)核对实部、虚部与原状态流，并把端面误差写成 (44) 的输出减去 (46) 在原端点的时间导数。

若 $a_n/n\to T$ 且 $0<L+j-|V|T<1$，取略晚但仍早于下一次碰壁的固定停止点，令 $J=j$。由上述比较和构造解的单包识别，[正向传播](../../lean/SlabHeat3D/ForwardImage.lean)满足 $\|S(a_n)v_n-\psi_{j,n}\|_2\to0$，保留原复反射振幅。这里只在识别单包时避开碰壁。

## R6 往返与剩余能量

对应 [R6 第三节 (49)](../rounds/ROUND6_FIRST_COLLISION.md#L78-L85)。沿原板序列，固定非掠射载波和 $j$，取内点初始中心 $b_0/n\to X$、收敛横波、单位 Schwartz 包络和紧支 Fourier 变换。设 $a_n\ge0$ 最终成立，$a_n/n\to T$ 且 $0<L+j-|V|T<1$。这里 $L$ 是起点到第一面的宏观距离。令 $S=S(a_n)$，$R$ 是极限能量反射率。[机器结论](../../lean/SlabHeat3D/PhysicalRoundTrip.lean)为
$$
 \|S^*Sv_n-R^jv_n\|_2\longrightarrow0,\qquad
 \|Sv_n\|_2^2\longrightarrow R^j .
$$

1. **伴随。** 对实际能量漂移 $B$，两块分别乘 $+1,-1$ 的 $\Theta$ 满足 $B^*=\Theta B\Theta$。用 [转置核的导数](../../lean/SlabHeat3D/ReversedKernel.lean)让两个漂移项相消，得到 [$S^*=\Theta S\Theta$](../../lean/SlabHeat3D/SlabAdjoint.lean)。同时核对复内积的共轭方向。
2. **返程输入。** 记正向单包为 $\psi_{j,n}$。[翻转动量](../../lean/SlabHeat3D/ReturnPhase.lean)后，$\Theta\psi_{j,n}=c_n u_n$。其中 $c_n$ 是复反射乘积与中心处相位的乘积。$u_n$ 以实际中心为起点，极化为 $-s$，载波为 $(-1)^jk_1$，[包络](../../lean/SlabHeat3D/ReturnEnvelope.lean)为 $g((-1)^j\,\cdot)$，横波保持原样。镜像包络仍有单位范数和紧支 Fourier 变换。
3. **返回原中心。** [返程几何](../../lean/SlabHeat3D/ReturnGeometry.lean)给出返程结束时到下一面的宏观距离 $1-L\in(0,1)$，故返程也碰壁 $j$ 次。对每块正长度的板，用其自身的质量、速度和时间代回相同的距离恒等式，中心精确回到 $b_0$，包络和载波的两次反转相消。这里无需横向网格点的收敛速率。[返程传播](../../lean/SlabHeat3D/PhysicalReturnLeg.lean)直接复用正向定理。
4. **共线误差。** 设返程的中心相位与反射乘积为 $c'_n$。由[收缩及最后一次动量翻转](../../lean/SlabHeat3D/RoundTripBound.lean)，$\|S^*Sv_n-c_nc'_nv_n\|_2$ 至多为正向单包误差加 $|c_n|$ 乘返程单包误差。两项均趋零，且 $|c_n|^2\to R^j$。因 $\|u_n\|_2\to1$，正向近似给出剩余能量极限。
5. **内积定系数。** [用原输入测试](../../lean/SlabHeat3D/ReturnCoefficient.lean)，得到
$$
 \left|\|Sv_n\|_2^2-c_nc'_n\|v_n\|_2^2\right|
 \le \|v_n\|_2\,\|S^*Sv_n-c_nc'_nv_n\|_2=o(1).
$$
只除以趋于一的初始质量，故 $c_nc'_n\to R^j$。收缩估计在反射振幅为零时同样成立。[物理命题检查](../../lean/PhysicalStatementChecks.lean)将原输入、核转置和 $R$ 展开，分别检查能量和整向量极限。

[下一式 (50)](../rounds/ROUND6_FIRST_COLLISION.md#L87-L91) 还须用 (47) 和全段输出误差分离各次碰壁及两个面。随后把 (44) 用在区间两端，代入 (49) 并控制相位替换与截尾，才能得到带号算子作用。②至⑥未变。

## R6 碰壁区间和相位

本轮只改①。按 [R6 第三节 (50) 前一段](../rounds/ROUND6_FIRST_COLLISION.md#L85-L91)，取固定非掠射射线、有限碰壁次数 $J_0$，停止于末次和下次碰壁之间的 $nT$。以下 $a$ 是微观传播时间，$\tau=y/\alpha$ 是记录参数，在 Lean 中写作 $q$。

**区间与两端质量。** Lean 从 $i=0$ 计数，对应原文 $j=i+1$。若首段距离为 $L$、法向速率为 $V$，则 $a_j=(L+i)/V$，$d_j=\ell a_j$。取 $W_j=n[a_j-\rho,a_j+\rho]$。[碰壁时刻](../../lean/SlabHeat3D/ImpactClock.lean)从实际速度和实际中心收敛到上述时刻。[小区间](../../lean/SlabHeat3D/ImpactWindows.lean)对所有充分小的正 $\rho$ 有序、互离且在停止点前，两端满足 (49) 对相邻反射次数的间隙条件。

对给定面，去掉该面的全部碰壁区间。[镜像距离](../../lean/SlabHeat3D/ImpactSeparation.lean)在剩余时间上一致至少为 $\delta n$。入射与出射用同一碰壁时刻，首尾未配对的镜像由初始距离和停止间隙控制。固定这些参数，用 (47) 的一次衰减，结合[横向归一化](../../lean/SlabHeat3D/FaceSignal.lean)，[构造解的整面范数](../../lean/SlabHeat3D/ImpactEnvelope.lean)至多为 $C\sqrt w/n$。时间平方积分为 $O(w/n)=o(1)$。由[真实解的全段端面误差](../../lean/SlabHeat3D/PhysicalAwayMass.lean)得到 [physical_impact_masses](../../lean/SlabHeat3D/ImpactMass.lean)。区间外两面质量均趋零，每个区间内另一面质量趋零。这里的区间外只算到 $nT$。

**由 (44) 回到整向量。** 记 $T_v$ 为单面输出，$B_v(\phi,E)=\int_E\phi T_v^*T_v\,da$。[对偶配对](../../lean/SlabHeat3D/FaceAction.lean)和 [Cauchy–Schwarz](../../lean/SlabHeat3D/RestrictedFaceBound.lean) 给出
$$
 \|B_v(\phi,E)x\|\le \sup_E|\phi|\,2^{-1/2}
       \left(\int_E\|T_v(a)x\|^2\,da\right)^{1/2}.
$$
[带号积分](../../lean/SlabHeat3D/SignedRead.lean)在整个正半轴等于原矩阵对向量的作用。左正右负，故换成 $\eta_j$ 乘两面之和时，误差范数恰为另一面贡献范数的两倍。[区间外与换号误差](../../lean/SlabHeat3D/ImpactRead.lean)对任意逐板频率都趋零。

**相位。** 对 $\xi_n=\lambda\epsilon_n^2/\tau$，[区间内相位差](../../lean/SlabHeat3D/ImpactPhase.lean)至多为
$$
 |\lambda/\tau|\left(T|n\epsilon_n^2-\ell|+|\ell|\rho\right).
$$
用 (44) 对两面各再估计一次，得到[两面之和的向量误差](../../lean/SlabHeat3D/FreezeRead.lean)至多为上式乘 $\|v_n\|$。由 $\|v_n\|\to1$，[physical_impact_freeze](../../lean/SlabHeat3D/PhysicalImpact.lean)把第 $j$ 区间的原读数替换为
$$
 \eta_j e^{i\lambda d_j/\tau}\bigl(B_{\rm left}(1,W_j)+B_{\rm right}(1,W_j)\bigr)v_n
$$
时给出一个趋于 $|\lambda/\tau|\,|\ell|\rho$ 的误差上界。这个界保留了先取尺寸极限、再缩区间的次序。

尚须把括号用 (44)、(49) 归到 $\tfrac12(1-R)R^{j-1}$ 对该向量的作用，分割原积分，控制停止点之后的尾项并按原文取极限。(50) 和 (51) 仍待完成。

## R6 带号向量极限与固定多项式

本轮只改①。[R6 (44)、(45)](../rounds/ROUND6_FIRST_COLLISION.md#L27-L41) 中 $J$ 表示面号算子，以下用 $J_0$ 记保留的碰壁次数。取固定非掠射射线和体内中心。板的频率是 $\xi_n=\lambda\epsilon_n^2/\tau$，$\tau=y/\alpha$。Lean 中分别以 l、q 表示 $\lambda,\tau$。

**区间的无权贡献。** 对实际能量流作[实配对耗散微分](../../lean/SlabHeat3D/StatePairLoss.lean)，取基向量后按复输入求和并积分。[both_read_interval](../../lean/SlabHeat3D/IntervalLoss.lean) 在每个有限区间 $[a,b]$ 给出 (44) 的向量恒等式
$$
 \int_a^b T^*T\,v_n\,dt
 =\tfrac12\bigl(S(a)^*S(a)-S(b)^*S(b)\bigr)v_n .
$$
两端分别位于第 $j-1$ 和第 $j$ 次反射后。用 [(49)](../../lean/SlabHeat3D/PhysicalRoundTrip.lean) 得到[相邻幂之差](../../lean/SlabHeat3D/ImpactWeight.lean)，即 $\tfrac12(1-R)R^{j-1}v_n+o(1)$，包括零反射率。接上前一轮面号与相位替换，[每次贡献](../../lean/SlabHeat3D/PhysicalImpactTerm.lean) 对应 (45) 的第 $j$ 项，固定区间半宽 $\rho$ 时仍计入相位误差。

**停止点和完整求和。** [原积分分割](../../lean/SlabHeat3D/ImpactPartition.lean)保留停止点前区间外部分、所有互离区间及整个半直线尾部。对停止点 $b=nT$，[尾积分](../../lean/SlabHeat3D/StoppedRead.lean) 平移时间后带一个单位相位。第一端面测试保留延迟 $b$，第二个信号用半群性质从 $S(b)v_n$ 重新演化。两因子的 (44) 能量界给出尾向量范数至多 $\|S(b)v_n\|/2$，故上极限至多 $R^{J_0/2}/2$。

以 $F_{J_0}$ 表示 [(45) 带号级数](../../lean/SlabHeat3D/ImpactSeries.lean)的前 $J_0$ 项之和。[整向量误差](../../lean/SlabHeat3D/StoppedError.lean)由[一个逐板上界](../../lean/SlabHeat3D/ImpactMajorant.lean)控制，该上界在固定 $J_0,\rho$ 下趋于
$$
 J_0|\lambda/\tau|\,|\ell|\rho
 +\tfrac12\sqrt{R^{J_0}}+|F_{J_0}-f_s|.
$$
先取尺寸极限，再缩区间，最后增加碰壁次数。每条非掠射射线上 $0\le R<1$，故级数绝对收敛且余项趋零。无需统一停止次数。[physical_face_packet_limit](../../lean/SlabHeat3D/PhysicalFaceLimit.lean) 由此完成 [R6 (50)](../rounds/ROUND6_FIRST_COLLISION.md#L79-L91)，在原能量范数中作用于原波包。

**代回 (51)。** [角变量上的符号](../../lean/SlabHeat3D/CircleImpact.lean)由周期性定义，在掠射零测集取零。[physical_face_propagation](../../lean/SlabHeat3D/PhysicalFacePropagation.lean) 已给出帧公式要求的 (50)，保留两个极化、实际中心和任意收敛的横向网格。[包络构造](../../lean/SlabHeat3D/FrameEnvelope.lean)取光滑紧支频域函数，归一化后逆变换，由 Plancherel 得单位质量。

对 $M\to\infty$ 和原尺寸耦合，任一固定矩阵三角多项式 $P$ 均有[真实板极限](../../lean/SlabHeat3D/PhysicalFacePolynomial.lean)
$$
 V^{-1}\|L_n(\xi_n)-\operatorname{Op}_n(P)\|_{\rm HS}^2
 \longrightarrow \int\sum_{a,b}|L_{ab}-P_{ab}|^2\,dq_{\rm frame}.
$$
[物理命题检查](../../lean/PhysicalStatementChecks.lean)展开 (50) 的级数、原记录时间和载波，并核对现有 (51) 推导可直接调用。要完成 [(51)](../rounds/ROUND6_FIRST_COLLISION.md#L93-L101)，仍需按原文构造位置周期延拓后的 Fejér 多项式，证明矩阵误差趋零。保留统一上界供后续算子范数估计。后面的滑动区间局部化、刚度平方根替换和矩阵乘积仍待验证。

## R6 矩阵 Fejér 逼近

本轮只改①。按 [R6 第三节 (51)](../rounds/ROUND6_FIRST_COLLISION.md#L93-L101)，在位置和三个波数上对实际矩阵 $L=\sum_s f_s e_s e_s^*$ 作乘积 Fejér 平均。沿用 (45) 的符号、(50) 的原板矩阵、帧测度及量化约定。

**真实被积函数。** 在非掠射点，(45) 每项的模为 $(1-R)R^i/2$，其中 $i=j-1$。[求和](../../lean/SlabHeat3D/ImpactSymbolBound.lean)得 $|f_s|\le1/2$。非掠射点附近首面不变，反射率在该邻域以某个 $r<1$ 为上界。[用几何级数控制逐项极限](../../lean/SlabHeat3D/ImpactContinuity.lean)，得两支符号在这些点连续。[回到角变量和极化矩阵](../../lean/SlabHeat3D/FaceSymbolRegularity.lean)后，原矩阵逐元有界并在帧测度几乎处处连续。掠射点沿用零值。

**核与归一化。** 令 $e_r$ 表示圆上的第 $r$ 个字符。用[单圆核](../../lean/SlabHeat3D/FejerCircle.lean)
$$
 K_j(u,v)=\frac1{j+1}\left|\sum_{r=0}^j e_r(u)\overline{e_r(v)}\right|^2 .
$$
位置使用 $2\pi X$，从而按周期一延拓。横向两个转数和法向弧度经各自归一化后都给单位 Haar 积分。[字符正交](../../lean/SlabHeat3D/FejerMass.lean)给核质量一。乘上首字符差后，有限和只剩两个端点，故 $K_j|e_1(u)-e_1(v)|^2\le4/(j+1)$。在原帧测度下，[四个核的乘积](../../lean/SlabHeat3D/FejerWeight.lean)非负、质量一，四个字符差平方之和 $D$ 的加权积分至多 $16/(j+1)$。

**墙面和掠射。** 固定体内连续点 $x$。在闭板与三个圆的乘积上，$D(x,y)=0$ 只能发生在 $y=x$。[紧性](../../lean/SlabHeat3D/FejerInterior.lean)与有界性给出逐元误差 $|L_{ab}(x)-L_{ab}(y)|\le\delta+C_{x,\delta}D(x,y)$。积分后先令 $j\to\infty$ 再令 $\delta\downarrow0$，[平均值收敛](../../lean/SlabHeat3D/FejerMean.lean)。此处允许位置周期接缝有跳跃，常数也无需对掠射方向统一。

**矩阵多项式。** [展开四个平方](../../lean/SlabHeat3D/FejerModes.lean)，以四对指标的差作频率，保留全部重数与 $(j+1)^{-4}$。[逐项积分](../../lean/SlabHeat3D/FejerPolynomial.lean)后，每个位置系数是常数乘周期一字符，三个空间频率按原正号对应周期平移。[faceFejer](../../lean/SlabHeat3D/FaceFejer.lean) 给出实际有限矩阵多项式 $P_j$。由正核平均，逐元上界对 $j$ 一致，包括墙面和掠射点。按帧测度支配收敛得到[矩阵平方误差](../../lean/SlabHeat3D/FaceFejerEnergy.lean)趋零。

**代回原式。** [physical_face_hs_approximation](../../lean/SlabHeat3D/PhysicalFaceHS.lean) 已把这族多项式代入原板，消去矩阵逼近前提。在 $M\to\infty$、原尺寸耦合和逐板参数条件下，
$$
 \lim_{j\to\infty}\limsup_n V^{-1/2}
 \|L_n(\lambda/t)-\operatorname{Op}_n(P_j)\|_{\rm HS}=0.
$$
[物理命题检查](../../lean/PhysicalStatementChecks.lean)展开了极化矩阵、记录时间和双重极限。另已证明 $\|P_j(x)v\|_2\le2\|v\|_2$，供 (51) 后调用。下一节给出板上算子范数界。刚度平方根和 (52) 的矩阵乘积仍待处理。

## R6 滑动区间与量化算子

[R6 第三节](../rounds/ROUND6_FIRST_COLLISION.md#L101-L109)在 (51) 之后需要控制两条长外腿同时出现时的乘积。固定 $P_j$，令 $N=n+1$，$1\le L\le N$。对每个起点 $b$ 取
$$
 w_b(r)=L^{-1/2}{\bf1}_{(r-b)\bmod N<L}.
$$
[周期计数](../../lean/SlabHeat3D/SlidingCount.lean)从单步的两个端点出发，对有符号的整数平移求和。[平方和](../../lean/SlabHeat3D/SlidingPartition.lean)满足
$$
 \sum_b|w_b(r)|^2=1,\qquad
 \sum_b|w_b(r)-w_b(r+h)|^2\le 2|h|/L.
$$

**冻结后的主项。** 在 $b/N$ 冻结位置系数，以局部化输入 $w_bv$ 作常系数卷积。[三维周期字符](../../lean/SlabHeat3D/SlabCharacters.lean)把正向平移变成 (51) 的正号乘子。[离散 Fourier 能量](../../lean/SlabHeat3D/SlabGridEnergy.lean)在输入和输出两侧都带体积因子 $V=NM^2$。[逐个频率作用于两个极化组成的向量](../../lean/SlabHeat3D/FrozenSlab.lean)，再对频率和区间起点求平方和，主项的范数至多为 $\sup_x\|P_j(x)\|\|v\|$。

**误差。** 对一个位置系数 $a(X)=c e^{2\pi i p X}$、法向步长 $h$ 的平移，[精确差项](../../lean/SlabHeat3D/SlidingError.lean)的系数是
$$
 w_b(r)(a(r/N)-a(b/N))+a(b/N)(w_b(r)-w_b(r+h)).
$$
第一项在窗口内使用[周期字符的相位差](../../lean/SlabHeat3D/SlidingRows.lean)，跨缝时仍只走小于 $L$ 的正向距离。第二项用上述交换子界。[对起点和原板坐标同时求平方和](../../lean/SlabHeat3D/SlidingEnergy.lean)，再用三角不等式[合并有限个平移](../../lean/SlabHeat3D/SlidingQuantization.lean)，得到
$$
 \|\operatorname{Op}_n(P_j)\|\le\sup_x\|P_j(x)\|
 +\sum_{i\in P_j}|c_i|
 \left(2\pi |p_i|L/N+\sqrt{2|h_i|/L}\right).
$$
这里 $i$ 遍历有重数的全部矩阵模式。[取 $L=\lfloor\sqrt N\rfloor$](../../lean/SlabHeat3D/SlidingScale.lean)，两类误差对固定 $j$ 同时消失。该选择只用于实现原文的 $L\to\infty,\ L/N\to0$。

**代回原式。** 使用[欧氏算子范数](../../lean/SlabHeat3D/SlabOperatorNorm.lean)和[收敛的上界](../../lean/SlabHeat3D/QuantizedLimit.lean)，对 (51) 的同一族多项式已验证
$$
 \limsup_n\|\operatorname{Op}_n(P_j)\|\le\sup_x\|P_j(x)\|\le2.
$$
[原板定理](../../lean/SlabHeat3D/PhysicalQuantizedBound.lean)还给出逐向量形式。任取 $C>2$，对每个固定 $j$，充分大尺寸时该 $C$ 可用于所有输入。尺寸阈值可以依赖 $j$。[物理命题检查](../../lean/PhysicalStatementChecks.lean)核对了这一顺序。下一节完成 $D_H$ 的归一化 HS 替换和两侧乘积逼近。后续须接入 [R5 的乘积估计](../rounds/ROUND5_SIGNED_PAIR.md#L65-L70)和 R6 (52)。

## R6 刚度平方根与两侧矩阵乘积

[R6 (44)](../rounds/ROUND6_FIRST_COLLISION.md#L26-L35) 在能量坐标中写出 $D_H L_n(\xi)D_H$。[同轮 (52) 前](../rounds/ROUND6_FIRST_COLLISION.md#L101-L109) 要把 $D_H$ 换成裸周期乘子。记 $N=n+1$，$V=NM^2$，$d_V(A,B)=V^{-1/2}\|A-B\|_{\rm HS}$。

**刚度。** 取原板单位弹簧，$K_0$ 是补回跨端键且无 Hartree 位移的裸周期刚度。由[原板定义](../../lean/SlabHeat3D/PeriodicHartreeGeometry.lean)和[自洽界](../../lean/SlabHeat3D/HartreeFixedPoint.lean#L32-L35)，
$$
 K_H-K_0=\operatorname{diag}(3\epsilon v_H)-E^TE,\qquad 0<v_H\le\nu^{-2}.
$$
$E$ 每行读同一横向格点的两面之差。[端面计算](../../lean/SlabHeat3D/ClosingMass.lean)给 $\|E^TE\|_{\rm HS}^2\le4M^2$。因此[刚度误差](../../lean/SlabHeat3D/StiffnessMass.lean)满足 $d_V(K_H,K_0)\le3\epsilon/\nu^2+2/\sqrt N$。

**两套谱基。** 令 $U=\sqrt{K_H},W=\sqrt{K_0}$，分别取正交谱基 $P,Q$，频率为 $u_i,w_j$。在[混合坐标](../../lean/SlabHeat3D/MixedRootBasis.lean)中，
$$
 [P^T(K_H-K_0)Q]_{ij}=(u_i+w_j)[P^T(U-W)Q]_{ij}.
$$
[原板强制性与正根](../../lean/SlabHeat3D/RootDifference.lean)给 $u_i\ge\nu,w_j>0$。利用两侧换基保持平方和，得到[原板定量界](../../lean/SlabHeat3D/PhysicalRootMass.lean)。动量块恰好相消，故对 $D_H=\operatorname{diag}(U,I)$ 和 $D_0=\operatorname{diag}(W,I)$，
$$
 d_V(D_H,D_0)\le\nu^{-1}(3\epsilon/\nu^2+2/\sqrt N).
$$
[两块矩阵的极限](../../lean/SlabHeat3D/ChartReplacement.lean)仍以格点数归一化。

**周期识别。** [裸周期刚度](../../lean/SlabHeat3D/BarePeriodicRoot.lean)保留六个邻点的真实重数。[作用在三维字符上](../../lean/SlabHeat3D/BareStencil.lean)给 $\Omega(k)^2=\nu^2+\sum_{a=1}^3(2-2\cos k_a)$。正根取正频率。由对称性，[离散 Fourier 侧的两个块](../../lean/SlabHeat3D/BareMultiplier.lean)恰为 $\operatorname{diag}(\Omega(k),1)$。[两个能量矩阵的算子范数](../../lean/SlabHeat3D/ChartAction.lean)有共同尺寸一致界 $C_\nu$。

**代入 (51)。** 记 $P_{nj}=\operatorname{Op}_n(P_j)$。由 (44) 的 $\|L_n\|\le1/2$、[左右乘积估计](../../lean/SlabHeat3D/ProductDistance.lean)和[逐因子相减](../../lean/SlabHeat3D/FaceProduct.lean)，
$$
 d_V(D_H L_n D_H,D_0 P_{nj}D_0)
 \le C_\nu d_V(D_H,D_0)+C_\nu^2 d_V(L_n,P_{nj}).
$$
[原记录频率下的定理](../../lean/SlabHeat3D/PhysicalProductLimit.lean)给左端先取尺寸上极限、再令 $j\to\infty$ 的结果为零。原矩阵有统一算子界，近似矩阵对每个固定 $j$ 在充分大尺寸也有共同算子界。[物理检查](../../lean/PhysicalStatementChecks.lean)展开了两个乘积和 $\xi=\lambda/(q/\epsilon^2)$。

**余下接合。** 这里的原矩阵按 (44) 右端定义。要回到 [R5 (39)–(40)](../rounds/ROUND5_SIGNED_PAIR.md#L30-L54)，仍须核对原传播积分、取动量行、右乘符号，并控制两项收缩。固定短时间的周期比较、有限平移求和与极限端识别仍待完成。该步骤服务于 R6 (43) 和 [R12 (99)](../rounds/ROUND12_TRUE_QUADRATIC.md#L9-L28)。它也提供 [R9](../rounds/ROUND9_SECOND_COLLISION.md#L67) 调用的正根比较，逆矩阵和传播的比较另计。

## R5 两项收缩中的端面矩阵替换

本轮只改①。对应 [R5 (39)–(40)](../rounds/ROUND5_SIGNED_PAIR.md#L30-L54)、[第三节](../rounds/ROUND5_SIGNED_PAIR.md#L63-L89)、[R6 (44)](../rounds/ROUND6_FIRST_COLLISION.md#L27-L36) 和 [(52) 前后的逼近](../rounds/ROUND6_FIRST_COLLISION.md#L101-L109)。下游是 R6 (43) 在 R12 (99) 的使用。

**原传播。** [原坐标积分](../../lean/SlabHeat3D/NativeFaceIntegral.lean)逐列取 $E(a)$ 在两面的动量输出。两列输出相乘后只乘一次相位 $e^{i\xi a}$，两面分别带正负号。用已证的输出耗散和双线性积分界得到半轴绝对可积性。换到能量坐标并用正根对称性得到 $F_n(\xi)=D_H L_n(\xi)D_H$。另将[两时矩阵](../../lean/SlabHeat3D/NativeTwoTime.lean)定义为原传播作用于 $\operatorname{diag}(K_H^{-1},I)$ 的各列。由 $K_H^{1/2}K_H^{-1}=K_H^{-1/2}$ 得
$$
 C_n(u)=D_H^{-1}S(u)D_H^{-1},\qquad
 \|C_n(u)\|\le (1+1/\nu)^2\quad(u\ge0).
$$

**两个收缩。** [读取矩阵行](../../lean/SlabHeat3D/SignedContraction.lean)时，位置直接取 $P_q$，动量左侧取 $Y=P_pF$，右侧取 $Z=P_pF\Theta$。[反演](../../lean/SlabHeat3D/PairMatrixBounds.lean)只改变输入动量列的符号。记 $[A,B]=ACB^T$，$Q=[P_q,P_q]$。在同一对格点上逐元相乘，得到
$$
 T(C,F)=\frac1V\sum_{ij}
 \left(6Q_{ij}^3[Y,Z]_{ij}
 +18Q_{ij}^2[P_q,Z]_{ij}[Y,P_q]_{ij}\right).
$$
右侧用普通转置。两个记录使用相同的 $\xi$。[物理命题检查](../../lean/PhysicalStatementChecks.lean)展开了动量输入的符号、位置块、双和与 $\xi=\lambda/(\tau/\epsilon^2)$。

**误差。** 写 $d_V(A,B)=\|A-B\|_{\rm HS}/\sqrt V$。若 $C,F,C',F'$ 的算子范数都至多 $G\ge1$，[逐个矩阵乘积相减](../../lean/SlabHeat3D/BracketDistance.lean)控制每个括号的差。[取子块](../../lean/SlabHeat3D/PairSlice.lean)后每块逐元至多 $G^3$，HS 范数至多 $\sqrt V G^3$。[四因子相减](../../lean/SlabHeat3D/FourEntryMean.lean)后，对差因子和另一个因子用 Cauchy–Schwarz，余下两项用逐元界。两个 $\sqrt V$ 和分母 $V$ 相消。因此
$$
 |T(C,F)-T(C',F')|
 \le 96G^{11}\big(2d_V(F,F')+d_V(C,C')\big).
$$
这里的常数直接来自四项相减及原来的两种重数。

**代入记录。** 固定时间参数 $\tau>0$ 和频率参数 $\lambda\in\mathbb R$。令 $\xi_n=\lambda\epsilon_n^2/\tau$，$H_{nj}=D_0\operatorname{Op}_n(P_j)D_0$。对有共同算子界的两时矩阵 $C$，[原记录替换](../../lean/SlabHeat3D/NativeRecordLimit.lean)给
$$
 \lim_{j\to\infty}\limsup_{n\to\infty}
 |T(C,F_n(\xi_n))-T(C,H_{nj})|=0 .
$$
这里 $C$ 随板变化。[上极限证明](../../lean/SlabHeat3D/RecordApproximation.lean)用两类坐标共 $2V$ 行的平方和控制归一化距离，显式验证有界性。近似矩阵共同算子界的尺寸起点可依赖 $j$。原板 $C_n(u)$ 的实例已核验。

**仍须接入原式。** 上式只处理被积函数中的两条长记录。R5 (40) 的完整积分接合、(41) 的时间尾和 (42) 的总误差仍须核对。按原文先支付短时相位替换，再对内部两时矩阵作周期比较。须用逆矩阵恒等式和一次 Duhamel 得到 $\epsilon+N^{-1/2}$ 的误差尺度及周期算子界，才能把上式用于 (42) 中的 $C_n^0(u)$。R6 (52) 还需有限平移、同一位置的冻结求和、转置反转波数及极限端撤去逼近。此处没有推出 (43) 或穿越极限。

## R5 短时周期比较与内积分误差

本轮只改①。目标是 [R5 (40)–(42)](../rounds/ROUND5_SIGNED_PAIR.md#L43-L89) 在 [R6 (52)](../rounds/ROUND6_FIRST_COLLISION.md#L101-L109) 的使用。下文 $N=n+1$，$D=M^2$，$V=ND$，$U$ 是内部时差截断。记 $d_V(A,B)=\|A-B\|_{\rm HS}/\sqrt V$。用 $T(C,P)$ 记前节两项收缩，$P=F_n(\lambda/t)$ 始终是原板的同一个端面记录。

**先在原板截尾并估计相位。** [位置块](../../lean/SlabHeat3D/NativeRecordDecay.lean)的第 $ij$ 元是以 $(K_H^{-1}e_j,0)$ 为初态传播到 $u$ 后在 $i$ 读取的位置。故可直接使用 [R4 (26)](../../lean/SlabHeat3D/SlabPositionDecay.lean)。[两项分别估计](../../lean/SlabHeat3D/RecordDecayBound.lean)时，第一项对一个位置因子取逐元上界，对另两个位置因子取 HS 界，剩余括号逐元有界。第二项对两个位置因子取逐元上界，对两个混合括号取 HS 界。得到 (41)
$$
 |T(C_n(u),P)|\le C\big((1+u)^{-7/6}+(1+u)^{-7/3}\big).
$$
固定 $\nu>0,B,A\ge0$，在 $n\le AM$、原文小耦合范围及 $0\le u\le Bn$ 内，同一个 $C$ 对两种尺寸和一切实频率适用。由[原板截断](../../lean/SlabHeat3D/RecordTimeCut.lean)，$U\le u\le t$ 的费用至多 $12C(1+U)^{-1/6}$。在 $[0,U]$ 上先将相位换为一，用 $|e^{i\lambda u/t}-1|\le\min(2,|\lambda/t|U)$ 和 (41) 的时间可积性。此步未使用周期板的衰减。

**内部短时差。** [原坐标传播](../../lean/SlabHeat3D/ShortPropagator.lean)取漂移
$$
 A(H,g)=\begin{pmatrix}0&I\\-H&-\operatorname{diag}g\end{pmatrix}.
$$
[两时矩阵](../../lean/SlabHeat3D/ShortCovariance.lean)为 $E(u)\Sigma$，其中 $E(u)=\exp(uA)$，$\Sigma=\operatorname{diag}(H^{-1},I)$。原板用 $K_H$ 和真实端面阻尼，已与前节原坐标定义逐列核对。周期板用同尺寸、三方向周期的裸刚度 $K_0$ 和零阻尼。[能量导数](../../lean/SlabHeat3D/ShortEnergy.lean)为 $-2\sum_i g_i p_i^2$。[强制性与正根上界](../../lean/SlabHeat3D/ShortEnergyBounds.lean)给出[两套传播、初态及两时矩阵的统一算子界](../../lean/SlabHeat3D/ShortOperator.lean)。

[初态差](../../lean/SlabHeat3D/ShortInverse.lean)使用 $K_0^{-1}-K_H^{-1}=K_0^{-1}(K_H-K_0)K_H^{-1}$。动量块抵消。[漂移差](../../lean/SlabHeat3D/ShortBoundary.lean)中刚度沿用前节的质量与跨端键界，阻尼平方和至多 $4D$，含两面重合的情形。故
$$
 d_V(A_0,A_H)\le 3\epsilon/\nu^2+4/\sqrt N.
$$
[一次 Duhamel](../../lean/SlabHeat3D/ShortDuhamel.lean)沿 $X(s)=E_H(u-s)C_n^0(s)$ 求导，得到
$$
 X'(s)=E_H(u-s)(A_0-A_H)C_n^0(s).
$$
Lean 对整块矩阵与固定端点差的实内积使用[中值定理](../../lean/SlabHeat3D/ShortHSPath.lean)，即对上述一次积分取长度乘上界。两端分别为 $E_H(u)\Sigma_0$ 和 $C_n^0(u)$。再加初态差，得到[原式](../../lean/SlabHeat3D/ShortComparison.lean)
$$
 d_V(C_n(u),C_n^0(u))\le C_\nu(1+u)(\epsilon+N^{-1/2}),\qquad u\ge0.
$$

**代回两项收缩。** [逐因子界](../../lean/SlabHeat3D/ShortContraction.lean)中两条长记录的差均为零。[连续性](../../lean/SlabHeat3D/ShortContinuity.lean)保证有限时段积分存在。[积分到截断点](../../lean/SlabHeat3D/ShortIntegral.lean)后，[实际内积分](../../lean/SlabHeat3D/NativeInnerComparison.lean)满足
$$
 \begin{aligned}
 &\left|\int_0^t e^{i\lambda u/t}T(C_n(u),P)\,du
       -\int_0^U T(C_n^0(u),P)\,du\right|\\
 &\quad\le 12C\big((1+U)^{-1/6}+\min(2,|\lambda/t|U)\big)
       +C'_\nu(U+U^2)(\epsilon+N^{-1/2}).
 \end{aligned}
$$
这里 $0\le U\le t\le Bn$。对右侧目标中的周期协方差，已将上轮的共同算子界前提消去。[周期板记录替换](../../lean/SlabHeat3D/PeriodicRecordLimit.lean)给固定 $u,\lambda,\tau$ 下先取尺寸上极限、再撤去端面多项式逼近的误差为零。此处 $\xi_n=\lambda\epsilon_n^2/\tau$。

**边界。** 下一步按 [R3 (17)](../rounds/ROUND3_RECEIVER_PAIR.md#L30-L36) 做实频率平均，再接 $z^2t e^{-zt}dt$ 及 $\epsilon^2N$。尚未得到 (42) 的对数误差和总误差，仍须从原配对得到完整 (40)，支付 (37)–(38) 的二次项。(52) 的局部平移不变极限和 (43) 未闭合。

## R5 同频换序与四次项的外层误差

①中，[R5 (40)–(42)](../rounds/ROUND5_SIGNED_PAIR.md#L30-L89) 要在两条长记录上使用同一实频率，只替换内部短时协方差。本步从 [R1 (4)](../rounds/ROUND1_CROSSING.md#L39-L69) 前两项写成矩阵后的三时间积分开始。后续 [R6 (52)](../rounds/ROUND6_FIRST_COLLISION.md#L101-L109) 调用截断后的周期表达式。

**实线三角窗。** [R3 (17)](../rounds/ROUND3_RECEIVER_PAIR.md#L30-L36) 中 $t>0$。[分段积分](../../lean/SlabHeat3D/TentTransform.lean)和 [Fourier 反演](../../lean/SlabHeat3D/TentInversion.lean)给出[概率测度与缩放](../../lean/SlabHeat3D/RecordFourier.lean)
$$
 d\mu_t(x)=\frac{t}{2\pi}\operatorname{sinc}^2(tx/2)\,dx,\qquad
 (1-|s|/t)_+=\int e^{i\lambda s/t}\,d\mu_1(\lambda).
$$
这里 $\operatorname{sinc}(0)=1$。反演保留实线上的 $2\pi$ 和相位正号。

**从三时间积分到 (40)。** [两项格点和](../../lean/SlabHeat3D/MixedRecord.lean)保留系数 6 和 18。左、右矩阵取 [瞬时端面矩阵](../../lean/SlabHeat3D/RecordLegIntegral.lean)在不同时间 $a,b$ 的值，右侧乘 $\Theta$ 后作普通转置。令 $R(t)$ 为该格点和乘三角窗后在 $0<u\le t$、$a,b>0$ 上的积分，即 [rawQuartic](../../lean/SlabHeat3D/QuarticAreaIdentity.lean)。内部矩阵是 $E(u)\Sigma$。由逐板稳定性得到两条记录逐元绝对可积，内部在紧区间连续。[换序](../../lean/SlabHeat3D/QuarticTimeIdentity.lean)将 $s=u+a+b$ 的相位分配到三段。两条长记录同时成为 $F_n(\lambda/t)$，内部仍有 $e^{i\lambda u/t}$。没有复共轭，也没有独立抽取两个频率。

令 $D=M^2$、$N=n+1$、$V=ND$。由 `raw_quartic_identity`，$R(t)/V$ 正好等于 (40) 中先对 $u$ 再对 $\lambda$ 积分的值。`quartic_area_identity` 给出在 $[\delta n,Bn]$ 上乘 $z^2t e^{-zt}$ 积分后，左侧原因子 $\epsilon^2/D$ 对应右侧 $\epsilon^2 N$。

**代入 (42)。** 在更换内部传播之前，按原协方差的 (41) 控制去相位费用。[频率平均](../../lean/SlabHeat3D/PhaseAverage.lean)用 $|\lambda|=n$ 分开两段，中心按 $U|\lambda|/t$ 积分，尾部按 2 积分，得到 $O_\delta((U/n)\log(2+n))$。再用短时周期比较和[记录时长权重](../../lean/SlabHeat3D/RecordWeight.lean)总质量至多一。[外层估计](../../lean/SlabHeat3D/QuarticWindowError.lean)分别验证原式与替换式的可积性，并在选取允许序列之前给出常数。对 $n\epsilon^2\to\ell>0$、最终 $n\le A M$，充分大尺寸、$z>0$、$1\le U\le\delta n$，记 (42) 右侧周期主项为 $P_{n,U}$，则
$$
 \left|\frac{\epsilon^2}{D}\int_{\delta n}^{Bn}
 z^2 t e^{-zt}R(t)\,dt-P_{n,U}\right|
 \le C\left[U^{-1/6}+(U+U^2)(\epsilon+N^{-1/2})
             +\frac U n\log(2+n)\right].
$$
[独立命题检查](../../lean/PhysicalStatementChecks.lean)从面积归一化左端直接核对该式。端面记录始终使用原板。

**还缺的接合。** 从原 $H_{H,P^H}$ 出发，仍要在平稳 OU 下识别 $Y_{ai}=\partial_{p_i} f_a$、两时协方差及全部 Wick 配对，核对原单纯形和 $y=zt$ 换元。另须按 [R5 (37)–(38)](../rounds/ROUND5_SIGNED_PAIR.md#L14-L28) 对第三项做两次分部积分和记录时长平均。上述误差不含该项的 $O(n^{-1})$。完整 (42)、(52) 的局部求和和撤去逼近仍待验证。

## R1 原配对与中窗换元

①中，[R1 (4)](../rounds/ROUND1_CROSSING.md#L34-L69) 是 [R5 (37)–(42)](../rounds/ROUND5_SIGNED_PAIR.md#L14-L89) 的输入。上轮从两个四次收缩写成矩阵之后开始。本轮把该结果接回原来的
$\langle\Theta P^H_u B f_a,B f_b\rangle_H$，再接到 $\mathcal W H_{H,P^H}$。这里 $B$ 是不含 $\epsilon$ 的原扰动，$f_a=P_a^H\sigma$。

**原导数与反演。** [RecordDerivative](../../lean/SlabHeat3D/RecordDerivative.lean) 对已证的端面源演化取动量导数。Hessian 对称，动量导数作用于两个因子所得的两项相等，抵消二次式前的 $1/2$。[NativeRecordRow](../../lean/SlabHeat3D/NativeRecordRow.lean) 换回原坐标，所得行正是
$P_p E(a)^T P_p^T J P_p E(a)$ 的第 $i$ 行。左右端口分别保留符号。[RecordReversal](../../lean/SlabHeat3D/RecordReversal.lean) 用参考律的动量对称性将反演移到右槽。[RecordSiteSource](../../lean/SlabHeat3D/RecordSiteSource.lean) 把两侧 $B f$ 写为格点和，并识别反演前后相同的内部收缩 $d_{ai}$。

**原平稳 OU 的 Wick 配对。** [RecordStationary](../../lean/SlabHeat3D/RecordStationary.lean) 在原初态与浴噪声的乘积测度上证明端点代表与实际路径几乎处处一致。初态和噪声的协方差按耗散恒等式相加，恢复能量坐标的单位协方差，由正态律得到平稳性。[RecordAffine](../../lean/SlabHeat3D/RecordAffine.lean) 固定噪声后，端点行对初态的导数正是原传播转置。[RecordCovariance](../../lean/SlabHeat3D/RecordCovariance.lean) 把跨槽收缩还原为 $E(u)\Sigma$ 上的双线性配对。

原文用 Wick 正交和配对数。Lean 通过同一高斯配对递推计算这些数。[WickTransfer](../../lean/SlabHeat3D/WickTransfer.lean) 用参考律分部积分逐个收缩右侧 $:Z^3:$ 的三个标号。记 $X,Y,Z,U$ 如原文，$a_*=c_{XZ}$、$b_*=c_{YZ}$，$D_Z$ 表示与 $Z$ 收缩。[RecordWickSlice](../../lean/SlabHeat3D/RecordWickSlice.lean) 中 $D_Z^3(:X^3:Y\,U)$ 的两类贡献为

$$
 (6a_*^3Y+18a_*^2 b_*X)U
 +3d_{bj}\bigl(6a_*^2XY+6a_*b_*(X^2-c_{XX})\bigr).
$$

第一括号再与 $U$ 收缩。第二括号按平稳性取均值，中心平方消失，保留 $18d_{ai}d_{bj}a_*^2$。[StationaryWickPair](../../lean/SlabHeat3D/StationaryWickPair.lean) 和 [ReferenceRecordPair](../../lean/SlabHeat3D/ReferenceRecordPair.lean) 给出原被积量的可积性与三项恒等式。两次 $B$ 的负号相消，系数依次是 6、18、18。换腿项完整保留。

**回到原中窗。** [RecordSimplex](../../lean/SlabHeat3D/RecordSimplex.lean) 用保测度变换 $(u,a,b)\mapsto(u+a+b,a,b)$。单纯形以 $a,b>0$、$a+b<s$ 的二维 Lebesgue 积分表示，边界为零测集。三角窗在 $s>t$ 消失。[ReferenceSimplex](../../lean/SlabHeat3D/ReferenceSimplex.lean) 按原文除以一次 $D=M^2$，并以 $y=zt$ 换回记录时长。[QuadraticWindow](../../lean/SlabHeat3D/QuadraticWindow.lean) 从两条内部收缩的逐板绝对可积性得到二次项在正时长紧窗的可积性。

[reference_window_error](../../lean/SlabHeat3D/ReferenceWindow.lean) 现在直接给出

$$
 \left|\epsilon^2\bigl(\mathcal W H_{H,P^H}-Q_n\bigr)-P_{n,U}\right|
 \le C\left[U^{-1/6}+(U+U^2)(\epsilon+N^{-1/2})
          +\frac U n\log(2+n)\right].
$$

$P_{n,U}$ 是 (42) 的周期主项。$Q_n$ 是代码中的 `quadraticWindow`，即

$$
 \frac{18}{D}\int_{\delta n}^{Bn}z^2t e^{-zt}\,dt
 \int_0^t du\sum_{ij}H_{ij}(u)^2
 \int_{a,b>0}(1-(a+b+u)/t)_+ d_{ai}d_{bj}\,da\,db .
$$

常数先于允许序列、$z>0$ 和 $1\le U\le\delta n$ 选取。原窗口、三项收缩和剩余积分在[独立检查](../../lean/PhysicalStatementChecks.lean)中展开核对。下一步按 (37)–(38) 证明 $\epsilon^2 Q_n=O(n^{-1})$，此处须恢复 $z=\alpha\epsilon^2$ 的宽度尺度。完整 (42) 仍待这一步。R1 (2) 中真实 Gibbs 与传播的差项、R6 (52) 的局部极限也未由本步解决。

## R5 带号卷积与完整中窗误差

本步只处理 [R1 (4)](../rounds/ROUND1_CROSSING.md#L52-L69) 已出现的第三项。它与前两项合起来给出 [R5 (42)](../rounds/ROUND5_SIGNED_PAIR.md#L73-L87)，供 [R6 (43)](../rounds/ROUND6_FIRST_COLLISION.md#L13-L22) 和 [R12 (99)](../rounds/ROUND12_TRUE_QUADRATIC.md#L9-L28) 使用。

**原配对与伴随。** [中心化高斯分部](../../lean/SlabHeat3D/CenteredRead.lean)和[端面配对](../../lean/SlabHeat3D/ContactPair.lean)把
$x_i(a)=\langle q_i^2-c_i,P_a^H\sigma\rangle_H$
写成确定性端面动量平方的带号和。[初态解码](../../lean/SlabHeat3D/InternalPrimitive.lean)给出 $(K_H^{-1}e_i,0)$，故 $x_i(0)=0$。[伴随作用](../../lean/SlabHeat3D/ContactDrift.lean)在这两个协方差行上计算，每次求导将一条位置行换成负动量行。两项相加正是 $-2q_ip_i$ 的配对。[动量分部](../../lean/SlabHeat3D/ContactMomentum.lean)给出 $x_i'=-2d_{ai}$。[端面耗散](../../lean/SlabHeat3D/InternalMass.lean)给出正半轴积分界 $c_i/2\le 1/(2\nu^2)$。求导使用光滑延拓，只有卷积使用负时间零延拓。

**[R5 (37)–(38)](../rounds/ROUND5_SIGNED_PAIR.md#L14-L28)。** 在 $t-u>0$ 的三角形上[两次分部积分](../../lean/SlabHeat3D/TentParts.lean)，先得到[带号等式](../../lean/SlabHeat3D/SignedTentPair.lean)
$$
 \int (1-(a+b+u)/t)_+d_{ai}d_{bj}\,da\,db
 = (x_i*x_j)(t-u)/(4t).
$$
$u\ge t$ 时两边都为零。此后才取绝对值。时长权中的 $t$ 消去分母的 $t$，指数因子至多为一。[卷积积分界](../../lean/SlabHeat3D/FoldMass.lean)对每个平移仍成立。[整块平方和](../../lean/SlabHeat3D/PositionSquareMass.lean)给 $\sum_{ij}|H_{ij}(u)|^2\le C_\nu V$。[换序](../../lean/SlabHeat3D/FoldCharge.lean)把绝对值上界中的时长扩到整条实线，内部时差仍只积到 $Bn$。由 $V/D=N=n+1$，[时长积分](../../lean/SlabHeat3D/QuadraticWindowCost.lean)给
$$
 |\epsilon^2 Q_n|\le C_\nu\epsilon^2z^2 N Bn
 \le 2C_\nu B R^2(\ell+1)^3/n
$$
对 $z=\alpha\epsilon^2,\ 0<\alpha\le R,\ 0<n\epsilon^2\le\ell+1,\ n\ge1$ 成立。此界只用于时长积分后的量。

**代回原式。** [reference_approximation](../../lean/SlabHeat3D/ReferenceApproximation.lean)对任意固定宽度上界 $R$，先取常数，再沿 $n\epsilon^2\to\ell>0$、最终 $n\le A M$ 的序列，在充分大尺寸上同时对上述宽度和 $1\le U\le\delta n$ 给出
$$
 |\epsilon^2\mathcal W H_{H,P^H}-P_{n,U}|
 \le C\left[n^{-1}+U^{-1/6}+(U+U^2)(\epsilon+N^{-1/2})
             +\frac U n\log(2+n)\right].
$$
这保留先固定 $U$ 取尺寸极限再令 $U$ 增大的次序，也覆盖最终落在此范围的移动正宽。[独立命题检查](../../lean/PhysicalStatementChecks.lean)展开初态、导数、卷积分段、面积和 (42) 的主项。周期替换只作用于内部两时矩阵。两条端面腿仍来自原开板，仍须按 (52) 同时取极限。真实 Gibbs 与传播的差项也仍待处理。

## R6 周期两时乘子与有限平移

[R6 (52)](../rounds/ROUND6_FIRST_COLLISION.md#L101-L114) 在固定内部时差 $u$ 下处理 [R5 (42)](../rounds/ROUND5_SIGNED_PAIR.md#L73-L87) 的两项收缩。此处验证到把三个矩阵都写成固定有限平移，供 (43) 和 R12 (99) 使用。

**两时线。** [周期网格方程](../../lean/SlabHeat3D/PeriodicGridDrift.lean)从实际无阻尼漂移和初态矩阵 $\operatorname{diag}(K_0^{-1},1)$ 得到 $\dot q=p,\ \dot p=-\Omega^2 q$，这里 $q,p$ 是每个波数上的列分量。按[原极化](../rounds/ROUND6_FIRST_COLLISION.md#L36-L40)投影，$e_s=(1,-is)^T/\sqrt2$，$D=\operatorname{diag}(\Omega,1)$。[投影分量](../../lean/SlabHeat3D/PeriodicPolarFlow.lean) $e_s^*D(q,p)^T$ 的时间因子为 $e^{-isu\Omega}$。重构并代入初态后，[复矩阵作用](../../lean/SlabHeat3D/PeriodicLineAction.lean)在每个网格点的乘子恰为

$$
 C_u^0(k)=D(k)^{-1}\left(\sum_{s=\pm1}e^{-isu\Omega(k)}e_s e_s^*\right)D(k)^{-1}.
$$

这里的共轭只来自极化投影。两条长腿之间仍按 R5 的双线性转置收缩。

**三角多项式逼近。** $\nu>0$ 保证逆频率连续。对固定 $u$，[一致逼近](../../lean/SlabHeat3D/SpatialInputs.lean)同时处理 $C_u^0$ 和 $D$ 的全部矩阵元。利用已有的环面三角多项式稠密性，在位置坐标取零得到常系数有限平移，利用了这两个乘子与位置无关。若逐元误差至多 $\delta$，[离散 Parseval](../../lean/SlabHeat3D/SpatialGridError.lean)给算子误差至多 $2\delta$，[归一化 HS 误差](../../lean/SlabHeat3D/SpatialDistance.lean)至多 $\sqrt2\,2\delta$。分母为 $\sqrt V$，分子计入两种坐标。对端面矩阵中间的 (51) 多项式，只在固定次数后使用滑动区间给出的最终一致算子界。

**代回 (42)。** 令 $\xi=\lambda\epsilon^2/\tau$，$\tau=y/\alpha>0$ 固定。[原端面逼近](../../lean/SlabHeat3D/NativePolynomialNear.lean)从 (51) 和两侧能量变换得到归一化 HS 误差。只在证明中延拓不满足 Hartree 小量条件的有限前缀，尾部的原耦合、频率和矩阵全部一致。[两侧替换](../../lean/SlabHeat3D/SpatialReplacement.lean)分别估计两个 $D$ 因子，再用 R5 的整块矩阵连续性同时控制两条端面腿。

具体地，[finite_shift_reduction](../../lean/SlabHeat3D/FiniteShiftReduction.lean)先给定 $u\ge0$ 和任意 $\eta>0$，选出固定有限平移 $C_*,D_*$。对每条允许序列和固定 $\lambda,\tau$，对充分大的端面逼近阶 $j$，再对依赖于 $j$ 的充分大尺寸，令 $F_*=D_*\operatorname{Op}_n(P_j)D_*$，有

$$
 \left|\mathcal F(C_n^0(u),P_pF_n(\xi),P_pF_n(\xi)\Theta)
 -\mathcal F(C_*,P_pF_*,P_pF_*\Theta)\right|\le\eta .
$$

两个常系数多项式的符号也分别在 $\eta$ 内一致逼近 $C_u^0,D$。[独立命题检查](../../lean/PhysicalStatementChecks.lean)展开了原漂移、两个极化的符号、平移支撑和 $6,18$ 两项的体积归一化。尺寸阈值可依赖于固定参数。尚未证明对 $u$ 或 $\tau$ 变化的一致极限。下步须对固定多项式冻结位置、取和并在极限端撤去逼近，才可进入 (53) 和后续积分。

## R6 固定平移的局部收缩

[R6 (52)](../rounds/ROUND6_FIRST_COLLISION.md#L103-L114) 在固定 $u$ 下先取尺寸极限。本步从上节的有限平移归约出发，证明固定多项式的极限并代回 [R5 (42)](../rounds/ROUND5_SIGNED_PAIR.md#L73-L87)。

**位置冻结。** 常系数平移和端面 Fejér 多项式都由如下[单项](../../lean/SlabHeat3D/RowTranslation.lean)组成，其中 $N=n+1$，$X_a=a_1/N$，$h\in\mathbb Z^3$，$p\in\mathbb Z$，

$$
 A_n(a,b)=\mathbf 1_{b=a+h\bmod(N,M,M)}
          c_n e^{2\pi i p X_a},\qquad c_n\to c .
$$

两项相乘时，第二项的位置频率 $p'$ 在第一项位移 $h$ 后读出，产生精确因子 $e^{2\pi i p'h_1/N}$。转置把位移换为 $-h$，同时产生 $e^{-2\pi i p h_1/N}$。跨端卷绕也满足这两个等式。固定多项式后相位趋于一，所以[乘积和转置](../../lean/SlabHeat3D/RowExpansion.lean)可以在同一 $X$ 读系数。转置在符号上还交换矩阵指标并反转全部三个波数，不取复共轭。

**同一格距与体积归一化。** [局部系数](../../lean/SlabHeat3D/LocalCoefficient.lean)用三个角变量的归一化 Haar 乘积测度，
$$
 [f]_h(X)=\int f(X,k)e^{-ih\cdot k}\,dk .
$$
在有限和中，字符正交把位移恰为 $h$ 的全部项相加。固定有限支撑后，[不同整数位移最终在网格上分开](../../lean/SlabHeat3D/SeparateSteps.lean)。对共同的一对格点 $a,b$，四条线必须使用相同相对格距。沿位置单元的左端点，[原条目逐点趋于局部系数](../../lean/SlabHeat3D/FrozenEntry.lean)。每格的权重是 $1/V$，横截面求和后位置权重为 $1/N$。[Riemann 求和](../../lean/SlabHeat3D/FourRowsLimit.lean)通过单元常值函数和支配收敛实现。支配界只用于固定多项式，可以依赖其系数和支撑。

**原两项收缩。** 记 $F=D_*P_jD_*$，$C=C_*$。对位置或动量指标 $s,t$，令 $A_q=B_q=I$，$A_p=F$，$B_p=F\Theta$。代码中 [localBracket](../../lean/SlabHeat3D/LocalContraction.lean) 对应
$$
 R_{st}(X,k)=\big[A_s(X,k)C(X,k)B_t(X,-k)^T\big]_{st},
 \qquad Q=R_{qq}.
$$
[fixed_shift_limit](../../lean/SlabHeat3D/FixedShiftLimit.lean) 将上节固定多项式的真实板收缩送到
$$
 \int_0^1\!\left(6\sum_h[Q]_h^3[R_{pp}]_h+
       18\sum_h[Q]_h^2[R_{qp}]_h[R_{pq}]_h\right)dX .
$$
每个局部系数都在同一 $X$ 取值。这里的两个和有有限支撑。右腿的动量反演在转置之前，系数定义中的共轭只作用于 Fourier 字符。

**代回 (42)。** 同文件的 local_polynomial_reduction 先给定 $u\ge0$ 和 $\eta>0$，选取 $C_*,D_*$ 同时逼近原两时线和能量因子。沿每条允许序列，对固定 $\lambda,\tau$，充分大的端面阶 $j$ 和随后充分大的尺寸，原被积量与上述局部积分的差至多 $\eta$。阈值允许依赖 $j$。[独立命题检查](../../lean/PhysicalStatementChecks.lean)展开了测度、右腿符号、两项系数、体积平均和代回后的量词。仍须在极限端用 Parseval 和逐元上界控制撤去逼近的误差，才得到真实符号下的 (52)。本步尚未执行 (53) 或记录窗的外层极限。

## R6 撤去局部收缩中的多项式逼近

[原文 (52) 最后一步](../rounds/ROUND6_FIRST_COLLISION.md#L103-L109)用 Parseval 与逐元界撤去固定平移逼近。下游 [式 (53)](../rounds/ROUND6_FIRST_COLLISION.md#L111-L122) 需要两条长腿同时恢复，并保留两个收缩项的符号。下面固定 $u\ge0,\lambda,\tau$。

**平方和。** 固定 $X$，记 $a_h$ 为角变量函数 $a$ 对相对格距 $h\in\mathbb Z^3$ 的 Fourier 系数，测度是三个归一 Haar 的乘积。[LocalBessel](../../lean/SlabHeat3D/LocalBessel.lean) 从字符正交性证明这里用到的 Parseval 上界
$\sum_{h\in H}|a_h|^2\le\|a\|_2^2$
对每个有限 $H$ 成立。单点给出逐元界。对前两因子用 Cauchy–Schwarz，后两因子用逐元界，得到
$$
\sum_h |a_h b_h c_h d_h|\le\|a\|_2\|b\|_2\|c\|_2\|d\|_2 .
$$
[WaveFourBound](../../lean/SlabHeat3D/WaveFourBound.lean) 对带号和逐因子作差，从同一上界推出四个角函数在平方范数中同时收敛时的连续性。[LocalFourLimit](../../lean/SlabHeat3D/LocalFourLimit.lean) 将它用于上节共同格距的和。

**同一位置和两条长腿。** [WaveFrameLaw](../../lean/SlabHeat3D/WaveFrameLaw.lean) 验证帧测度在 framePoint 下正好给出 $dX\,dk$。由原有的端面连续点结果，几乎每个 $X$ 上 Fejér 逼近对几乎所有 $k$ 收敛。反演保持三向 Haar，故可以在同一位置同时使用 $k$ 与 $-k$ 的结论。[BracketControl](../../lean/SlabHeat3D/BracketControl.lean) 将 $DLD$ 放回左槽，右槽仍取反向波数、乘 $\Theta$ 后作普通转置。局部括号按动量行读取。这里没有对换腿振幅取模。

[SpatialRemoval](../../lean/SlabHeat3D/SpatialRemoval.lean) 对两种光滑乘子用紧性和一致逼近，对端面多项式用原有逐元界。矩阵相乘后仍有独立于阶数、位置和波数的上界。[WaveSlice](../../lean/SlabHeat3D/WaveSlice.lean) 对平方差用支配收敛，给出上述角函数的平方范数收敛。再用四因子上界支配 $X$ 积分。[ContractionDominated](../../lean/SlabHeat3D/ContractionDominated.lean) 和 [RemoveLocalPolynomials](../../lean/SlabHeat3D/RemoveLocalPolynomials.lean) 因而同时给出真实局部收缩的可积性和两项带号积分的极限。

**代回原式。** [local_record_limit](../../lean/SlabHeat3D/LocalRecordLimit.lean) 令第 $r$ 次光滑逼近误差至多 $1/(r+1)$，选 $j(r)\ge r$ 满足上节的端面逼近阈值。先选定使局部积分误差和有限板逼近容差均小于给定半误差的 $r$，再取充分大的板。这样对每条 $n\epsilon_n^2\to\ell,\ M_n\to\infty$ 的允许序列都有
$$
\mathcal F(C_n^0(u),P_pF_n(\xi_n),P_pF_n(\xi_n)\Theta)
\longrightarrow \int_0^1 \mathcal F_{\rm loc}(X;C,DLD)\,dX .
$$
这里 $\xi_n=\lambda\epsilon_n^2/\tau$，左侧正是 [R5 (42)](../rounds/ROUND5_SIGNED_PAIR.md#L74-L80) 中按板体积归一的两项收缩。右侧 $C$ 是裸周期两时线的极限符号。[命题检查](../../lean/PhysicalStatementChecks.lean) 展开有限板的 $6,18$ 两项及体积分母，并核对 $DLD$ 两侧的能量因子。板尺寸没有取子列。尚须按 (53) 化到零总动量面，核对两槽极化比、负号与配对系数，随后处理 (54) 和外层时钟积分到 (43)。

## R6 四腿收缩

[式 (53)](../rounds/ROUND6_FIRST_COLLISION.md#L111-L123) 需要 [式 (52)](../../lean/SlabHeat3D/LocalRecordLimit.lean) 中两项收缩在**同一内部位置** $0<X<1$ 的值。记 $k_0,k_1,k_2$ 独立服从三向归一 Haar，$k_3=-(k_0+k_1+k_2)$，所有波数都在环面上。下式的 $dk$ 表示这三个自由波数的乘积测度。

**从共同格距到零总波数。** [ClosedWaves](../../lean/SlabHeat3D/ClosedWaves.lean) 用平移与反演不变性核对第四个波数也有归一 Haar 边际。对四个局部行符号 $a,b,c,d$，略去共同的 $X$，有
$$
 \sum_h a_h b_h c_h d_h
 =\int a(k_0)b(k_1)c(k_2)d(k_3)\,dk .
$$
[ClosedCharacter](../../lean/SlabHeat3D/ClosedCharacter.lean) 把第四个平移字符拆成前三个波数上同一格距字符的共轭乘积。[ClosedFinite](../../lean/SlabHeat3D/ClosedFinite.lean) 用字符正交性逐项相加，允许多个平移项有同一格距。[ClosedLimit](../../lean/SlabHeat3D/ClosedLimit.lean) 在左边用 (52) 的平方和连续性，在右边用四个边际和一致逐元界作支配收敛。[RecordRows](../../lean/SlabHeat3D/RecordRows.lean) 在每个内部位置使用上节的光滑多项式与端面 Fejér 逼近。只需去掉零测的掠射波数。

**两槽与符号。** [PairAverage](../../lean/SlabHeat3D/PairAverage.lean) 在共同格距的和中平均两槽各自的换腿位置。相同位置有四种，不同位置有十二种。乘 $4!/4^2$ 后分别给出原来的 $6,18$。这样每一种位置选择都可用上面的同一个三重积分。

[ImpactReversal](../../lean/SlabHeat3D/ImpactReversal.lean) 直接核对反向波数下的碰壁序列，得到 $f_s(X,-k)=f_{-s}(X,k)$，包括掠射处的零约定。[SlotRead](../../lean/SlabHeat3D/SlotRead.lean) 用 $L$ 的极化作用及 $D$ 与 $D^{-1}$ 的消去，得到原位移读取 $1/(\sqrt2\,\Omega)$。换腿时左槽多乘 $-is\Omega f_s$，右槽的 $\Theta$ 将共轭极化换回原极化，故右槽多乘 $-is\Omega f_{-s}$。右槽的记录相位保持原值。[PolarLine](../../lean/SlabHeat3D/PolarLine.lean) 将两个读数同时代回原两时线。

设 $\Phi_s=\sum_i s_i\Omega_i$，$D_\pm=\sum_i s_i\Omega_i f_{\pm s_i}(X,k_i)$。[FourPolarProduct](../../lean/SlabHeat3D/FourPolarProduct.lean) 展开四条线的极化和。[SignedFourAverage](../../lean/SlabHeat3D/SignedFourAverage.lean) 保留两个 $-i$ 的乘积以及四个 $1/2$，给出 $-4!/(4^2 2^4)=-3/32$。[FourWaveRegularity](../../lean/SlabHeat3D/FourWaveRegularity.lean) 与 [FourIntegrable](../../lean/SlabHeat3D/FourIntegrable.lean) 用正质量、紧性和非掠射处的连续性核对每个符号项可积。因此 [four_leg_formula](../../lean/SlabHeat3D/FourLegFormula.lean) 在每个 $0<X<1$ 给出
$$
 \mathcal F_{\rm loc}(X)=-\frac3{32}\sum_{s\in\{\pm1\}^4}
 \int e^{-iu\Phi_s}\frac{D_+D_-}{\prod_i\Omega_i^2}\,dk .
$$
[FourCosine](../../lean/SlabHeat3D/FourCosine.lean) 同时翻转全部符号，使 $\Phi_s$ 变号且 $(D_+,D_-)$ 变为 $(-D_-,-D_+)$。故可将上式指数换为余弦，对复值记录也成立。

**代回与边界。** [four_record_limit](../../lean/SlabHeat3D/FourRecordLimit.lean) 将 [R5 (42)](../rounds/ROUND5_SIGNED_PAIR.md#L74-L80) 中的原体积归一收缩送到上式余弦形式的 $X$ 积分，保留 (52) 的全部允许序列和固定的 $u,\lambda,\tau$。[物理命题检查](../../lean/PhysicalStatementChecks.lean) 展开零总波数、两槽符号、分母、Haar 测度及有限板原和。这里没有取半轴时间积分。[原文下一段](../rounds/ROUND6_FIRST_COLLISION.md#L125-L134) 先对位置平均再用 (41) 的时间界，还要处理共振测度撤宽与临界集，才能识别 (54) 的预定形式。

## R6 半轴时间积分与二对二共振

本步对应 [R6 (53) 后第一段](../rounds/ROUND6_FIRST_COLLISION.md#L123-L125) 和 [R1 预定形式](../rounds/ROUND1_CROSSING.md#L136-L146)。设 $F(u)$ 为 (53) 先对 $0<X<1$ 平均的收缩。固定 $\nu>0,\ell\ge0,\lambda,\tau$，保留原记录的复相位。以下时间积分只对这个位置平均撤去阻尼。

**从原板取得时间界。** [AveragedDecay](../../lean/SlabHeat3D/AveragedDecay.lean) 使用 [R5 (41) 的原板估计](../../lean/SlabHeat3D/NativeRecordDecay.lean) 和[短时周期误差](../../lean/SlabHeat3D/ShortContraction.lean)。因 [four_record_limit](../../lean/SlabHeat3D/FourRecordLimit.lean) 对全部允许序列给出同一个 $F(u)$，估计这个函数时取 $M=n+1$、$\epsilon_n=\sqrt{\ell/n}$（只用 $n>0$）。固定 $u\ge0$ 后，充分大的板满足 $u\le n$、长宽比及小耦合条件。周期替换误差至多 $C_\nu(1+u)(\epsilon_n+(n+1)^{-1/2})$，从而
$$
 |F(u)|\le C_\nu\big((1+u)^{-7/6}+(1+u)^{-7/3}\big).
$$
这个辅助序列只用于传递估计。(42) 所用的固定时差极限仍覆盖原序列。

**阻尼与换序。** [JointFourAmplitude](../../lean/SlabHeat3D/JointFourAmplitude.lean) 和 [JointFourBound](../../lean/SlabHeat3D/JointFourBound.lean) 对位置与三个自由波数的联合测度核对可测性。正质量、紧性和 $|f_s|\le1/2$ 给出统一振幅界。[PositionAverage](../../lean/SlabHeat3D/PositionAverage.lean) 得到 $F$ 连续。[RemoveTimeDamping](../../lean/SlabHeat3D/RemoveTimeDamping.lean) 用上述衰减证明半轴绝对可积，并由支配收敛把时间阻尼送到零。

对每个 $\eta>0$，[DampedSwap](../../lean/SlabHeat3D/DampedSwap.lean) 用指数衰减与联合振幅可积性逐符号交换积分。[DampedCosine](../../lean/SlabHeat3D/DampedCosine.lean) 只对标量 Laplace 积分取实部，得到
$$
 \int_0^\infty e^{-\eta u}\cos(u\Phi_s)\,du
 =\frac{\eta}{\eta^2+\Phi_s^2}.
$$
[PositiveResonance](../../lean/SlabHeat3D/PositiveResonance.lean) 将它代回 (53)，系数仍为 $-3/32$。没有逐位置或逐符号断言无阻尼的时间可积性。

**排除和归并。** [ChordTriangle](../../lean/SlabHeat3D/ChordTriangle.lean) 按 R1 对各坐标弦长用三角界，再对质量与三条弦组成的欧氏向量使用三角不等式。正质量使 $\Omega(k+k')<\Omega(k)+\Omega(k')$。[UnbalancedPhase](../../lean/SlabHeat3D/UnbalancedPhase.lean) 在零总波数下排除非二对二零点。[UnbalancedLimit](../../lean/SlabHeat3D/UnbalancedLimit.lean) 用紧性控制这些项的 $1/\Phi_s^2$，故它们的正宽积分随 $\eta\downarrow0$ 消失。

[ResonanceSymmetry](../../lean/SlabHeat3D/ResonanceSymmetry.lean) 和 [SixResonances](../../lean/SlabHeat3D/SixResonances.lean) 用自由波数置换及同时翻转四个符号，证明余下六项在每个正宽处相同。[CollisionCoordinates](../../lean/SlabHeat3D/CollisionCoordinates.lean) 取 $s=(+,+,-,-)$，反转第三个自由波数。原来的第四个波数相应变为 $-(k_0+k_1-k_2)$。用频率偶性和 $f_s(X,-k)=f_{-s}(X,k)$ 后，四腿按 R1 读取 $k_3=k_0+k_1-k_2$。

**代回与未付步骤。** 记 $\Delta f=\sum_i s_i\Omega_i f(X,k_i)$、$\Phi=\sum_i s_i\Omega_i$、$\delta_\eta(a)=\eta/[\pi(\eta^2+a^2)]$。[CollisionWidth](../../lean/SlabHeat3D/CollisionWidth.lean) 核对正宽积分的可积性、换元与 $\pi$ 因子。[resonance_time_limit](../../lean/SlabHeat3D/ResonanceTimeLimit.lean) 得到
$$
 \lim_{\eta\downarrow0}
 -\frac{9\pi}{16}\int_0^1\!\!dX\int
 \delta_\eta(\Phi)\frac{\Delta f_+\,\Delta f_-}{\prod_i\Omega_i^2}
 \,dk_0\,dk_1\,dk_2
 =\int_0^\infty F(u)\,du .
$$
三个自由波数均使用归一 Haar。两个差的乘积保留原双线性约定。[物理命题检查](../../lean/PhysicalStatementChecks.lean) 独立展开符号、波数、分母、宽度、系数和积分次序。

该极限的存在已由时间侧证明。[式 (54)](../rounds/ROUND6_FIRST_COLLISION.md#L127-L134) 还要求它等于预定正则面上的带号形式。下一节给出与宽度无关的单腿边际界。还须排除临界质量，识别正则面测度并恢复端面振幅。外层记录时钟到 (43) 仍待接合。

## R6 正宽测度的单腿边际

[R6 撤宽核对第一段](../rounds/ROUND6_FIRST_COLLISION.md#L127-L134) 调用
[R1 三核估计](../rounds/ROUND1_CROSSING.md#L136-L146)。记 $dk$ 为归一 Haar，
$k_3=k_0+k_1-k_2$，$\Phi=\Omega_0+\Omega_1-\Omega_2-\Omega_3$，
$d\mu_\eta=\eta\,dk_0dk_1dk_2/[\pi(\eta^2+\Phi^2)]$。
[resonance_marginals](../../lean/SlabHeat3D/ResonanceMarginals.lean) 证明，对每个 $\nu>0$
存在 $K_\nu\ge0$，使所有 $\eta>0$、$i=0,1,2,3$ 和可测 $E$ 同时满足
$$
  \mu_\eta\{k_i\in E\}\le K_\nu\int_E dk .
$$

固定 $k_0=a$。在 $u\ge0$ 上取 $f=e^{iu\Omega}$，$g=r=e^{-iu\Omega}$。
除去模一因子，所需相位平均为 $\int f(b)g(c)r(a+b-c)\,db\,dc$。
[字符与积分归一化](../../lean/SlabHeat3D/HaarScalarKernel.lean) 将
$\int f\chi_h\,dk$ 逐项识别为 [R4 (35)](../rounds/ROUND4_REFLECTED_PROPAGATION.md#L121-L129)
中质量平方为 $\nu^2$ 的核。

[有限平方和](../../lean/SlabHeat3D/LegFourierSquares.lean) 和
[三核乘积](../../lean/SlabHeat3D/ThreeLegConvolution.lean) 实现原文中两次 Parseval 所需的不等式。
只将依赖腿 $r$ 一致逼近为误差至多 $\delta$ 的三角多项式 $R$，先合并相同频率。
对有限和
$$
 \sum_h\chi_h(a)\left(\int f\chi_h\,dk\right)\widehat g(h)\widehat R(h)
$$
用 (35) 控制括号，另两份平方和开方分别至多 $1$ 和 $1+\delta$。
积分替换误差至多 $\delta$。令 $\delta\downarrow0$ 后取实部，
[固定腿余弦平均](../../lean/SlabHeat3D/FixedLegDecay.lean) 的绝对值至多
$C_\nu(1+u)^{-7/6}$，与 $a$ 无关。

[半轴余弦变换](../../lean/SlabHeat3D/FixedLegWidth.lean) 乘 $e^{-\eta u}/\pi$ 积分，
得到第一腿的密度界。[换腿](../../lean/SlabHeat3D/ResonantLegCycle.lean) 将
$(a,b,c,d)$ 送到 $(c,d,b,a)$，保持自由 Haar 积，翻转相位符号，保持
[正宽测度](../../lean/SlabHeat3D/ResonanceDensity.lean)。因此四条边际相同。
[命题检查](../../lean/PhysicalStatementChecks.lean) 展开了原动量约束、相位和 Poisson 分母。

此处控制无权正测度。下节将界传给弱极限。恢复 (53) 的振幅时还需单腿逼近。

## R6 弱极限与临界点的秩

对应 [R6 (54) 前的测度核对](../rounds/ROUND6_FIRST_COLLISION.md#L127-L134)，
从“故任何弱极限”到“至少秩三”。继续使用上一节的 $\mu_\eta$、动量约束和归一 Haar。

**提取弱极限。** 取任一腿的全集即得总质量上界。自由波数空间紧，故质量有此上界的有限正测度构成弱紧集。
[resonance_weak_compact](../../lean/SlabHeat3D/WeakResonance.lean) 对每种从右趋零的方式给出一个更细的非平凡滤子，沿它原测度弱收敛。这里保留原质量。
四个投影均连续。对闭集用同一列连续函数从外逼近指示函数，先固定逼近取弱极限，再缩小邻域，由内正则性扩展到可测集。
因此[边际上界](../../lean/SlabHeat3D/WeakMarginalOrder.lean)中的 $K_\nu$ 对所有弱极限仍通用。

**排除退化腿。** 在波数 $k$ 的平移角坐标中，对原 $\Omega$ 两次取 Fréchet 导数。
[提升到实角](../../lean/SlabHeat3D/AngularDispersionHessian.lean)后是质量平方 $\nu^2$ 的 R4 色散，
由正性得到解析性，故 $D=\det\nabla^2\Omega$ 解析。
[原点计算](../../lean/SlabHeat3D/DispersionDetOrigin.lean)复用 [R4 混合导数](../../lean/SlabHeat3D/PhaseDifferential.lean)，得到
$D(0)=\nu^{-3}\ne0$。[角度代表元](../../lean/SlabHeat3D/DispersionDetMeasurable.lean)只用于可测性。
[解析零集证明](../../lean/SlabHeat3D/AnalyticWaveNull.lean)从原点逐个放开实角。每次截面的非零值保证零点孤立且可数，投到圆上仍为 Haar 零集。由 Fubini 得 $D\ne0$ 几乎处处。
[weak_regular_legs](../../lean/SlabHeat3D/WeakRegularLegs.lean) 遂对每个弱极限 $\rho$ 给出
$$
 \rho\{k:\exists i,\ D(k_i)=0\}=0 .
$$

**其余点的秩。** 将自由角增量记为 $a,b,c\in\mathbb R^3$，第四腿的增量是 $a+b-c$。
[两次求导](../../lean/SlabHeat3D/CollisionSecondDerivative.lean)保留这条线性约束。
在九维总 Hessian 中，[混合块](../../lean/SlabHeat3D/CollisionMixedBlock.lean)满足
$$
 H_{01}=\partial_a\partial_b\Phi=-\nabla^2\Omega(k_3).
$$
前三项的混合导数为零，第四项在相位中取负号。只要 $D(k_3)\ne0$，这个三阶子块就可逆。
[collision_rank_three](../../lean/SlabHeat3D/WeakCollisionRank.lean) 是逐点结论，适用于所有这样的临界点。
总矩阵由二阶导数对称性得到实对称，故每个弱极限几乎处处总秩至少为三。
[命题检查](../../lean/PhysicalStatementChecks.lean)展开了平移坐标、微分方向、第四腿和负号。

下一节使用这一秩下界构造局部坐标。

## R6 带参数 Morse 分裂

对应 [R6 (54) 前第二段](../rounds/ROUND6_FIRST_COLLISION.md#L129)，从选取三个非退化方向到临界集在 $y=0$。
设 $k$ 是原碰撞相位的临界点，第四腿色散 Hessian 可逆。记 $\Phi_k(u)$ 为在三个自由波数上加九维实角增量 $u$ 后的相位，第四腿始终服从原动量约束。
[collision_morse_splitting](../../lean/SlabHeat3D/CollisionMorseSplitting.lean) 给出原点附近互逆且解析的坐标 $T,U$，满足
$$
 T(0)=0,\quad U(0)=0,\qquad
 \Phi_k(T(z,y))=\sum_{i=0}^2 s_i y_i^2+c(z),\qquad s_i^2=1,
 \quad (z,y)\in\mathbb R^6\times\mathbb R^3 .
$$
在同一邻域，若 $D\Phi_k(T(z,y))=0$ 则 $y=0$。余项 $c$ 只依赖六个参数。对九维 Hessian 没有额外可逆性假设。

1. [选方向](../../lean/SlabHeat3D/CollisionEigenDirections.lean)。由上一节的实对称性和秩下界，取三个非零特征值对应的列，按原九个角方向合成向量。二阶导数在它们上面的矩阵是对角阵。[取补空间](../../lean/SlabHeat3D/CollisionParameterSpace.lean)得到[完整线性坐标](../../lean/SlabHeat3D/CollisionMorseFrame.lean) $E(z,y)$。
2. [求临界图](../../lean/SlabHeat3D/CollisionCriticalGraph.lean)。在 $E$ 坐标中保留 $z$，将 $y$ 换为三个方向导数。由对角元非零，[该映射的导数可逆](../../lean/SlabHeat3D/CollisionStationaryMap.lean)。取[局部逆](../../lean/SlabHeat3D/MorseLocalInverse.lean)在 $(z,0)$ 处的值，得到解析且局部唯一的驻点 $y=g(z)$。随后[平移](../../lean/SlabHeat3D/CenteredCollisionChart.lean)到 $E(z,g(z)+y)$。
3. [精确二次展开](../../lean/SlabHeat3D/CenteredCollisionForm.lean)。沿用 [R4 的平方根差公式](../../lean/SlabHeat3D/PlaneDifference.lean)，在移动基点对[每条腿](../../lean/SlabHeat3D/WaveQuadraticIncrement.lean)减去自己的切向线性项，分母在中心严格为正。[拉回原动量约束](../../lean/SlabHeat3D/LegFrameExpansion.lean)并[带号相加](../../lean/SlabHeat3D/FrameQuadraticExpansion.lean)后，线性项由临界图方程消去。余项为精确的 $y^\top B(z,y)y$，其中 $B$ 对称且在原点附近解析，中心矩阵为所选对角阵的一半。
4. [配方](../../lean/SlabHeat3D/MorseThreeSquares.lean)。先[分出第一平方](../../lean/SlabHeat3D/MorseSquareIdentity.lean)，再对余下两维使用 [R4 两平方恒等式](../../lean/SlabHeat3D/SignedSquares.lean)。三个主元在共同邻域保持非零。所得[三角坐标变换](../../lean/SlabHeat3D/MorseTriangular.lean)保持参数和零截面，导数在中心可逆。与临界图平移复合即得 $T,U$。由临界图的局部唯一性和零截面保持性，临界点必有三个平方坐标同时为零。

[物理命题检查](../../lean/PhysicalStatementChecks.lean)展开了原角平移、参数维数、双向逆、平方和与临界集包含关系，并用四腿零质量结论核对每个弱极限几乎处处的适用性。

单凭包含关系仍允许弱极限集中在零截面上。下节通过对正宽一致的 $Cr$ 邻域界排除这种可能。

## R6 临界质量排除

对应[撤宽的测度核对](../rounds/ROUND6_FIRST_COLLISION.md#L127-L134)。令
$\mu_\eta=\delta_\eta(\Phi)\,dk_0\,dk_1\,dk_2$，其中每个角用归一 Haar，第四腿由动量确定。
[weak_regular_collision](../../lean/SlabHeat3D/WeakRegularCollision.lean) 证明，对任意 $\nu>0$ 和沿 $\eta\to0^+$ 的任一有限测度弱极限 $\rho$，
\[
  \rho\{k:D_u\Phi(k+u)|_{u=0}=0\}=0.
\]
这里在九个实角增量上取微分。弱极限的存在性沿用此前的弱紧性结果。此处允许任意收敛子网，尚未用到唯一性。

1. [同号平面](../../lean/SlabHeat3D/CollisionPolarWidth.lean)。将原核与实线上的 Cauchy 密度核对，总质量为一。对同号 $s=\pm1$ 和任意平移 $b$，极坐标下令 $a=st^2+b$。在 $t>0$ 上单射，$t\le |da/dt|$，故径向积分至多一。角度积分给出与 $\eta,b$ 无关的界。
2. [三维积分](../../lean/SlabHeat3D/CollisionSquareWidth.lean)和[六参数积分](../../lean/SlabHeat3D/CollisionParameterWidth.lean)。选出两个同号平方，将剩余一项和 $c(z)$ 并入 $b$。只保留第三维的区间 $(-r,r)$ 就得到 $Cr$。Lean 使用积空间的最大范数，球包含原文的欧氏球。六参数在一个固定有界邻域内积分，常数不随 $r,\eta$ 变化。这也覆盖不定号情形。
3. [局部换元](../../lean/SlabHeat3D/CollisionChartJacobian.lean)和[角增量邻域](../../lean/SlabHeat3D/CollisionOffsetTube.lean)。在 Morse 逆映射有效的固定邻域内，体积变换的绝对行列式有界。为使用同一空间内的换元公式，先线性识别两种九维坐标，保留这一固定识别的 Haar 比例。对每个 $r>0$ 得到可测集 $A_r$，覆盖邻域内 $|y|<r$ 的部分，且对所有 $\eta>0$ 有
   \[
      \int_{A_r}\delta_\eta(\Phi(k+u))\,du\le C_k r.
   \]
4. [归一 Haar](../../lean/SlabHeat3D/CollisionAngleSection.lean)。以 $k$ 为中心，在每个角选 $(-\pi,\pi]$ 代表。归一因子 $1/(2\pi)\le1$，故九角代表映射 $R$ 推出的测度受实角体积控制。该比较只用于零质量上界。平移后的相位在原点的微分等于原相位在相应增量处的微分。
5. [光滑截断](../../lean/SlabHeat3D/CollisionSmoothCutoff.lean)和[弱极限](../../lean/SlabHeat3D/CollisionWeakCutoff.lean)。在角增量上取固定外截断，乘以三维平方坐标中半径为 $r$ 的截断。外支撑投影位于代表映射连续的区域，故拉回到环面后仍是连续测试。对每个固定 $r$，该测试在同一个较小邻域 $V_k$ 的临界点上等于一，取值在 $[0,1]$，非零处落在 $R^{-1}A_r$。先取弱极限，得到 $\rho(V_k\cap\mathrm{Crit}\,\Phi)\le C_k r$，再令 $r\downarrow0$。
6. [可数覆盖](../../lean/SlabHeat3D/WeakRegularCollision.lean)。第四腿 Hessian 非退化的临界点可由上述邻域可数覆盖。剩余集合由[已证的四条腿结论](../../lean/SlabHeat3D/WeakRegularLegs.lean)给出零质量。各点的邻域和常数可以不同。

[物理命题检查](../../lean/PhysicalStatementChecks.lean)展开核的归一化、任意符号与平移、局部界的量词次序，以及原三条自由波数上的临界集。下节在微分非零处识别正则共振面测度，再按原文以单腿 $L^1$ 逼近恢复 (53) 的有限乘积。

## R6 正则共振面与式 (54)

本轮完成[原文 (53) 到 (54)](../rounds/ROUND6_FIRST_COLLISION.md#L115-L134)的余下步骤。对 $\nu>0,\ell\ge0$ 和固定记录参数，代回[半轴时间积分](../../lean/SlabHeat3D/ResonanceTimeLimit.lean)后，[first_collision_local_form](../../lean/SlabHeat3D/FirstCollisionLocalForm.lean) 给出
\[
 \int_0^\infty du\int_0^1 dX\,\text{式 (53) 的收缩}
   =-\int_0^1 q_3(f_+(X,\cdot),f_-(X,\cdot))\,dX.
\]
左侧用已验证的余弦表示，保留先作位置平均再积时间的次序。右侧沿用 [R1 的预定形式](../rounds/ROUND1_CROSSING.md#L137-L146)和 [R6 对两槽的约定](../rounds/ROUND6_FIRST_COLLISION.md#L13-L22)。

### 正则面如何定义和识别

[IsRegularCoarea](../../lean/SlabHeat3D/RegularCoareaLaw.lean) 用两条性质刻画测度。临界集质量为零。在每张正则图中，对支撑紧含于图内、取值在 $[0,1]$ 的连续测试 $h$，有
\[
 (2\pi)^9\int h\,d\rho
 =\int_{\{z:(0,z)\text{ 在图内}\}}
   \frac{h(k+E x(0,z))}{|\partial_1\phi(x(0,z))|}\,dz.
\]
这里 $E$ 把选出的角和其余八角排入原九个角，$\phi(x)=\Phi(k+Ex)$，$x(a,z)$ 是 $(\phi(x),x_{2:9})$ 的局部逆。加法按角取模，第四腿始终为 $k_0+k_1-k_2$。

这就是正则 delta 的图坐标写法。对实际选出的坐标置换，若第一个角在零面上为 $t(z)$，则 $\partial_j t=-\partial_{z_j}\phi/\partial_1\phi$，故欧氏图面积因子为 $\sqrt{1+|\nabla t|^2}=|\nabla\phi|/|\partial_1\phi|$。因此 $dz/|\partial_1\phi|$ 对应 $dS/|\nabla\Phi|$。Lean 直接用图积分定义并证明唯一性，上述欧氏面积解释未另行形式化为对独立 Hausdorff 测度定义的等价定理。下游只调用图积分。

1. [归一化](../../lean/SlabHeat3D/CollisionAngularVolume.lean)。每个角的半开基本区间经平移投到圆上，实长度测度推为 $2\pi$ 倍概率 Haar。九个角相乘给出准确因子。
2. [选角](../../lean/SlabHeat3D/CollisionGraphAxes.lean)、[相位作坐标](../../lean/SlabHeat3D/CollisionPhaseGraph.lean)和[原环面图](../../lean/SlabHeat3D/RegularCollisionChart.lean)。正则点总能通过置换选出一个非零偏导。逆函数定理给局部逆，缩小到不跨基本区间边界的邻域。选角保持体积。
3. [逐纤维换元](../../lean/SlabHeat3D/CollisionGraphJacobian.lean)。固定其余八角，在实际图的截面上做一维换元，导数取绝对值。[测试函数除以该因子](../../lean/SlabHeat3D/CollisionGraphTest.lean)后移到相位坐标，在图外延为零，仍连续且紧支撑。[正宽积分等式](../../lean/SlabHeat3D/CollisionGraphIntegral.lean)同时保留归一化和 Jacobian。
4. [撤宽](../../lean/SlabHeat3D/CollisionPoissonSlice.lean)。代入 $a=\eta t$ 得到总质量一的标准 Cauchy 核。测试的统一界与支撑在其余八角上的紧投影提供可积支配，故极限只取 $a=0$。
5. [唯一性](../../lean/SlabHeat3D/RegularCoareaUnique.lean)。每张图内用连续截断和测度正则性确定限制测度。可数覆盖正则集，补集由上一节给零质量。结合弱紧性，[整族正宽测度弱收敛](../../lean/SlabHeat3D/RegularResonance.lean)到唯一满足图公式的有限测度。图公式本身不含展宽、微观电流或待定系数。

### 从连续测试恢复原振幅

[共同单腿上界](../../lean/SlabHeat3D/CollisionLegControl.lean)给出有限测度 $\sigma=K\,dk$，同时控制所有正宽及正则面测度的每条边际。掠射集合在 $\sigma$ 下为零。取其开邻域 $U$，使 $\sigma(U)$ 任意小。[单腿连续截断](../../lean/SlabHeat3D/CollisionLegApproximation.lean)在掠射附近为零，在 $U$ 外为一，值域在 $[0,1]$。四条腿各乘同一截断。对模长至多 $M$ 的原振幅，替换误差只在某腿进入 $U$ 时出现，积分误差至多 $8M\sigma(U)$。这实现了原文所需的单腿 $L^1$ 逼近及一致上界。

[两槽乘积](../../lean/SlabHeat3D/CollisionTestLimit.lean)在四腿均不掠射处连续，已有原模型界对位置和记录参数一致。[位置平均](../../lean/SlabHeat3D/CollisionAmplitudeLimit.lean)用总质量界支配，得到原振幅在正则面上的可积性和撤宽极限。[物理命题检查](../../lean/PhysicalStatementChecks.lean)展开了九角因子、图权重、动量约束、两个带号和、四个频率平方的分母及 $-9\pi/16$。复延拓按双线性配对，第二槽不取共轭。这里验证了实际端面输入的积分，不主张对任意不可积输入的双线性定理。

**尚缺的接合。** [R6 第五节](../rounds/ROUND6_FIRST_COLLISION.md#L137-L145)还要把固定参数的 (54) 接回 R5 (42) 的尺寸极限与同一记录时钟，恢复 (43)。本轮没有改变②至⑥。

## R6 第五节的尺寸极限

①在 [R5 (42)](../rounds/ROUND5_SIGNED_PAIR.md#L73-L87) 与 [R6 (43)](../rounds/ROUND6_FIRST_COLLISION.md#L13-L22) 之间推进到[第五节首句](../rounds/ROUND6_FIRST_COLLISION.md#L137-L139)的共同频率平均。[reference_clock_average](../../lean/SlabHeat3D/ReferenceClockAverage.lean) 直接以原 Hartree 板的中窗读数为左端。固定 $\nu,\alpha,\ell>0$ 和 $0<\delta\le B$。沿 $\epsilon_n\ge0$、$n\epsilon_n^2\to\ell$、最终 $n\le A M_n$ 的序列，记 $\tau=y/\alpha$，得到

$$
\lim_n\epsilon_n^2\mathcal W H_{H,P^H}
=-\ell\int_{\alpha\delta\ell}^{\alpha B\ell}y e^{-y}
  \int_{\mathbb R}\int_0^1
  q_3(f_+(X,\cdot;\lambda,\tau),f_-(X,\cdot;\lambda,\tau))
  \,dX\,d\mu_1(\lambda)\,dy .
$$

两槽共用同一个 $\lambda$，按 (54) 作复双线性延拓。Lean 的结论对每个正容差在整个充分大的尺寸尾部给出 $3\epsilon_n<\nu^4$ 和原式的误差界。辅助函数在 Hartree 根的条件不成立处取零，该约定不影响尾部原式。

1. [换元](../../lean/SlabHeat3D/ClockRescaling.lean)取 $z=\alpha\epsilon_n^2$ 和 $y=zt$。于是 $\lambda/t=\lambda\epsilon_n^2/\tau$。[原板收缩](../../lean/SlabHeat3D/ClockContraction.lean)联合可测，算子界与尺寸、记录参数无关。纵横比条件推出 $M_n\to\infty$，故可逐点代入此前的四因子极限。
2. 固定 $U$，依次在[短时间](../../lean/SlabHeat3D/ClockShortIntegral.lean)、[频率概率测度](../../lean/SlabHeat3D/ClockBandAverage.lean)和[移动的记录窗](../../lean/SlabHeat3D/ClockMovingBand.lean)下用支配收敛。两个极限端点组成零测集，端点重合也适用。[尺寸极限](../../lean/SlabHeat3D/ClockFixedWindow.lean)保留 $\epsilon_n^2(n+1)\to\ell$，两窗端点分别趋于 $\alpha\delta\ell,\alpha B\ell$。
3. [(42) 的误差上界](../../lean/SlabHeat3D/ClockWindowError.lean)在固定 $U$ 时趋于 $C U^{-1/6}$，其中 $U\log(2+n)/n$ 也趋零。[撤去截断](../../lean/SlabHeat3D/ClockRemoveShort.lean)用 (41) 控制位置平均后的时间积分，得到对正整数截断、频率和记录时间一致的支配界。令截断趋于无穷，(54) 给出上式内层负号和正则面形式。对给定容差先选足够大的固定截断，再取充分大的板，此时 $U\le\delta n$ 且总误差落入容差。

**与下游的距离。** [物理命题检查](../../lean/PhysicalStatementChecks.lean)展开了误差预算、两端点、长度因子和两个频率参数。[R12 (99)](../rounds/ROUND12_TRUE_QUADRATIC.md#L9-L28) 需要完整的 (43)。仍须按 R6 第五节后半段交换正则面积分和两份 (45) 撞击历史，用同一时钟恢复 $\vartheta h_0(x,\tau-r)$ 与 $h_0(x,r)$，并将 $\ell\,dX$ 换成 $dx$。本步固定 $\alpha$，②所需的移动参数和两端截断仍待证。

## R6 式 43 的两段撞击历史

①完成 [R6 (43)](../rounds/ROUND6_FIRST_COLLISION.md#L13-L22)。[reference_single_collision](../../lean/SlabHeat3D/ReferenceSingleCollision.lean) 在上一节相同的板序列、固定正 $\alpha$ 和中窗下给出

$$
\lim_n\epsilon_n^2\mathcal W H_{H,P^H}
=\int_{\alpha\delta\ell}^{\alpha B\ell}y e^{-y}\,\mathcal L_1(y/\alpha)\,dy,\qquad
\mathcal L_1(\tau)=-\frac1\tau\int_0^\tau dr\int_0^\ell dx\
q_3\bigl(\vartheta h_0(x,\tau-r),h_0(x,r)\bigr).
$$

### 从同一频率到两段时间

沿 [R6 第五节](../rounds/ROUND6_FIRST_COLLISION.md#L137-L145)，两个原子在同一个 $\lambda$ 下给出时长之和。[重叠公式](../../lean/SlabHeat3D/ImpactOverlap.lean)用此前的傅里叶反演，把帐篷核写成 $[0,\tau]$ 内区间 $[d',\tau-d]$ 的长度除以 $\tau$。两个不等号都含等号，空交和单点均给零。

[带号质量](../../lean/SlabHeat3D/RayHistoryRead.lean)按 [(45)](../rounds/ROUND6_FIRST_COLLISION.md#L33-L41) 取 $i=j-1$，保留 $\eta_j(1-R)R^i/2$。非掠射时各项绝对值的和为 $1/2$。[绝对收敛换序](../../lean/SlabHeat3D/ImpactExchange.lean)据此展开[完整的两份历史](../../lean/SlabHeat3D/RayOverlap.lean)，两个波矢可不同。掠射时按原文取零。[波矢环面上的公式](../../lean/SlabHeat3D/HistoryOverlap.lean)因此对每一对波矢成立。

### 识别零碰撞解

[零碰撞阶跃](../../lean/SlabHeat3D/FaceHistory.lean)采用 [R1 (11)](../rounds/ROUND1_CROSSING.md#L149-L161) 的反向特征线表示，在 $X=x/\ell$ 读出截至 $r$ 的全部入射值。逐项反演法向动量会互换前后历史，横向动量和 (46) 的能量反射率不变。

[首次撞壁递推](../../lean/SlabHeat3D/StepReflection.lean)验证了这个表示与原边界数据的关系。若首撞时刻 $D>r$，读数为零，尤其板内初值为零。否则读数等于 $\eta(1-R)/2$ 加上 $R$ 乘反射方向从该壁出发、剩余时间 $r-D$ 的读数。证明将首项从绝对收敛级数分离，逐项核对之后每一撞的面号、时间平移和权重。这里按特征线定义 $h_0$，未另证抽象输运半群的一般存在唯一性。

### 代回正则面和原板

[联合可测性](../../lean/SlabHeat3D/HistoryMeasurable.lean)由非掠射部分和的逐点极限得到，允许阶跃跳变。[正则面被积函数](../../lean/SlabHeat3D/HistoryKernel.lean)由紧波矢空间和正 pinning 得到统一界。[两槽展开](../../lean/SlabHeat3D/HistoryKernelOverlap.lean)保留所有四腿交叉项和原分母。[换序](../../lean/SlabHeat3D/HistoryFubini.lean)分别用于概率时钟和有限时间区间，在同一个有限正则面测度、位置区间和两槽振幅上交换积分。沿用 (54) 已验证的图坐标正则面定义。

[时间卷积](../../lean/SlabHeat3D/HistoryCollision.lean)把 $\ell\,dX$ 换成 $dx$，保留 $-1/\tau$、前向槽的 $\tau-r$ 和反向槽的 $r$。[位置与时间积分](../../lean/SlabHeat3D/CollisionStepIntegral.lean)均可积，$\mathcal L_1$ 对正时间有界且可测，故外层中窗也可积。[物理命题检查](../../lean/PhysicalStatementChecks.lean)展开原板、法向反演、积分端点与归一化，并核对入射规则。

**实际使用范围。** [R12 (99)](../rounds/ROUND12_TRUE_QUADRATIC.md#L22-L28) 现在可直接调用 (43)。本次只识别双力谐项。真实传播差、其余阶及 DC 仍在后续原式中。下一步按 [R13 (113)](../rounds/ROUND13_WEAK_TRANSPORT.md#L52-L58) 识别有限平移测试在终点极化包上的读数，供 (119) 使用。②至⑥未变。

## R13 式 (113) 的固定平移比较

本轮只推进①。按 [R13 §2](../rounds/ROUND13_WEAK_TRANSPORT.md#L52-L58) 最后一句，先对起点包积分 $a$，再应用 [R6 (51)](../rounds/ROUND6_FIRST_COLLISION.md#L93-L101) 的帧比较。输入是 [R12 (106) 前](../rounds/ROUND12_TRUE_QUADRATIC.md#L106-L114)替换得到的固定有限平移 $H$，符号为 $h$（取镜像奇部）。另取固定三角多项式 $P$ 比较输出。这两次逼近的作用不同。

1. [移动中心](../../lean/SlabHeat3D/MovingCentreFrame.lean)取距真实中心不足一格的内点行，仅对包络估计平移误差，保留载波的完整相位。[终点作用](../../lean/SlabHeat3D/PhysicalEndpointRead.lean)使用 (47)–(49) 的实际横模、镜像包络、反射复振幅和 $(-1)^j k_1$。两支分别在终点读取标量，剩余向量的范数趋零。
2. [伴随返回](../../lean/SlabHeat3D/EndpointReturnRead.lean)由收缩和 (49) 回到同一起点包，得到能量权重 $R^j$，无需除以反射振幅。[段号](../../lean/SlabHeat3D/EndpointLeg.lean)在撞壁时取出射段。每条非掠射内点射线的撞壁时刻至多可数，足以在时间积分中去掉。掠射与端点起始帧在帧积分中排除。
3. 对 [R13 (111)](../rounds/ROUND13_WEAK_TRANSPORT.md#L24-L29)，[逐项换元](../../lean/SlabHeat3D/BulkPacketIntegral.lean)令 $t=na$，消去 $1/n$ 并把频率 $\eta/n$ 化成相位 $e^{i\eta a}$。位置为 $X=x/\ell$，对应射线经过物理动理学时间 $\ell a$。[先积分向量误差](../../lean/SlabHeat3D/EndpointTimeRead.lean)，由固定 $H$ 的作用界支配。[负支](../../lean/SlabHeat3D/EndpointBranches.lean)反转三维波数，保持位置和 Fourier 相位。
4. [帧比较](../../lean/SlabHeat3D/BulkFrameComparison.lean)对整个矩阵使用统一支配，再按帧积分。[reflected_translation_hs](../../lean/SlabHeat3D/ReflectedTranslationHS.lean)在 $\nu>0$、$\epsilon_n\ge0$、$3\epsilon_n<\nu^4$、$n\epsilon_n^2\to\ell$、$M_n\to\infty$ 下，对固定 $B\ge0,\eta,H,P$ 证明右端可积且
   $$
   V_n^{-1}\|F_{H,n}(\eta/n)-Q_n(P)\|_{\rm HS}^2
   \longrightarrow \int\sum_{i,j}\left|[\mathrm{branchMatrix}(f_h)]_{ij}-P_{ij}\right|^2\,dX\,dk,
   \qquad f_h=\int_0^B e^{i\eta a}V_0(\ell a)h\,da .
   $$
   此处 $F_{H,n}$ 指 (111) 换入 $H$ 后的 Hessian，$Q_n(P)$ 指比较矩阵 slabQuantize。矩阵误差含两个极化方向及交叉项。

常数可依赖固定 $H,P$。已有[输入替换](../../lean/SlabHeat3D/PhysicalPacketReplacement.lean)处理原板矩阵一侧。还需在同一逼近列上控制反射符号，撤去输入逼近，按 (51) 用具有统一上界的 Fejér 多项式取得任意小的比较误差，并将充分大板上的结论与原测试矩阵界接合，供 [R13 (119)](../rounds/ROUND13_WEAK_TRANSPORT.md#L151-L164) 使用。完整 (113) 和①均未闭合。

## R13 式 (113) 撤去输入逼近

① 本轮把 [R13 (111)](../rounds/ROUND13_WEAK_TRANSPORT.md#L15-L29) 中的原 $\mathcal Q_n(g)$ 接回 [(113)](../rounds/ROUND13_WEAK_TRANSPORT.md#L52-L58)。[packet_bulk_input](../../lean/SlabHeat3D/PacketDensityInput.lean) 已把原谐半群积分识别为同一 Hessian 的 Wick 二次式。以下 $g$ 表示纸面的测试，Lean 中名为 $f$，代码参数 $g$ 是归一化帧包络。镜像奇、横向各反射偶的光滑测试满足这里用到的连续性和镜像奇性。保留 $X=x/\ell$、$T=Bn$、$\xi=\eta/n$ 与 $V_n=(n+1)M_n^2$。

**撤去输入。** 按 [R12 (106) 前](../rounds/ROUND12_TRUE_QUADRATIC.md#L106-L114) 和 [R6 (51)](../rounds/ROUND6_FIRST_COLLISION.md#L93-L101)，[取同一列](../../lean/SlabHeat3D/StripInput.lean)有统一界的三角逼近 $T_r$。位置在板内取 Fejér 极限，允许周期接缝跳跃。板外延拓只用来给积分选有界代表。证明同时给出 $T_r\to g$ 在 $L^2(dX\,dk)$ 中成立，以及镜像奇部在每个板内点收敛到 $g$。

- [原板矩阵](../../lean/SlabHeat3D/BulkInputComparison.lean)用两腿收缩。固定 $r$ 时，归一化距离有收敛的上界列，极限为 $B\sqrt2\|g-T_r\|_2$。同一个比较矩阵的两次三角不等式控制上下两侧。
- [反射读数](../../lean/SlabHeat3D/EndpointInput.lean)在每条非掠射射线上略去零测撞壁时刻，$R^j\le1$ 给出与 $r$ 无关的时间支配。[帧误差](../../lean/SlabHeat3D/ReflectedEnergyLimit.lean)保留全部矩阵元，用两支投影的能量恒等式再取极限。
- 因而对每个固定比较多项式 $P$，[smooth_bulk_hs](../../lean/SlabHeat3D/SmoothBulkHS.lean) 给出
  $$
  \lim_n V_n^{-1}\|F_{g,n}(\eta/n)-\operatorname{Op}_n(P)\|_{\rm HS}^2
    =\int\sum_{i,j}|L_g(X,k)_{ij}-P(X,k)_{ij}|^2\,dX\,dk .
  $$
  这里 $F_{g,n}$ 表示 (111) 的 Hessian。$L_g$ 的正支是沿正向反射射线走到时间 $\ell a$ 后读取 $g$、乘 $R^j$、再以 $e^{i\eta a}$ 在 $(0,B]$ 上积分的结果。负支反转全部波数。

**撤去输出比较。** [固定段连续性](../../lean/SlabHeat3D/EndpointContinuity.lean)来自起点附近第一面不变且段内距离严格在 $(0,1)$。除去撞壁时刻并对时间作支配收敛，得到[非掠射内点的连续性](../../lean/SlabHeat3D/BulkRegularity.lean)。只在构造 [Fejér 多项式](../../lean/SlabHeat3D/BulkFejer.lean) 时将零测例外和板外值设为零。由此取得有统一上界的 $P_j$，其两支整块矩阵平方误差趋零。[smooth_bulk_approximation](../../lean/SlabHeat3D/SmoothBulkApproximation.lean) 证明
$$
 \lim_j\limsup_n V_n^{-1/2}
 \|F_{g,n}(\eta/n)-\operatorname{Op}_n(P_j)\|_{\rm HS}=0 .
$$
每个固定 $j$ 的内层极限实际存在。[算子界](../../lean/SlabHeat3D/SmoothBulkBounds.lean)对原测试使用帧量化界与传播收缩，对同一列 $P_j$ 使用 (51) 后的滑动区间估计。

**原序列与使用边界。** [smooth_bulk_tail](../../lean/SlabHeat3D/SmoothBulkTail.lean) 由 $n\epsilon_n^2\to\ell$ 和最终 $n\le L M_n$ 回到原序列，允许有限前缀不满足 Hartree 小量条件。对给定 $g,B$，实际矩阵、比较符号和充分大板上的量化矩阵有与 $\eta,j$ 无关的共同上界。比较矩阵的尺寸门槛可依赖固定 $\eta,j$。误差趋零按固定 $\eta$ 和原极限次序证明，未交换极限。

这支付 [(115)](../rounds/ROUND13_WEAK_TRANSPORT.md#L86-L102) 调用的 (113) 强矩阵输入。$V_0$ 此处取纸面指定的正向射线公式。后续在输运空间移动配对时还须证明 $V_0=U_0^*$，并核对空间与归一化。[(113) 后的谐源项](../rounds/ROUND13_WEAK_TRANSPORT.md#L60-L65)、(114)–(119) 及真实返回均未因此闭合。

## R13 谐源的频率积分

**①的变化。** [R13 第二节末](../rounds/ROUND13_WEAK_TRANSPORT.md#L60-L65)在 [(116)](../rounds/ROUND13_WEAK_TRANSPORT.md#L104-L123) 中给出 $h_0$。本轮从移槽后的频率二次迹开始。记 $H_n(g)$ 为 [R12 第五节](../rounds/ROUND12_TRUE_QUADRATIC.md#L102-L114) 的原帧测试矩阵，$\Theta$ 保留位置并翻转动量，$V=(n+1)M^2$。对每个固定 $\eta$ 已证

$$
 T_n(\eta)=\frac1{2V}\sum_{ij}(\Theta L_n(\eta/n)\Theta)_{ij}H_n(g)_{ij}
 \longrightarrow \int g(X,k) f_-(\eta;X,k)\,dX\,dk .
$$

1. [R6 (44)](../rounds/ROUND6_FIRST_COLLISION.md#L27-L34) 的两面耗散界给出[停时换频估计](../../lean/SlabHeat3D/StoppedFrequency.lean)。作用在 $v$ 上的差至多为 $b|\xi-\zeta|\|v\|+\|S(b)v\|$。取 $\xi=\eta/n,\ \zeta=\eta\epsilon_n^2/\ell$。在固定非掠射的射线上，取 $b=nT$ 落在第 $J$ 次和下一次撞击之间。先令尺寸增长，第一项趋零，第二项趋于 $R^{J/2}$。再令 $J$ 增长。这给出[原频率的 (50)](../../lean/SlabHeat3D/SourceFrequency.lean)，保留 $e^{i\eta d_j/\ell}$。
2. 按 [R6 (50)–(51)](../rounds/ROUND6_FIRST_COLLISION.md#L86-L101) 先固定矩阵三角多项式。[整板归一化误差](../../lean/SlabHeat3D/SourceFaceFrame.lean)和[原测试帧中的多项式误差](../../lean/SlabHeat3D/SourcePolynomialError.lean)有同一符号能量极限。再用同一列 Fejér 逼近，得到[原帧上的两支均方误差趋零](../../lean/SlabHeat3D/SourceFrameLimit.lean)。这一步允许传播证明中的辅助包络与定义测试的包络不同。
3. [整板镜像](../../lean/SlabHeat3D/SourceMirror.lean)交换两面。[逐板迹公式](../../lean/SlabHeat3D/SourceTraceFrame.lean)利用对称性和镜像奇性保留原配对。动量反演交换极化，双线性配对中的相位保持原号。对全部波数取负，两个分支积分相等，恰好抵消 Wick 因子 $1/2$。由帧误差与单元平均收敛得[逐频率极限](../../lean/SlabHeat3D/SourceTraceLimit.lean)，且 $|T_n|\le\|g\|_\infty/2$，可对可积的 $\beta$ [作支配收敛](../../lean/SlabHeat3D/SourceFrequencyIntegral.lean)。
4. [逐次撞击的带号质量](../../lean/SlabHeat3D/SourceHitIntegral.lean)在非掠射射线上绝对和为 $1/2$，允许交换求和与积分。对 $a\ge0$，若 $\int\beta(\eta)e^{i\eta a}\,d\eta=\int_0^{\ell B}\psi(b)\mathbf1_{\ell a\le b}\,db$，则对 $a=d_j/\ell$ 代入，得到[累积配对](../../lean/SlabHeat3D/SourceCumulative.lean)。[原板序列上的结论](../../lean/SlabHeat3D/SourceCumulativeTail.lean)为

$$
 \int\beta(\eta)T_n(\eta)\,d\eta\ \longrightarrow\
 \int_0^{\ell B}\psi(b)\int g(X,k)h_0(\ell X,b,k)\,dX\,dk\,db .
$$

这里 $dX\,dk$ 用帧概率测度表示，$h_0$ 用原反向零碰撞历史表示。尺寸条件只用 $n\epsilon_n^2\to\ell>0$ 和最终 $n\le L M_n$，覆盖原允许序列。辅助序列对有限前缀作补值，结论回到原板。

**仍缺的接合。** [原文的权](../rounds/ROUND13_WEAK_TRANSPORT.md#L29-L37)要对每个指定的 $\psi$ 构造并证明上述恒等式。还须按 [(112) 后的原文](../rounds/ROUND13_WEAK_TRANSPORT.md#L47-L65)核对源只读动量二阶导数、在谐态下移槽和逐板交换时间与频率积分，才能把左端写成原微观时间配对。右端还须接到 $\mathscr X$ 上的原配对。故本轮未完成整条谐源公式或 (116)。

## R13 谐源极限与真实时间配对

**①本轮消去的前提。** [R13 第二节末](../rounds/ROUND13_WEAK_TRANSPORT.md#L60-L65)的谐源极限已从原始微观两槽证到原 $dX\,dk$ 配对。上节保留的权、移槽和积分识别均已接上。再用 [R12 (106)](../rounds/ROUND12_TRUE_QUADRATIC.md#L110-L116) 处理真实项，得到一般测试的 [(112) 左端](../../lean/SlabHeat3D/WeakSourceLeft.lean)

$$
 \int_0^\infty k_\psi(t/n)[(P_t-P_t^H)\mathcal Q_n(g),\sigma]\,dt
 =\int_0^{\ell B}\psi(b)(g,h_n(b)-h_0(b))_X\,db+o(1).
$$

**时间测试。** 按 [R13 对权的定义](../rounds/ROUND13_WEAK_TRANSPORT.md#L29-L37)，将 $\psi$ 视为零延伸，光滑且闭支集落在 $(0,\ell B)$。[尾积分](../../lean/SlabHeat3D/SourceTimeTest.lean)在零附近为常数，超过 $B$ 为零。在负半轴光滑截断，得紧支撑延伸 $k$。[角频率换元](../../lean/SlabHeat3D/AngularSchwartz.lean)给
$\beta_\psi(\eta)=(2\pi)^{-1}\widehat k(\eta/(2\pi))$。
[反演](../../lean/SlabHeat3D/SourceWeight.lean)给出原文正号相位，对全部非负时间使用同一个 Schwartz 密度。测试撞击累积时用 $\mathbf1_{\ell a\le b}$，单点只在 Lebesgue 时间积分中略去。

**逐板谐项。** 按 [R8 的双线性约定](../rounds/ROUND8_TRUE_RETURN.md#L82)取 $V^{-1}\langle f,\Theta g\rangle_\mu$，$V=(n+1)M^2$。$\Theta\sigma=\sigma$。在真实 Gibbs 动量中[分部两次](../../lean/SlabHeat3D/SourceMomentum.lean)，[源只读二次式的带号动量对角元](../../lean/SlabHeat3D/SourceGibbsRead.lean)。这解释了原文允许在谐态移槽的原因。对同一谐 Wick 二次式，用已证的谐传播和 [R6 (44)](../rounds/ROUND6_FIRST_COLLISION.md#L27-L34) 前的 $S^*=\Theta S\Theta$ [逐矩阵元移槽](../../lean/SlabHeat3D/SourceSlotMove.lean)，两条端面腿的动量符号相消。所得[时间二次迹](../../lean/SlabHeat3D/SourceHarmonicRead.lean)仍有两面异号、动量反演及 Wick 因子 $1/2$。这一步没有替换真实传播或整板密度。

[逐板绝对可积性](../../lean/SlabHeat3D/SourceTraceIntegral.lean)来自 (44) 的端面时间积分。[交换时间与频率积分](../../lean/SlabHeat3D/SourceTimeIntegral.lean)后恰得上节的 $\int\beta_\psi(\eta)T_n(\eta)\,d\eta$。尺寸换限使用上节独立的统一频率界。[帧测度推前](../../lean/SlabHeat3D/SourceSpacePair.lean)将右端配对写为
$\int_0^1dX\int dk\,g(X,k)h_0(\ell X,b,k)$，其中 $dk$ 是三维归一 Haar 测度。$h_0$ 为[沿反向射线累积的零碰撞解](../../lean/SlabHeat3D/StepReflection.lean)。[harmonic_source_tail](../../lean/SlabHeat3D/HarmonicSourceTail.lean)由此给出原板序列上的谐源公式，含两端时间可积性。对原光滑测试只用到连续性。此处直接计算标量配对，后续在闭包空间 $\mathscr X$ 上移动输运算子仍需伴随识别。

**逐板真实项。** [真实详细平衡](../../lean/SlabHeat3D/SourceTrueRead.lean)将原 Gibbs 准备路径上的 $\sigma(Z_0)\mathcal Q_n(g)(Z_t)$ 配对移到 $P_t\sigma$ 和反演后的原测试。[两次时间积分](../../lean/SlabHeat3D/SourceTestClock.lean)的区域为 $0<b\le\ell B,\ 0<t\le nb/\ell$。由[原有限时源积分](../../lean/SlabHeat3D/SourceResponseTest.lean)得到 (106) 在测试 $g$ 上的值。这里用零频率表示有限时积分，未取 DC 极限。真实项逐板精确，合并后的小量全部来自谐源极限，无须假定 $h_n$ 收敛。

**使用边界。** 该式支付 [(116)](../rounds/ROUND13_WEAK_TRANSPORT.md#L104-L124) 的左端识别。还须按 [(112)](../rounds/ROUND13_WEAK_TRANSPORT.md#L38-L50) 展开右端，保留真实返回，验证 (114)、(115)、输运伴随及其余接合。端面输入有独立的时间权和归一化。②至⑥未变。

## R13 两次时域展开

①推进到 [R13 (112) 前的两次 Duhamel 展开](../rounds/ROUND13_WEAK_TRANSPORT.md#L38-L50)。记 $H_s=P_s^H$，在 [R8 的双线性约定](../rounds/ROUND8_TRUE_RETURN.md#L82)下令
$p(f,v)=V^{-1}\int(P_v\sigma)(x) f(\Theta x)\,d\mu(x)$，其中 $V=(n+1)M^2$，$\mu$ 为真实 Gibbs 律。由真实详细平衡，$p(Q,t)=[P_t Q,\sigma]$。

[physical_source_duhamel](../../lean/SlabHeat3D/PhysicalSourceDuhamel.lean) 对端面 $Q=\sigma$ 和一般 $Q=\mathcal Q_n(g)$ 给出逐板恒等式
$$
[P_t Q,\sigma]-[H_t Q,\sigma]
=\epsilon\int_0^t p(H_{t-s}B H_s Q,0)\,ds
+\epsilon^2\int_0^t\!\int_0^{t-s}
 p(B H_u B H_s Q,t-s-u)\,du\,ds .
$$
Lean 的 truePair 尚未除以体积，故在两项之和外统一除一次。零剩余时间处用真实 Gibbs 的动量反演把配对写回 harmonicSourcePair。末槽没有复共轭，也没有换成谐源。

1. 为在第一次力作用后仍能对整个多项式展开，按标号 Wick 积直接核对生成元。[标记乘积](../../lean/SlabHeat3D/HarmonicCreation.lean)与[插入公式](../../lean/SlabHeat3D/WickInsertion.lean)保留重复坐标的每次出现。[浴的二阶项](../../lean/SlabHeat3D/WickBathTrace.lean)抵消摩擦迹，反对称块与对称 Hessian 收缩为零。[漂移分解](../../lean/SlabHeat3D/WickDriftSplit.lean)和[逐槽作用](../../lean/SlabHeat3D/WickLegAction.lean)给出[真实生成元](../../lean/SlabHeat3D/TrueWickAction.lean)等于谐作用加 $\epsilon B$，其中 $B$ 的力是 $3C_i q_i-q_i^3$。
2. 在 $0<s<t$ 对 $p(H_s f,t-s)$ 求导。[交换一个标号与求和坐标](../../lean/SlabHeat3D/WickTranspose.lean)使[两处谐作用恰好相消](../../lean/SlabHeat3D/WickClockDerivative.lean)，得到 $-\epsilon p(BH_s f,t-s)$。[有限和线性](../../lean/SlabHeat3D/PolynomialRead.lean)、[Wick 张成](../../lean/SlabHeat3D/WickReadClock.lean)及[闭区间连续性](../../lean/SlabHeat3D/HarmonicReadContinuity.lean)允许对完整多项式使用[微积分基本定理](../../lean/SlabHeat3D/SourceClockDerivative.lean)。
3. [第二次展开](../../lean/SlabHeat3D/DoubleSourceClock.lean)在剩余时间 $t-s$ 对整个 $BH_sQ$ 应用同一等式。它落在次数至多增加二的空间中，未删去低阶项。先积分连续配对之差，等式包括 $\epsilon=0$。

**仍缺的接合。** 按 [(110)–(112)](../rounds/ROUND13_WEAK_TRANSPORT.md#L15-L50) 乘时间权，令 $v=t-s-u$，证明交换积分合法并用反演消去合成时间超出支撑的部分。一般测试的 $F_g$ 含 $1/n$，外因子为 $n$。端面 $F_\partial$ 延至正半轴，外因子为 $1$。两者均须识别真实 $S_\eta$ 和 $D_F$。这一步及后续返回估计仍待机器验证，供 [(116)](../rounds/ROUND13_WEAK_TRANSPORT.md#L104-L124) 与净热匹配使用。

## R13 频率配对

①按 [R13 (110)–(112)](../rounds/ROUND13_WEAK_TRANSPORT.md#L15-L50) 将上节的逐时恒等式乘 $k(t/n)$ 后积分。取 $T=Bn,\ \xi=\eta/n$。记
$$
J_n(F,\eta)=\epsilon\int_0^T e^{i\xi u}[P_u^H BF,\sigma]\,du
+\epsilon^2[D_F,S_\eta],\qquad
D_F=\int_0^T e^{i\xi u} B P_u^H BF\,du .
$$
[sourceFrequencyReturn](../../lean/SlabHeat3D/PhysicalSourceFrequency.lean) 使用这个完整表达式，末槽为原真实源 $S_\eta=\int_0^T e^{i\xi v}P_v\sigma\,dv$。配对按 R8 除一次 $V=(n+1)M^2$，保留动量反演和复双线性。

**一般测试已证。** [packet_source_frequency](../../lean/SlabHeat3D/PacketSourceFrequency.lean) 将 (112) 左端精确化为 $n\int\beta_\psi(\eta)J_n(F_g,\eta)\,d\eta$，其中 $F_g$ 含 $1/n$。[weak_source_frequency_tail](../../lean/SlabHeat3D/WeakSourceFrequency.lean) 先为原 $\psi$ 选取与板尺寸无关的 Schwartz 密度，再在原序列上证明
$$
 n\int\beta_\psi(\eta)J_n(F_g,\eta)\,d\eta
 =\int_0^{\ell B}\psi(b)(g,h_n(b)-h_0(b))_{\mathscr X}\,db+o(1).
$$
右边使用上节已经识别的原时间测试。要得到 [(116)](../rounds/ROUND13_WEAK_TRANSPORT.md#L104-L124)，还须证明 (114) 消去一次项、(115) 识别低阶返回，并将输运项接回 $\mathcal K h_n$。

**端面仍依赖 (88)。** [faceRecordClock](../../lean/SlabHeat3D/FaceRecordClock.lean) 在正轴等于原帐篷权积分，已证连续和 $a\ge B$ 时为零。[face_source_frequency](../../lean/SlabHeat3D/FaceSourceFrequency.lean) 对任一可积且在非负轴反演到该权的 $b_n$，证明 (112) 左端等于 $\int b_n(\eta)J_n(F_\partial,\eta)\,d\eta$。半轴和外因子 $1$ 均已落实。还须按 [R11 (88)](../rounds/ROUND11_TWO_TIMES.md#L16-L26) 构造原密度并证明一致三次衰减。另须按 [R1](../rounds/ROUND1_CROSSING.md#L34-L40) 核对左端乘 $N$ 等于 $L_{\rm mid}$，供 (117) 使用。

**换元与交换积分的证明。**

1. [两时换元](../../lean/SlabHeat3D/SourceTimeShear.lean)后再次应用同一公式处理[三时单纯形](../../lean/SlabHeat3D/SourceTimeSimplex.lean)。权只看 $s+u$ 或 $s+u+v$。[延伸积分区间](../../lean/SlabHeat3D/SourceTimeBoxes.lean)时，超出 $T$ 的合成时间由该权消去。[原板代入](../../lean/SlabHeat3D/PhysicalTimeBoxes.lean)使用[非负时钟上的连续性](../../lean/SlabHeat3D/SourceReturnClocks.lean)。证明中用 $\max(u,0)$ 给出连续延伸，在实际积分域上等于 $u$。
2. [傅里叶反演](../../lean/SlabHeat3D/SourceFourierMeasure.lean)与[交换首个时间](../../lean/SlabHeat3D/SourceBoxFourier.lean)用逐板绝对可积性。[二次系数的有限和](../../lean/SlabHeat3D/QuadraticBoxRead.lean)将所需乘积测度界归结为首个时间上各系数的可积性及其余紧窗上的连续性。端面依赖已证的正半轴系数可积性。没有在单个频率上删去合成时间超过 $T$ 的部分。
3. [Wick 系数积分](../../lean/SlabHeat3D/WickTimeAverage.lean)与[全多项式上的时间积分](../../lean/SlabHeat3D/HarmonicTimeAverage.lean)保留第二次力作用后的所有次数。[原源配对](../../lean/SlabHeat3D/SourceFrequencyBrackets.lean)先把 $v$ 积入 $S_\eta$，再把 $u$ 积入 $D_F$。[合并两项](../../lean/SlabHeat3D/SourceFrequencySum.lean)时保留加权频率可积性。这里的逐板界尚不足以直接取尺寸极限。

## R11 端面密度与中窗损失

①已消去上节端面分支保留的 [R11 (88)](../rounds/ROUND11_TWO_TIMES.md#L16-L26) 前提。取 $0<\delta\le B$，$a=zn$，$z=\alpha\epsilon^2$。在零附近照原斜率延伸，以固定的光滑函数 $\chi(x)=\mathrm{smoothTransition}(x+2)$ 截断负轴。它在 $x\le-2$ 为零，在 $x\ge-1$ 为一。令
$$
 K_n(x)=\chi(x)\int_\delta^B a^2 e^{-ah}(h-x)_+\,dh,\qquad
 b_n(\eta)=\frac1{2\pi}\int_{\mathbb R} e^{-i\eta x}K_n(x)\,dx .
$$
当 $x<\delta$ 时，积分内的正部就是 $h-x$，故这给出原文的仿射延伸。[截断](../../lean/SlabHeat3D/FaceExtension.lean)保留全部非负时间的原权。[角频率系数](../../lean/SlabHeat3D/FaceAngularDensity.lean)将以周为单位的傅里叶变换在 $\eta/(2\pi)$ 处取值，再除以 $2\pi$。

**三阶分布导数的估计。** Lean 直接验证该导数作用于傅里叶相位时的分部积分恒等式。写 $r_h(x)=\chi(x)(h-x)$，$p=-i\eta$，$w(h)=a^2e^{-ah}$。[交换有限窗积分](../../lean/SlabHeat3D/FaceClockTransform.lean)后，在 $[-3,h]$ 上[分部三次](../../lean/SlabHeat3D/FaceRampParts.lean)。左端的函数值和前两阶导数都为零，右端分别为 $0,-1,0$，见[截断斜坡](../../lean/SlabHeat3D/FaceRamp.lean)。再对 $h$ 分部一次，得到[原三阶项](../../lean/SlabHeat3D/FaceThirdDerivative.lean)
$$
 p^3\,2\pi b_n(\eta)
 =e^{pB}w(B)-e^{p\delta}w(\delta)
 -\int_\delta^B e^{ph}w'(h)\,dh
 -\int_\delta^B w(h)\int_{-3}^h e^{px}r_h'''(x)\,dx\,dh .
$$
这里显式保留正轴两个端点。最后一项来自负轴截断。[紧窗导数界](../../lean/SlabHeat3D/FaceRampBound.lean)与[两端和窗内变差界](../../lean/SlabHeat3D/FaceThirdBound.lean)只依赖固定窗和 $a$ 的上界。低频直接估计原积分，包含 $\eta=0$。沿 $n\epsilon_n^2\to\ell$，上界可在选择 $n,\eta$ 之前固定。[face_density_sequence](../../lean/SlabHeat3D/FaceAngularInversion.lean) 给出同一密度的绝对可积性、$\lvert b_n(\eta)\rvert\le C/(1+|\eta|)^3$ 和非负轴反演。此处只形式化原文实际使用的变差估计及其傅里叶后果。

**接回原中窗。** 按 [R13 (112) 后的识别](../rounds/ROUND13_WEAK_TRANSPORT.md#L38-L50)，[两次动量分部](../../lean/SlabHeat3D/FaceHarmonicMoment.lean)表明谐与真实 Gibbs 初态对二次式给出[同一个带号源读数](../../lean/SlabHeat3D/FaceLawRead.lean)。[面积换算](../../lean/SlabHeat3D/FaceCorrelationGap.lean)给出 $C(t)-C_H(t)=N[(P_t-P_t^H)\sigma,\sigma]$，其中 $V=NM^2$、$N=n+1$。再[还原原记录窗](../../lean/SlabHeat3D/FaceMiddleClock.lean)的 $y=zt$ 与端点 $z\delta n,zBn$。[face_middle_frequency](../../lean/SlabHeat3D/FaceMiddleFrequency.lean) 因而给出
$$
 L_{\rm mid}=\mathcal W(C-C_H)
 =N\int b_n(\eta)J_n(F_\partial,\eta)\,d\eta ,
$$
并证明右侧绝对可积。这里使用 [R1](../rounds/ROUND1_CROSSING.md#L34-L40) 给出的相关函数形式，$F_\partial$ 仍积到正无穷，$J_n$ 为上节完整表达式。此步没有另证谐热记录方差表示或无限时 DC。

**剩余。** 仍需按 [R13 (114)](../rounds/ROUND13_WEAK_TRANSPORT.md#L66-L83) 消去一次力项，再按 (115) 识别二次投影，才能推进 (116)、(117)。

## R13 一次力的频率界与端面耗散

[R13 第三节](../rounds/ROUND13_WEAK_TRANSPORT.md#L66-L83) 在 (112) 中要消去一次力。以下三步已在 Lean 中验证，尚缺把真实配对放到同一个上界之下的逐时估计。

**两个输入的对角收缩。** [物理动量行](../../lean/SlabHeat3D/ForceDiagonalRead.lean)把 $d_{Fi}=\mu_H[q_i\partial_{p_i}F]$ 识别为原能量 Hessian 在动量单位行和物理位置行上的双线性收缩。半系数由两条对称腿抵消。[逐点界](../../lean/SlabHeat3D/ForceDiagonal.lean)使用 (44) 和 (113) 已有的矩阵算子界。

令 $\xi=\eta/n$。端面按 [R8 (68) 后](../rounds/ROUND8_TRUE_RETURN.md#L72-L78) 用 $x_i(0)=0$、原函数的半轴绝对积分界和 $x_i'=-2d_i$。[半轴分部](../../lean/SlabHeat3D/ForceFaceFrequency.lean)中原函数乘相位后自身及其导数可积，因此无穷远项消失，得到 $|d_{Fi}|\le C\min(1,|\eta|/n)$，包括零频。

一般测试中，[原谐 Wick 位置平方](../../lean/SlabHeat3D/ForcePositionRead.lean)的配对是传播矩阵在两条位置行上的收缩。[反演导数](../../lean/SlabHeat3D/ForceBulkDrift.lean)将其中每一条换成负动量行。[时间分部](../../lean/SlabHeat3D/ForceClockParts.lean)在[原有限窗](../../lean/SlabHeat3D/ForceBulkParts.lean)给出
$$
 2d_{Fi}=n^{-1}\left[x_i(0)-e^{i\xi Bn}x_i(Bn)
       +i\xi\int_0^{Bn} e^{i\xi s}x_i(s)\,ds\right].
$$
[原波包测试](../../lean/SlabHeat3D/ForceBulkFrequency.lean)于是满足 $|d_{Fi}|\le C_g\min(1,(1+|\eta|)/n)$。固定符号、窗和 pinning 后，常数独立于尺寸、格点、频率和允许的耦合。原包络沿尺寸序列最终具有所用的单位质量。

**端面矩阵的时间积分。** 按 [R6 (44)](../rounds/ROUND6_FIRST_COLLISION.md#L26-L36) 和 $S^*=\Theta S\Theta$ 将[每条输入行转成输出耗散](../../lean/SlabHeat3D/ForcePortReversal.lean)。两端动量的列都保留。对每个格点，物理位置行的平方长度至多 $\nu^{-2}$，动量行为一。[求和并恢复体积分母](../../lean/SlabHeat3D/ForcePortMass.lean)得到
$$
 V^{-1}\int_0^T\|E(u)P_p^T\Gamma\|_{\rm HS}^2\,du
 \le (1+\nu^{-2})/2,\qquad V=(n+1)M^2 .
$$

**右端的频率平均。** 令 $r=N=n+1$ 或 $n$，密度分别是 (88) 中随尺寸变化的 $b_n$ 和固定的 $\beta_\psi$。[原尺度估计](../../lean/SlabHeat3D/ForceAverage.lean)使用
$r\epsilon(m_F+\epsilon^2)\le 2\epsilon(1+n\epsilon^2)(1+|\eta|)$。
[两类密度](../../lean/SlabHeat3D/ForceDensityLimits.lean)乘 $1+|\eta|$ 后分别由统一三次衰减和 Schwartz 性质控制，故 $r\epsilon\int |b|(m_F+\epsilon^2)\to0$。

**当时尚缺的接合，见下一节的证明。** 仍需在真实 Gibbs 期望中对两个端面的动量分部两次。二次 Wick 项要读出上述 $d_{Fi}$，四次项留下的两腿要用 [R10 (84)](../rounds/ROUND10_LONG_STATIC.md#L41-L51) 的自洽协方差差界，再对所取的两条腿按格点和端点用 Cauchy–Schwarz。只有得到含同一端面矩阵平方的逐时上界，才能用上述时间与频率积分从 (112) 中消去一次项，供 [(116)–(117)](../rounds/ROUND13_WEAK_TRANSPORT.md#L104-L136) 使用。

## R13 一次力项消去

① 本步证明 [R13 (114)](../rounds/ROUND13_WEAK_TRANSPORT.md#L66-L83)，并把它代回同一篇的 (112)。“一次力项”指 (112) 中带一个 $\epsilon$ 的项。带 $\epsilon^2$ 的二次返回 $D_F$ 仍保留全部 Wick 分量。

### 真实期望中留下的两条腿

在固定浴噪声下，对真实初态的同一个端面 Gaussian 动量[分部两次](../../lean/SlabHeat3D/ForceMomentumParts.lean)。[切片矩](../../lean/SlabHeat3D/ForceSliceMoments.lean)和[乘积空间积分](../../lean/SlabHeat3D/ForceSample.lean)保证可积性。对仿射终点的两行乘积，比较真实初态和定态谐初态，中心噪声项抵消，见[终点协方差差](../../lean/SlabHeat3D/ForcePairGap.lean)。全过程在真实初态下计算其配对，无 Gibbs 密度转移。

在能量坐标记 $a_i,b_i$ 为 $P_q E(u),Y_F E(u)$ 的第 $i$ 行，$A_{io},B_{io}$ 为两行在端面动量 $o$ 上的分量，$J_o$ 为该端符号。设 $\Delta(a,b)$ 为两行乘积的真实期望减谐期望，对复行双线性延拓。[取两腿](../../lean/SlabHeat3D/ForceTwoLegRead.lean)后，两种取法各有六项。与源的带号权重合并，再[按整个矩阵行收缩](../../lean/SlabHeat3D/ForceSourceRows.lean)，精确得到
$$
 [G_F(u),\sigma]=-\frac{3}{V}\sum_o J_o\sum_i
 \left[A_{io}^2\{d_{Fi}+\Delta(a_i,b_i)\}
       +A_{io}B_{io}\Delta(a_i,a_i)\right].
$$

### (84) 在这里用到的部分

令 $W=K_H^{1/2}$，$\chi_i=q_i^3-3c_iq_i$，$M_{ij}=(\mu-\mu_H)(\chi_i q_j)$。对实能量行 $v,w$，沿逆能量坐标方向[分部积分](../../lean/SlabHeat3D/ForceHartreeScore.lean)。动量反演使混合项为零，自洽使 $\mu_H(\chi_iq_j)=0$，得到[恒等式](../../lean/SlabHeat3D/ForceStaticDifference.lean)
$$
 \Delta(v,w)=-\epsilon (W^{-1}v_q)^T M (Ww_q).
$$
真实与谐 Gibbs 测度下，位置奇函数的均值都为零，故可将 $M$ 写成[两标签累积量之差](../../lean/SlabHeat3D/ForceStaticLabels.lean)。复用 [R7 (58)](../rounds/ROUND7_STATIC_GIBBS.md#L41) 在 R21 中已证的固定标签求和界。在同一插值参数插入四次项，固定任一标签，对另一格点求和，包含重合标签。积分一阶变化后，[绝对行和及列和](../../lean/SlabHeat3D/ForceStaticRows.lean)均为 $O(\epsilon)$。结合钉扎给出的坐标变换界，[任意两实能量行](../../lean/SlabHeat3D/ForceCovarianceBound.lean)满足
$|\Delta(v,w)|\le C\epsilon^2\|v\|_2\|w\|_2$。这是本步所需的 [R10 (84)](../rounds/ROUND10_LONG_STATIC.md#L41-L51) 部分。

### 代回两种原输入

对已收缩的行使用上界，对取走的两腿按格点和端面用 Cauchy–Schwarz。[逐时界](../../lean/SlabHeat3D/ForceTimeBound.lean)为
$$
 |[G_F(u),\sigma]|\le
 C(m_F+\epsilon^2)V^{-1}\|E(u)P_p^T\Gamma\|_{\rm HS}^2.
$$
接上节由 (44) 得到的时间积分，分别得到[两种 (114)](../../lean/SlabHeat3D/ForceIntegralEstimate.lean)。先证明[一次项的频率可积性](../../lean/SlabHeat3D/ForceFrequencyRead.lean)，再[拆开 (112)](../../lean/SlabHeat3D/ForceRemoval.lean)。由 $n\epsilon^2\to\ell>0$ 及 $\epsilon\ge0$ 得到最终严格正，故余项的频率可积性也成立。用原频率权重的绝对积分界消去一次项，得到

- [端面中窗](../../lean/SlabHeat3D/FaceSecondReturn.lean)等于 $N\epsilon^2\int b_n(\eta)[D_{F_\partial},S_\eta]\,d\eta+o(1)$，其中 $N=n+1$。
- [一般测试](../../lean/SlabHeat3D/PacketSecondReturn.lean)下真实响应减谐极限等于 $n\epsilon^2\int\beta_\psi(\eta)[D_{F_g},S_\eta]\,d\eta+o(1)$。

两式都保留原温差源。此处留下的任务是按 [R13 (115)](../rounds/ROUND13_WEAK_TRANSPORT.md#L85-L102) 和 [R12 第三节](../rounds/ROUND12_TRUE_QUADRATIC.md#L73-L85) 求二次投影。四次输入须将三条行逐元相乘，再乘余行并对称化，用 (83) 得 $C(1+u)^{-14/13}$。二次输入须读出 $-9\sum_{il}d_{Fi}\partial_u(H_{il}^2):q_l^2:_H$，以 $Cm_F\min(T,1+|\xi|T)$ 控制积分系数，与真实源按 (102) 配对。短时还须按 (113) 的归一化 HS 逼近接 (77)–(80) 得 $-A_3 f$，处理非对角极化和镜像常数项。(115)–(117) 均未闭合。

## R13 二次输入的返回

① 本步对应 [R13 (115) 第一项](../rounds/ROUND13_WEAK_TRANSPORT.md#L85-L102) 和 [R12 第三节](../rounds/ROUND12_TRUE_QUADRATIC.md#L73-L85)。两种外部测试是端面 $F_\partial$ 和一般测试 $F_g$。每种测试的第一次扰动 $BF$ 又分成二次、四次 Wick 输入。本步只从 $\Pi_2^H D_F$ 的频率配对中消去二次输入的贡献。

### 从完整返回分出所求项

设 $X$ 是位置行，$Y$ 是物理动量导数的一行，冒号均按自洽谐测度。对 $:X^3:Y$ 减去 $3\mu_H(XY):X^2:$ 后，[对两个任意外部标签分部](../../lean/SlabHeat3D/ReturnPairTest.lean)，混合导数只含中心化的 $XY$ 和 $X^2$。因此余项与[全部谐二次张量正交](../../lean/SlabHeat3D/ReturnOrthogonal.lean)。这里的投影同时验证像属于二次 Wick 空间、每个测试的配对可积和正交等式。

[第一次扰动](../../lean/SlabHeat3D/ReturnFirstProjection.lean)给
$$
 BF=R+Q,\qquad Q=-3\sum_i d_{Fi}:q_i^2:_H .
$$
$R$ 保留上述四次 Wick 行及原 Hessian 的全部系数。记 $J(P)=\int_0^T e^{i\xi u} B P_u^H P\,du$。[多项式积分](../../lean/SlabHeat3D/ReturnClock.lean)允许在有限板上先积分谐二次矩阵再施加外层扰动。[原式分解](../../lean/SlabHeat3D/ReturnSeparation.lean)证明 $D_F=J(R)+J(Q)$，并直接给出 $D_F-J(R)$ 的二次投影。

### 时间导数和长段

[位置协方差](../../lean/SlabHeat3D/ReturnPosition.lean)用初始列 $l$、终点行 $i$，满足 $H'_{il}=-E^{qp}_{il}$。再次应用同一个扰动投影，[对角系数](../../lean/SlabHeat3D/ReturnDiagonal.lean)为
$$
 \Pi_2^H J(Q)=\sum_l z_l:q_l^2:_H,\quad
 z_l=\int_0^T e^{i\xi u}
 18\sum_i d_{Fi} E^{qp}_{il}(u) H_{il}(u)\,du
 =\int_0^T e^{i\xi u}(-9)\sum_i d_{Fi}\partial_u(H_{il}(u)^2)\,du .
$$
由[整列平方和](../../lean/SlabHeat3D/ReturnColumnBound.lean)控制被积项和原函数。对相位分部时保留两个端点，故[时间积分](../../lean/SlabHeat3D/ReturnTimeBound.lean)满足
$|z_l|\le C_\nu\max_i|d_{Fi}|\min(T,1+|\xi|T)$。允许 $T$ 达到原穿越时间。

### 与真实温差源配对

[常数项的配对为零](../../lean/SlabHeat3D/ReturnSourceConstant.lean)，由真实平衡反转和端面动量单位方差得到。因此可把谐中心改成真实中心。复用 R7 (58) 的固定标签求和界，在真实端点对两个位置平方标签取累积量，得到[协方差的绝对行和界](../../lean/SlabHeat3D/ReturnStaticPair.lean)，包含同点。求和并除以原体积后，[中心化二次和的均方](../../lean/SlabHeat3D/ReturnPower.lean)至多 $C_\nu\max_l|z_l|^2$。接 [R12 (102)](../rounds/ROUND12_TRUE_QUADRATIC.md#L39-L46) 的振荡权实例，[真实配对](../../lean/SlabHeat3D/ReturnSourceBound.lean)只再付 $\sqrt{T/(n+1)}$，保留动量反演和原非线性半群。

端面取 $T=Ln$，一般测试取 $T=Bn$，两者均取 $\xi=\eta/n$。代入 (114) 前的两种 $d_{Fi}$ 界，配对上界为 $C(1+|\eta|)\min(1,(1+|\eta|)/n)$。核对[频率可测性](../../lean/SlabHeat3D/ReturnMeasurable.lean)后，按[共同可积支配](../../lean/SlabHeat3D/ReturnEnvelopeLimit.lean)得到
$$
 \int |b(\eta)[\Pi_2^H J(Q),S_\eta]|\,d\eta\longrightarrow0 .
$$
[端面](../../lean/SlabHeat3D/FaceQuadraticReturn.lean)使用 (88) 的移动密度 $b_n$，[一般测试](../../lean/SlabHeat3D/PacketQuadraticReturn.lean)使用同一个 Schwartz 权 $\beta_\psi$。因此 (115) 左侧只需处理 $J(R)$ 的二次投影。因 $n\epsilon^2\to\ell$ 且 $N=n+1$，乘回 (112) 的两个外因子后，这部分误差仍趋零。(112) 中更高阶的投影全部保留。

**尚缺的原文步骤。** 已有[四标签张量的谐传播](../../lean/SlabHeat3D/HarmonicFourthInput.lean)，还需将这里保留的 $R$ 与该张量逐项识别。对 $J(R)$ 提取三条逐元相乘的行和剩余一行，接 [R10 (83)](../rounds/ROUND10_LONG_STATIC.md#L23-L35) 给出 $C(1+u)^{-14/13}$ 与时间尾界。可复用[已有位置协方差和动量列估计](#83-在-177-中用到的读数)，须核对三个因子中实际使用的列及时间区间。固定短时还要用 (113) 和 [R9 (77)–(80)](../rounds/ROUND9_SECOND_COLLISION.md#L99) 识别 $-A_3 f$，处理非对角极化及镜像常数项。完整 (115)、(116)、(117) 仍待证。

## R13 完整谐二次投影

**① 本轮变化。** [R13 (115)](../rounds/ROUND13_WEAK_TRANSPORT.md#L85-L102) 调用 [R12 第三节](../rounds/ROUND12_TRUE_QUADRATIC.md#L73-L85) 的四次输入。上节已消去 $J(Q)$ 的配对。这里求出 $\Pi_2^H J(R)$，从而确定有限板的整个 $\Pi_2^H D_F$。此处四次来自原式 $BF$ 的精确分解。R21 第二节的增长阶估计继续整体使用。

**两次跨槽收缩。** 令 $r_i$ 是能量坐标中的位置行，$p_i=E(u)^T r_i$ 表示其谐传播，$y_i=\sum_b A_{m_i b}E(u)^T e_b$ 是完整动量行的传播，$m_i$ 为动量坐标，$A$ 为原测试 Hessian。行与状态按双线性配对，以下直接用行名表示线性函数。[插入一腿](../../lean/SlabHeat3D/FourthAttach.lean)和[谐张量传播](../../lean/SlabHeat3D/FourthTensor.lean)给
$$
 P_u^H R=-\sum_i:p_i^3y_i:_H .
$$
[动量微分](../../lean/SlabHeat3D/FourthRows.lean)可打在三条位置腿或最后一腿，外层扰动和输入的两个负号相消。对实行 $p,q,r$，记 $h=p\cdot r$、$k=q\cdot r$。用[三次转移](../../lean/SlabHeat3D/FourthCrossPair.lean)对[任意谐二次测试](../../lean/SlabHeat3D/FourthCrossOrthogonal.lean)核对余项正交，得到
$$
 \Pi_2^H\big(:r^3:_H\, :p^2q:_H\big)
 =6h^2:r q:_H+12hk:r p:_H .
$$
[矩阵表示](../../lean/SlabHeat3D/FourthMatrix.lean)和[投影线性性](../../lean/SlabHeat3D/FourthProjection.lean)允许先将动量行全部合并。标签可重合。这里没有丢弃其余阶的真实配对。

**原矩阵。** 写 $r=r_l,\ p=p_i,\ y=y_i,\ h=p\cdot r=H_{il}(u),\ k=y\cdot r,\ m=p_{m_l}=E^{qp}_{il}(u)$，并令 $S(v,w)=vw^T+wv^T$。[动量项](../../lean/SlabHeat3D/FourthMomentum.lean)相加给出[固定时间投影](../../lean/SlabHeat3D/FourthOutput.lean)。[合并输入行后](../../lean/SlabHeat3D/FourthBlock.lean)，其 Hessian 为
$$
 K_F(u)=\sum_{i,l}
 \left[18mh^2 S(r,y)+
 \big(36mhk+18y_{m_l}h^2\big)S(r,p)\right].
$$
三个逐元积都含 $H_{il}$。$S$ 没有再除二，读出 Wick 二次型 $\mathcal W_2(K)$ 时已有 $1/2$。

**代回 (115)。** 用[二次测试的积分泛函](../../lean/SlabHeat3D/FourthNormal.lean)读[同一带相位时间平均](../../lean/SlabHeat3D/FourthClock.lean)，在有限板上得到[精确投影](../../lean/SlabHeat3D/FourthIntegrated.lean)
$$
 \Pi_2^H D_F=\mathcal W_2\!\left(\int_0^T e^{i\xi u}K_F(u)\,du\right)
              +\sum_l z_l:q_l^2:_H .
$$
$z_l$ 为上节已经估计的导数积分。[真实源读数之差](../../lean/SlabHeat3D/FourthSource.lean)恰等于该对角项的读数。因此[两种原测试](../../lean/SlabHeat3D/FourthReduction.lean)均可只保留第一项，带权差的频率绝对积分趋零。[物理命题检查](../../lean/PhysicalStatementChecks.lean)直接使用端面的半轴谐积分和一般测试带 $1/n$ 的有限窗谐积分，核对 $T=Ln,Bn$、$\xi=\eta/n$、$b_n,\beta_\psi$、动量反转及体积因子。这里的可积性结论针对差值。

**余项。** [R4 (26)](../../lean/SlabHeat3D/SlabPositionDecay.lean) 已在 $n\le AM$、$0\le u\le Bn$ 和原小耦合范围内控制整板位置协方差。对这里的 $H_{il}$ 取初始列 $l$、终点 $i$，可直接复用 [(83) 的位置协方差估计](../../lean/SlabHeat3D/NewLegCovariance.lean)。仍需按 [R10 (83)](../rounds/ROUND10_LONG_STATIC.md#L23-L35) 和 R12 第三节，将最大元与另两条的行列平方和接回三个逐元积，给出整块算子范数界，控制时间尾与真实配对。固定短时须接 (113) 和 [R9 (77)–(80)](../rounds/ROUND9_SECOND_COLLISION.md#L77-L131) 识别 $-A_3 f$，另付非对角极化、撤近似、频率支配与镜像消去。(115)–(117) 仍开放于 Lean。

## R13 整块矩阵的时间尾

**① 本轮变化。** 完成 [R13 (115) 第一项](../rounds/ROUND13_WEAK_TRANSPORT.md#L85-L102)。上节确定了完整投影和 $K_F(u)$。这里按 [R12 第三节](../rounds/ROUND12_TRUE_QUADRATIC.md#L73-L85) 先控制时间尾，再与已经消去的二次输入合并。两种权下都可以固定短时截断做后续符号识别。

### 三项逐元积和自由行

对 $F=\mathcal W_2(A)$ 设 $\|A\|_{\rm op}\le K$。在能量坐标中，$P,R,Y$ 分别收集上节的 $p_i,r_l,y_i$。[实际行矩阵](../../lean/SlabHeat3D/ReturnPhysicalFrame.lean)的算子界依次为 $1/\nu,1/\nu,K$，用到了谐传播收缩。写 $H=PR^T$、$J=YR^T$，$m$ 和 $v$ 分别取 $P$ 和 $Y$ 的动量列。这里转置不取共轭，复对偶测试可自行取共轭。

[原三项](../../lean/SlabHeat3D/ReturnProducts.lean)在接回自由行和对称化之前分别含
$$
 H\odot m\odot H,\qquad H\odot m\odot J,\qquad H\odot v\odot H .
$$
$\odot$ 表示逐元积。每一项都从第一个因子取最大元。$H_{il}$ 是初始列 $l$、终点 $i$ 的位置协方差。[与原传播的识别](../../lean/SlabHeat3D/ReturnMatrixDecay.lean)调用 [R10 (83)](../rounds/ROUND10_LONG_STATIC.md#L23-L35) 中实际需要的位置读数，由 [R4 (26)](../../lean/SlabHeat3D/SlabPositionDecay.lean) 得到。对另外两个因子 $D,E$，固定 $i$ 有
$$
 \sum_l |H_{il}D_{il}E_{il}|
 \le \max_{i,l}|H_{il}|\,\|D_{i,\cdot}\|_2\|E_{i,\cdot}\|_2 .
$$
[转置及乘积界](../../lean/SlabHeat3D/ReturnFrame.lean)同时给列的估计。[Schur 界](../../lean/SlabHeat3D/ReturnSchur.lean)随后作用于整块矩阵，再[接回两条自由行并对称化](../../lean/SlabHeat3D/ReturnSandwich.lean)。所得常数与体积无关。

固定穿越倍数 $B$、宽高比上界 $R_0$ 和输入界 $K$。[穿越窗定理](../../lean/SlabHeat3D/ReturnWindow.lean)在选定 $n,M,\epsilon,A,u,L,\xi$ 之前给出小耦合阈值和常数。对 $n\le R_0 M$，$T=Bn$，有
$$
 \|K_F(u)\|_{\rm op}\le C(1+u)^{-14/13}\quad(0\le u\le T),\qquad
 \left\|\int_{(L,T]}e^{i\xi u}K_F(u)\,du\right\|_{\rm op}
 \le 13C(1+L)^{-1/13}\quad(L\ge0).
$$
[积分估计](../../lean/SlabHeat3D/ReturnTailIntegral.lean)保留原相位，$L\ge T$ 时尾为空。

### 真实配对和极限次序

[中心变换](../../lean/SlabHeat3D/ReturnCenter.lean)用真实 Gibbs 全局反号对称性。谐 Wick 二次型和真实 Appell 二次型只差常数，原温差源对常数为零。[真实二次方差](../../lean/SlabHeat3D/ReturnQuadraticPower.lean)从已有 R21 跨槽累积量整块 Gram 界限制到两个标签，保留阶乘、复共轭和 $1/V$。这里用到 [R12 (103)](../rounds/ROUND12_TRUE_QUADRATIC.md#L48-L65) 中二次方差的上界。两态之差的一阶小量和涉及四次的其余结论没有在这一步核销。由矩阵行平方和得到归一化 HS 界，结合 (102) 得到[原源配对界](../../lean/SlabHeat3D/ReturnReadDecay.lean)。因此每频率的配对尾也至多为 $C_B(1+L)^{-1/13}$。

记
$$
 P(\eta)=b(\eta)[\Pi_2^H D_F,S_\eta],\qquad
 P_L(\eta)=b(\eta)\left[
 \mathcal W_2\!\left(\int_0^{\min(L,T)}e^{i\eta u/n}K_F(u)\,du\right),S_\eta\right].
$$
[截断恒等式](../../lean/SlabHeat3D/ReturnCut.lean)保留 $S_\eta$ 的完整时间窗。差值恰为原二次输入和四次输入的时间尾。[联合可测性](../../lean/SlabHeat3D/ReturnTailMeasurable.lean)与[频率估计](../../lean/SlabHeat3D/ReturnFrequencyTail.lean)给时间尾的绝对积分上界 $C_B\|b\|_1(1+L)^{-1/13}$。[两侧可积性与积分之差](../../lean/SlabHeat3D/ReturnShortIntegral.lean)还用到截断取零时的完整四次输入界。

[端面](../../lean/SlabHeat3D/FaceShortReturn.lean)用 (88) 的移动密度，$\|b_n\|_1$ 一致有界。此段的 $L$ 是短时截断，与端面原穿越倍数分开。[一般测试](../../lean/SlabHeat3D/PacketShortReturn.lean)用固定 Schwartz 权，包含 $\beta_\psi$。沿 $n\epsilon^2\to\ell>0$ 且最终满足原宽高比界的序列取极限。给定任意 $r>0$，对所有充分大的固定 $L$，再对所有充分大的 $n$，两侧各自可积且
$$
 \left|\int P-\int P_L\right|\le \int|P-P_L|<r .
$$
尺寸阈值可依赖截断。[物理命题检查](../../lean/PhysicalStatementChecks.lean)展开原始两种输入、时间区间、反转、体积和相位。

此处留下的短时行替换见下节。

## R13 固定短时的周期板逼近

**① 本轮改变了 [R13 (115) 第二项](../rounds/ROUND13_WEAK_TRANSPORT.md#L85-L102) 中代入 (113) 的一步。** 延用上节的 $L$ 表示短时截断，写 $T=Bn$，端面取相应的原穿越倍数。固定 $\eta,L$，令 $s=\min(L,T)$，$V=(n+1)M^2$。记 $A$ 为两种原输入之一，$D_j$ 为该输入在 (113) 中同一个 Fejér 多项式的板量子化。令
$$
 X_n=\int_0^s e^{i\eta u/n}K_A(u)\,du,\qquad
 Y_{jn}=\int_0^s K^{\rm per}_{D_j}(u)\,du.
$$
这里周期板与原板尺寸相同。[端面定理](../../lean/SlabHeat3D/FacePeriodicReturn.lean)和[一般测试定理](../../lean/SlabHeat3D/PacketPeriodicReturn.lean)均已证明，对每个 $r>0$，充分大 $j$ 下，对充分大 $n$ 同时有
$$
 V^{-1/2}\|X_n-Y_{jn}\|_{\rm HS}<r,\qquad
 \left|[\mathcal W_2(X_n),S_\eta]-[\mathcal W_2(Y_{jn}),S_\eta]\right|<r.
$$
尺寸阈值可以依赖 $j$。两侧使用同一个原板 Wick 映射和真实 Gibbs，$S_\eta$ 保留 $T$ 与 $\eta/n$。[原式检查](../../lean/PhysicalStatementChecks.lean)展开体积、动量反转、源和两类输入。小耦合条件由尺度极限在尾部推出，有限前缀对原序列没有新增限制。

**[R9 第三节](../rounds/ROUND9_SECOND_COLLISION.md#L65-L76) 的逐腿替换。** 只取这里需要的二次输出。[矩形行矩阵](../../lean/SlabHeat3D/ShortRowGap.lean)统一除以 $\sqrt V$，包括位置子块和动量子块。对[收缩](../../lean/SlabHeat3D/ShortRowJoin.lean)及[逐元积](../../lean/SlabHeat3D/ShortRowProduct.lean)，若两组行的算子界为 $K,L'$、误差为 $e,f$，则误差至多 $L'e+Kf$。这是将差分放在一条腿上，其余腿沿用算子界。[对称化](../../lean/SlabHeat3D/ShortRowSymmetric.lean)和[三项收缩](../../lean/SlabHeat3D/ShortOutputRows.lean)保留 $18,36,18$ 与所有自由行。

[原板恒等式](../../lean/SlabHeat3D/ShortNativeBoard.lean)把传播写成[同一行公式](../../lean/SlabHeat3D/ShortBoardRows.lean)。设 $D$ 是能量坐标矩阵，$C(u)$ 是两时矩阵，取 $C(u)D,C(0)D$ 的位置行和 $AD(C(u)D)$ 的动量行。[周期替换](../../lean/SlabHeat3D/ShortPeriodicGap.lean)仅将 $D,C$ 换成裸周期版本。固定 $j$ 时，坐标和传播误差随尺寸消失。关键是先估计[输入差](../../lean/SlabHeat3D/ShortInputRows.lean)，它只出现在一个动量行，故该项的系数与 $j$ 无关。

[相位误差](../../lean/SlabHeat3D/ShortPhaseRows.lean)在短区间付 $|\eta|L/n$。[积分估计](../../lean/SlabHeat3D/ShortIntegratedGap.lean)保留同一体积。[真实源估计](../../lean/SlabHeat3D/ShortReadHS.lean)用中心化及 (102)–(103) 将 HS 误差传给配对。[合并](../../lean/SlabHeat3D/ShortPeriodicRead.lean)后按[尺寸在先的次序](../../lean/SlabHeat3D/ShortPeriodicLimit.lean)取极限。

此处留下的有限平移和冻结见下节。上节对 $P-P_L$ 的积分控制只支付时间截断。

## R13 有限平移冻结

**① 本轮推进 [R13 (115) 第二项](../rounds/ROUND13_WEAK_TRANSPORT.md#L95-L102) 引用的 [R9 第三节](../rounds/ROUND9_SECOND_COLLISION.md#L65-L74)。** 上节已把原板短时输出接到裸周期板。现在 [端面与一般测试](../../lean/SlabHeat3D/FrozenShortReturn.lean) 都得到固定有限平移多项式 $Q$，它的矩阵符号可逐项计算，保留全部极化。写 $T=Bn$，$V=(n+1)M^2$，$X_n$ 沿用上节含内相位的原板短时 Hessian。令 $Q_n$ 表示这个多项式在同一块板上的量子化。对固定 $\eta,L$ 和任意 $r>0$，已证
$$
 V^{-1/2}\|X_n-Q_n\|_{\rm HS}<r,\qquad
 \left|[\mathcal W_2(X_n),S_\eta]-[\mathcal W_2(Q_n),S_\eta]\right|<r .
$$
[量词和代回](../../lean/SlabHeat3D/ShiftReturnLimit.lean)为充分大的输入 Fejér 阶数 $j$，再取充分小的乘子误差 $\delta>0$，对每组满足精度的近似，存在固定 $Q$ 使两式对充分大 $n$ 同时成立。故取极限时尺寸在先。$Q$ 可依赖前面选定的数据。$S_\eta$ 仍取真实 Gibbs、全时钟 $T$ 和 $\eta/n$。[原式检查](../../lean/PhysicalStatementChecks.lean)另验近似存在性、有限板位移重合、波数差和两种输入的归一化。

**从固定时刻到短时积分。** [乘子近似](../../lean/SlabHeat3D/ShiftShortRows.lean)分别处理能量坐标、时刻零和时刻 $u$ 的协方差。沿用同一板上的网格算子界与逐腿 HS 界。[时间覆盖](../../lean/SlabHeat3D/ShiftTimeCover.lean)用三维波数环面上的一致连续性和短区间紧性，在选板尺寸之前取有限组乘子。连续非负权 $w_i(u)$ 在区间内和为一，每项只在其误差受控处使用。[积分](../../lean/SlabHeat3D/ShiftTimeIntegral.lean)前先对整块输出加权，避免把权重分别插入非线性收缩。[有限和](../../lean/SlabHeat3D/ShiftShortIntegral.lean)的系数为 $\int_0^l w_i(u)\,du$。当 $B>0$ 时最终 $l=L$，当 $B=0$ 时 $l=0$。

**冻结与接缝。** 输入和乘子都用有限 Fourier 模式。复用[平移字符恒等式](../../lean/SlabHeat3D/RowTranslation.lean)，跨过周期接缝时仍精确保留相位，固定偏移的附加相位随尺寸趋于一。[逐元乘积](../../lean/SlabHeat3D/ShiftMatchedRows.lean)保留所有在有限板上落到同一格点的位移。对固定的有限位移集合，板足够大时只有相同的整数位移才重合。故冻结到同一慢位置时，逐元乘积变成
$$
 (f*g)(X,k)=\int f(X,q)g(X,k-q)\,dq
$$
其中 $dq$ 为归一化 Haar 测度。[单项](../../lean/SlabHeat3D/ShiftFrozenMode.lean)保留有限群上的平移，只将标量权换成极限。[整块重组](../../lean/SlabHeat3D/ShiftFrozenBlocks.lean)得到一个固定多项式，符号精确，量子化的归一化 HS 误差趋零。这里用原 Fejér 字符的周期性处理接缝，没有对一般非周期系数作额外断言。

**符号交给 (77)。** [三项收缩](../../lean/SlabHeat3D/ShiftProductSymbol.lean)保留 $18,36,18$，转置同时取全波数负号。[短时积分符号](../../lean/SlabHeat3D/ShiftIntegralSymbol.lean)在同一 $X$ 上使用这些卷积，两个自由行仍在。此处留下符号侧撤去乘子近似、读取两极化对角项的任务。下节处理固定输入阶的情形。还须按 [R9 (77)–(80)](../rounds/ROUND9_SECOND_COLLISION.md#L100-L131) 证明强误差和负号。还缺 [R12 的非对角极化与量子化](../rounds/ROUND12_TRUE_QUADRATIC.md#L87-L128) 在 R13 中的适配、镜像消去和频率积分。完整 (115) 未闭合。②至⑥未变。

## R9 冻结二次配对

**① 的调用位置。** [R13 (115) 第二项](../rounds/ROUND13_WEAK_TRANSPORT.md#L85-L102) 要用 [R9 (77)](../rounds/ROUND9_SECOND_COLLISION.md#L100-L107) 识别两种射线输入的碰撞项。本步固定频率 $\eta$ 和短时截断 $L$。记 $T=Bn$，$\xi=\eta/n$，$l=L$（若 $B=0$ 则 $l=0$）。以下 $f_j$ 表示端面或反射波包的输入矩阵 Fejér 多项式。$j$ 在撤去裸乘子近似时固定。

**撤乘子近似。** [一致逼近](../../lean/SlabHeat3D/BareSymbolApprox.lean)在 $[0,L]\times[0,1]\times\mathbb T^3$ 上同时处理裸能量坐标、两时线和零时线。[Haar 卷积](../../lean/SlabHeat3D/BareMatchedApprox.lean)与[乘积和反演](../../lean/SlabHeat3D/BareProductApprox.lean)把误差传到[完整矩阵](../../lean/SlabHeat3D/BareOutputSymbol.lean) $D_{s,j}$，保留三项收缩 $18,36,18$。[时间权](../../lean/SlabHeat3D/BareTimeApprox.lean)与[积分符号](../../lean/SlabHeat3D/BareIntegralSymbol.lean)给出对 $\int_0^lD_{s,j}\,ds$ 的逐元一致逼近和转置反演关系。

**配对的系数。** 在固定位置 $X$ 的周期板上取标准能量高斯。[两次交叉收缩](../../lean/SlabHeat3D/BareNormalPair.lean)给出[有限板恒等式](../../lean/SlabHeat3D/BareWickTrace.lean)
$$
 V^{-1}\mathbb E_0[Q_A Q_C]
 =\frac{\operatorname{Tr}(AC)+\operatorname{Tr}(AC^{\mathsf T})}{4V},
 \qquad V=(n+1)M^2.
$$
两个槽双线性，有限尺寸保留两迹。[冻结位置](../../lean/SlabHeat3D/BareFixedPosition.lean)后，每个对角格点读同一零位移系数。[每格点迹](../../lean/SlabHeat3D/BareFixedTrace.lean)在尺寸极限给出归一化 Haar 积分。转置对应全部波数同时反号，两迹在极限相等，留下 $1/2$。[极化读数](../../lean/SlabHeat3D/BarePolarRead.lean)只共轭左极化向量。[正支对角](../../lean/SlabHeat3D/BareDiagonalTime.lean)为 $d_{s,j}=e_+^*D_{s,j}e_+$，负支为 $d_{s,j}(X,-k)$。对测试的两支 $h(X,k),h(X,-k)$ 换元，两项相等，恰好抵消余下的 $1/2$。见[固定多项式极限](../../lean/SlabHeat3D/BareWickLimit.lean)。

**代回两类原输入。** [端面与波包](../../lean/SlabHeat3D/BareShortReturn.lean)共用[以下量词](../../lean/SlabHeat3D/BareReturnLimit.lean)。给定 $r>0$，对充分大的 $j$ 和任意 $\tau>0$，可先选定同一个输出多项式 $Q$，其符号与积分矩阵的逐元一致误差小于 $\tau$。

- 充分大尺寸下，原板短时输出与该量子化的归一化 HS 误差，以及代回真实温差源的配对误差，均小于 $r$。内积分保留 $\min(L,T)$ 和相位，外源保留整段 $T$、真实 Gibbs、动量反转和每格点归一化。
- 另在固定 $X\in[0,1]$ 的周期板上，对任一标量三角多项式 $h$，充分大尺寸下，[同一多项式的二次 Wick 配对](../../lean/SlabHeat3D/BareWickRead.lean)与
  $\int h(X,k)\int_0^l d_{s,j}(X,k)\,ds\,dk$
  的差小于 $\tau(1+4\int|h(X,k)|\,dk)$。尺寸阈值可依赖 $h,X,Q$。因此可在尺寸之后令 $\tau$ 趋零。

两个配对各有用途，未把真实源换成高斯。当时尚需把两种输入的有界逼近传过冻结卷积和短时积分。下节完成这一步。

## R13 撤去原射线输入近似

**① 的调用位置。** [R13 (115) 第二项](../rounds/ROUND13_WEAK_TRANSPORT.md#L95-L102) 要对 [(113) 的反射波包和端面输入](../rounds/ROUND13_WEAK_TRANSPORT.md#L52-L61) 使用 [R9 (77)](../rounds/ROUND9_SECOND_COLLISION.md#L100-L107)。固定 $\eta,L$，仍记 $l=L$（$B=0$ 时 $l=0$）。令 $f=f_+$ 或 $f_g$，$F$ 是两支为 $f(X,k),f(X,-k)$ 的矩阵。以原输入 $F$ 代入上节三项收缩得到 $D_s$，记
$$
 D=\int_0^l D_s\,ds,\qquad d=\int_0^l e_+^*D_s e_+\,ds.
$$

**撤近似的依据。** [输入](../../lean/SlabHeat3D/RayShortInputs.lean)复用原 Fejér 界与几乎处处收敛。端面包括掠射零值。波包先在正则集转移收敛，零测集外读原反射符号。[短时界](../../lean/SlabHeat3D/RayShortLimit.lean)保留整段时间共用的例外集。对几乎每个 $X$，两个波数例外集均为零测。对每个输出波数 $k$，$q\mapsto k-q$ 保持 Haar 测度，故[卷积](../../lean/SlabHeat3D/RayShortMatched.lean)可用支配收敛。[三项收缩](../../lean/SlabHeat3D/RayShortProducts.lean)与[完整输出](../../lean/SlabHeat3D/RayShortOutput.lean)保留转置反演、两个自由矩阵指标和原系数。[短时积分](../../lean/SlabHeat3D/RayShortTime.lean)及[极化](../../lean/SlabHeat3D/RayShortIntegral.lean)给出几乎处处的时间可积性和 $e_+^*D e_+=d$。

**同一列多项式。** [两种原输入](../../lean/SlabHeat3D/RayShortReturn.lean)均得到[如下次序](../../lean/SlabHeat3D/RayReturnLimit.lean)。对精度指标 $j$ 取输入阶 $u(j)\ge j$，使上节的两个容差均可取 $1/(j+1)$，据此固定输出多项式 $Q_j$。尺寸阈值可依赖 $j$。记 $A_j$ 为它的矩阵符号。

- 对每个 $j$，充分大尺寸下，原板短时 Hessian 与该量子化的归一化 HS 误差、代回真实温差源的配对误差均小于 $1/(j+1)$。保留 $\xi=\eta/n$、内窗 $\min(L,Bn)$、整段外源、动量反转、真实 Gibbs 与体积 $(n+1)M^2$。
- [整块均方误差](../../lean/SlabHeat3D/RayShortEnergy.lean)按 (113) 的同一帧测度满足 $\int\sum_{i,k}|(A_j-D)_{ik}|^2\to0$，各项可积。[正支](../../lean/SlabHeat3D/RayFrozenRead.lean)也在联合均方下趋于 $d$。逐元界对 $j$ 一致，可依赖固定短时及频率。
- 对几乎每个 $X$，[波数强极限与二次配对](../../lean/SlabHeat3D/RayShortWick.lean)给出 $e_+^*A_j e_+\to d$ 于 $L^2(dk)$。在同一位置例外集之外，对每个标量三角多项式 $h$，冻结周期板的每格点二次 Wick 配对先取尺寸极限再令 $j\to\infty$，得到 $\int h(X,k)d(X,k)\,dk$。没有交换两层极限。

**[R9 第三节](../rounds/ROUND9_SECOND_COLLISION.md#L58-L73) 的交叉收缩。** 在能量坐标，位置行只有位置分量 $1/\Omega$。动量行与它的[交叉符号](../../lean/SlabHeat3D/RaySelfPair.lean)为 $F_{pq}(X,k)/\Omega(k)$。反演全部三个波数交换两支，分子变号，分母不变。Lean 对两种原输入都证明几乎每个位置上该函数可积且积分为零。

**当时未付步骤。** 还须将这一零值代入 $BQ_f$ 的 Wick 展开。[四次 Wick 项](../../lean/SlabHeat3D/ReturnPairTest.lean#L51-L54) 中须消去的正是内部配对乘二次项。已有[原板投影](../../lean/SlabHeat3D/FourthOutput.lean#L61-L66)使用 Hartree 根和带浴演化。此处仍须用[裸周期根](../../lean/SlabHeat3D/BarePeriodicRoot.lean#L20-L23)、裸单点方差与无浴传播，识别纯四次输入和 $B P_s^0 W_f$ 在原谐配对中的二次投影。当前的强收敛只撤去固定短时的输入近似。[R9 (78)–(80)](../rounds/ROUND9_SECOND_COLLISION.md#L109-L130) 另需分部、端点、推广测试和长时强误差才能读出 $-A_3 f$。非对角极化、镜像、频率积分仍待证。(77) 和 (115) 尚未完整形式化。②至⑥未变。

## R9 有限周期板力配对

**① 的调用位置。** [R13 (115) 第二项](../rounds/ROUND13_WEAK_TRANSPORT.md#L95-L102) 调用 [R9 第三节](../rounds/ROUND9_SECOND_COLLISION.md#L58-L73) 与 [(77)](../rounds/ROUND9_SECOND_COLLISION.md#L100-L107)。本步固定慢位置 $X$，在同一有限周期板上接通 (77) 右边。令 $V=(n+1)M^2$，$K$ 为裸周期刚度，$U=\sqrt K$，能量变量 $z=(Uq,p)$ 服从标准高斯。记 $A_f$ 为两支 $f(X,k),f(X,-k)$ 的能量矩阵，$Q_f$ 采用原二次 Wick 式的 $1/2$。

**原始输入。** [离散逆变换](../../lean/SlabHeat3D/BareBranchGrid.lean)的核在位移 $-i+j$ 处读字符，除以 $V$。全波数反演使 $A_f$ 转置对称，配对保留复双线性。[多项式输入](../../lean/SlabHeat3D/BareBranchPolynomial.lean)逐尺寸等于此前固定位置的量子化。对每个格点，令 $a_i$ 为[位置行](../../lean/SlabHeat3D/BarePositionRow.lean)，$l_i$ 为 $A_f$ 的动量行。已证
$$
 a_i^T a_i=(K^{-1})_{ii},\qquad
 a_i^T l_i=\frac1V\sum_{k\ {\rm on\ grid}}
 \frac{F_{pq}(X,k)}{\Omega(k)}=0 .
$$
[内部收缩](../../lean/SlabHeat3D/BareInternalPair.lean)在有限网格上就消失，反演不动点也包含在内。由此把[物理动量导数](../../lean/SlabHeat3D/BareFourthForce.lean)
$B=\sum_i(3(K^{-1})_{ii}q_i-q_i^3)\partial_{p_i}$
直接作用于 $Q_f$，得到纯四次。按[标准高斯 Wick 取值](../../lean/SlabHeat3D/BareNormalTensor.lean)，其[对称系数](../../lean/SlabHeat3D/BareSymmetricForce.lean)恰为 $-\operatorname{Sym}\sum_i a_i^{\otimes3}\otimes l_i$。

**传播和第二次力。** [裸流](../../lean/SlabHeat3D/BareRotation.lean)由原物理方程取零摩擦得到。能量坐标的生成矩阵反对称，故[传播矩阵正交](../../lean/SlabHeat3D/BareRotationPair.lean)，[四条腿](../../lean/SlabHeat3D/BareForceFlow.lean)均乘同一转置，Wick 扣项随之保持。[第二次动量微分](../../lean/SlabHeat3D/BareSecondForce.lean)使两个负号相消。用[交叉收缩](../../lean/SlabHeat3D/BareCrossProjection.lean)取得完整二次投影，保留 $18,36,18$。为复用已有的标准高斯恒等式，[换坐标](../../lean/SlabHeat3D/BareCrossChart.lean)只改变取值变量，全部行仍来自裸周期板。[正交余项](../../lean/SlabHeat3D/BareNormalProjection.lean)使用共轭测试再取共轭，恢复原双线性配对。辅助坐标的 Hartree 根没有进入物理方差或无浴演化。

**代回原式。** [行矩阵等式](../../lean/SlabHeat3D/BarePeriodicRows.lean)把这个投影认回 [R13 短时替换](../../lean/SlabHeat3D/ShortPeriodicRead.lean)已用的周期输出矩阵 $C_s$（代码中为 periodicOutput）。[有限板恒等式](../../lean/SlabHeat3D/BareFinitePair.lean)给出可积性和
$$
 \frac1V\mathbb E_0[Q_h B P_s^0 BQ_f]
 =\frac{\operatorname{Tr}(A_h C_s)+\operatorname{Tr}(A_h C_s^{\mathsf T})}{4V}.
$$
两槽用同一裸高斯样本，此处没有动量反转。[迹与短时积分交换](../../lean/SlabHeat3D/BarePairTime.lean)后，[积分等式](../../lean/SlabHeat3D/BareIntegratedPair.lean)右边精确使用此前的 periodicIntegral。这里没有改变原板真实温差源配对中的动量反转。

**当时还差的极限。** 有限板允许任意给定的网格值。对仅按几乎处处定义的输入，不能从这里直接断言网格采样收敛。按 (77) 先用固定多项式和有限平移，把上述每格点迹的尺寸极限接到冻结 Haar 卷积和正支读数，随后按已有界撤近似。尚须按 [(78)–(80)](../rounds/ROUND9_SECOND_COLLISION.md#L109-L130) 做分部、端点、推广测试与长时强误差。完整 (77)、负碰撞算子与 (115) 仍待证，②至⑥未变。

## R9 力配对的尺寸极限

**① 的调用位置。** [R13 (115) 第二项](../rounds/ROUND13_WEAK_TRANSPORT.md#L95-L102) 需要把原端面和波包输入的短时对角符号识别为负碰撞算子。以下完成 [R9 (77)](../rounds/ROUND9_SECOND_COLLISION.md#L100-L107) 对三角多项式测试的尺寸极限，并验证 [(78)](../rounds/ROUND9_SECOND_COLLISION.md#L109-L115) 所用的一项谐恒等式。

**固定位置。** 令 $X\in[0,1]$，$V=(n+1)M^2$，$\nu>0$。对三角多项式 $h,f$，任意 $s\ge0$ 和任意 $M(n)\to\infty$，[逐时极限](../../lean/SlabHeat3D/BareForceLimit.lean)给出
$$
 \lim_{n\to\infty}\frac1V\mathbb E_0[Q_h B P_s^0 BQ_f]
 =\int h(X,k)d_s(f)(X,k)\,dk .
$$
这里 $d_s(f)$ 是原冻结卷积矩阵的正极化对角元。按[第三节](../rounds/ROUND9_SECOND_COLLISION.md#L58-L73)用同一组有限平移替换裸乘子。三类收缩都保持[公共平移不变性](../../lean/SlabHeat3D/BareShiftRows.lean)，且内层卷积始终固定同一个 $X$。[零位移的 Parseval 计算](../../lean/SlabHeat3D/BareFrozenBlocks.lean)将两个每格点迹送到同一 Haar 积分。全波数反演再将负支化为正支，消去二次配对的 $1/2$。

[有限板误差](../../lean/SlabHeat3D/BareTraceDistance.lean)由归一化 HS 误差乘测试矩阵的算子范数控制，两个能量坐标都计入。连续侧用测试的波数 $L^1$ 范数控制乘子逼近误差。[两边同时撤近似](../../lean/SlabHeat3D/BarePairLimit.lean)时测试固定。[积分版本](../../lean/SlabHeat3D/BareIntegralLimit.lean)对任意固定 $L\ge0$ 把左边换成先积 $0<s\le L$ 再取尺寸极限，右边用 $\int_0^L d_s(f)\,ds$。该步使用取尺寸极限前选定的有限时间分割，没有假定有限板长时衰减。

**撤去原射线的输入近似。** 取已有端面或波包 Fejér 矩阵的[正支投影](../../lean/SlabHeat3D/BareRayPolynomial.lean)作为标量三角多项式 $f_j$，负支用 $f_j(X,-k)$。由原矩阵的有界收敛和反演保测度，两支回到原输入。在[同一个满测位置集](../../lean/SlabHeat3D/BareWaveTest.lean)上，输入、逐时正支输出及固定短时积分分别在波数 $L^2$ 中收敛，所有 $0\le s\le L$ 和测试共用这个集合。于是对[端面及波包](../../lean/SlabHeat3D/BareRayLimit.lean)，[配对公式](../../lean/SlabHeat3D/BareRayRead.lean)左边严格按 $\lim_j\lim_n$ 取 $f_j$ 的裸谐期望，右边就是原射线 $f$ 的 $d_s(f)$，与此前 RayFrozenRead 使用的符号相同。没有直接采样原射线，也没有让近似阶数随板尺寸同步变化。

**(78) 的谐不变性。** [右乘裸谐生成矩阵](../../lean/SlabHeat3D/BareSpinSymbol.lean)后，二次 Hessian 在全波数反演并转置下为奇，故有限板矩阵反对称。沿无浴原轨道微分，两项均消失，Wick 扣项与时间无关。[逐初态等式](../../lean/SlabHeat3D/BareHarmonicTest.lean)给出 $L_0 Q_h=0$ 和 $P_s^0Q_h=Q_h$。此处可用任意有限网格测试。

**当时余项。** (77) 对一般 $L^2$ 测试的延拓还依赖 (79)。尚须证明 (78) 的高斯分部、反对称转移和端点，再在无限体中估计两种配对、识别碰撞形式并证明 (80)。R13 (115) 尚未闭合，②至⑥未变。

## R9 有限板分部和零端点

[R13 (115)](../rounds/ROUND13_WEAK_TRANSPORT.md#L95-L102) 对端面和波包都调用 [R9 第五节](../rounds/ROUND9_SECOND_COLLISION.md#L100-L130)。固定位置和有限周期板，令 $V=(n+1)M^2$，下文 $\langle F,G\rangle=V^{-1}\mathbb E_0[FG]$ 是复双线性配对。两槽均没有动量反演。

**动量分部。** [裸高斯律](../../lean/SlabHeat3D/BareGaussianLaw.lean)由 (77) 的能量坐标样本还原。写 $v_i=(K^{-1})_{ii}$，[四次势](../../lean/SlabHeat3D/BareQuartic.lean)为
$$
 D_4=\tfrac14\sum_i(q_i^4-6v_iq_i^2+3v_i^2),\qquad
 L_0D_4=\sum_i p_i(q_i^3-3v_iq_i).
$$
$B$ 的动量导数系数是 $3v_iq_i-q_i^3$。由[动量高斯分部](../../lean/SlabHeat3D/BareMomentumParts.lean)和[原测试的可积性](../../lean/SlabHeat3D/BareTestGrowth.lean)，[双线性伴随](../../lean/SlabHeat3D/BareForceAdjoint.lean)为 $B^*=-B-(L_0D_4)$，末项作乘法。

**转移时间导数。** 记 $W_f=BQ_f$，$E(s)=\langle Q_hD_4,P_s^0W_f\rangle$。由[裸谐流保测度](../../lean/SlabHeat3D/BareFlowLaw.lean)及 $P_s^0Q_h=Q_h$，可将演化转到 $D_4$ 上，时间变为 $-s$。[固定板能量界](../../lean/SlabHeat3D/BareScoreBound.lean)给出期望内微分所需的可积支配。[反向微分](../../lean/SlabHeat3D/BareEndpointDerivative.lean)得 $E'(s)=-\langle Q_h(L_0D_4),P_s^0W_f\rangle$。因此 [(78) 的有限板等式](../../lean/SlabHeat3D/BareForceParts.lean)为
$$
 \langle Q_h,BP_s^0W_f\rangle
 =-\langle W_h,P_s^0W_f\rangle+E'(s).
$$

**端点和代回。** [联合反演](../../lean/SlabHeat3D/BareJointInversion.lean)将 $(q_i,p_i)$ 送至 $(q_{-i},-p_{-i})$ 并保持裸律。[$Q_h,D_4$ 为偶](../../lean/SlabHeat3D/BareJointTest.lean)，[$W_f$ 为奇](../../lean/SlabHeat3D/BareZeroEndpoint.lean)，故 [$E(0)=0$](../../lean/SlabHeat3D/BareZeroEndpoint.lean)。由[连续性与可积性](../../lean/SlabHeat3D/BarePartsTime.lean)，对固定 $L\ge0$ [积分](../../lean/SlabHeat3D/BareIntegratedParts.lean)得
$$
 \int_0^L\langle Q_h,BP_s^0W_f\rangle\,ds
 =-\int_0^L\langle W_h,P_s^0W_f\rangle\,ds+E(L).
$$
在右边代入上节的 $f_j$。对[端面和波包两类输入](../../lean/SlabHeat3D/BarePartsLimit.lean)，几乎每个 $X$ 上对所有三角多项式测试 $h$，右边整体先取 $n,M(n)\to\infty$，再令 $j\to\infty$，即为 $\int h(X,k)\int_0^L d_s(f)(X,k)\,ds\,dk$。

**当时余项。** 两项各自的极限仍须证明。按原文下一步计算上端点中 $Q_hD_4$ 的四阶投影，再用两类收缩证明无限体 (79)。有限板的可积支配不提供长时衰减。一般 $L^2$ 测试、碰撞形式与强估计 (80) 以及 (115) 尚未闭合。

## R9 上端点四阶投影和两类收缩

[R9 第五节](../rounds/ROUND9_SECOND_COLLISION.md#L113-L122) 在 (78) 后要分别控制两个配对。[R13 (115)](../rounds/ROUND13_WEAK_TRANSPORT.md#L95-L102) 对端面与波包调用同一个计算。记 $Z'$ 为裸能量高斯坐标，$q_i=a_i^T Z'$，$T(h)$ 为两支组装的对称矩阵。

**四阶投影。** 对任意传播后的纯四阶行 $F=:\!r^3s\!:$，把 $Q_h$ 中的中心化二次因子写成 $:\!vw\!:$。[逐腿分部](../../lean/SlabHeat3D/BareSingleLeg.lean)实现原文的[单收缩](../../lean/SlabHeat3D/BareSingleContraction.lean)，得到
$$
 \mathbb E_0[:\!vw\!:\,:\!a^4\!:\,F]
 =4(a\cdot v)\mathbb E_0[:\!a^3w\!:\,F]
 +4(a\cdot w)\mathbb E_0[:\!a^3v\!:\,F].
$$
这里字母在 Wick 括号内代表相应的线性读数。二阶与四阶正交，故双收缩项为零。[按矩阵求和](../../lean/SlabHeat3D/BareRowSum.lean)时两项由转置对称性合并。乘上 $Q_h$ 的 $1/2$ 与 $D_4$ 的 $1/4$ 后系数为 1。[投影等式](../../lean/SlabHeat3D/BareQuarticProjection.lean)逐行成立。换回[原板坐标](../../lean/SlabHeat3D/BarePhysicalRows.lean)和原高斯律，[实际上端点](../../lean/SlabHeat3D/BareEndpointProjection.lean)中可将 $Q_hD_4$ 替换为
$$
 \sum_i :q_i^3(a_i^T T(h) Z'): .
$$
证明的强度正好允许与 $P_t^0 W_f$ 配对。上端点的正号保留。

**两类收缩。** 记 $P,R$ 为初始和传播后的位置行，$V,S$ 为两边各自的特殊行。力配对的 $V$ 取 $-T(h)$ 的动量行，上端点的 $V$ 取 $a_i^T T(h)$。两种情形的 $S$ 均为传播后的负动量行。两边都是纯四次 Wick 行。[跨槽配对](../../lean/SlabHeat3D/BareContractedRows.lean)给出
$$
 6(P\cdot R)^3(V\cdot S)
 +18(P\cdot R)^2(V\cdot R)(P\cdot S).
$$
首项两条特殊腿互配。次项各自与对面的位置腿配对。内积按复双线性延拓，(78) 在整个力配对之外另有一个负号。

**每格点公式。** [有限 Fourier 反演](../../lean/SlabHeat3D/BareGridLine.lean)和[两时乘子](../../lean/SlabHeat3D/BareGridAction.lean)将任一条线写成同一位移 $d=y-x$ 的函数。若两行的符号为 $A,B$，这条线就是
$$
 L_{AB}(d)=\frac{1}{(n+1)M^2}\sum_k\chi_k(d)
 \sum_j A_j(X,k) B_j(X,-k).
$$
第二个波数取反，配对中没有复共轭。把上式代入两类收缩后，平移不变性使两格点求和中的起点求和正好消去配对的体积除数。于是[只剩一次位移求和](../../lean/SlabHeat3D/BareDisplacement.lean)，每条线内部仍各有完整网格平均。所有等式在有限板上精确成立。

[代回原积分](../../lean/SlabHeat3D/BareSpatialPair.lean)后，对两类输入和三角多项式测试，负的力配对时间积分加上端点的整体仍有上节的两层极限。先固定短时长度和输入近似阶取尺寸极限，再撤 Fejér 近似。原可测输入没有直接在有限网格上抽样。

**当时余项。** 还要分别将这两个位移和送到无限体，并处理固定区间上的时间积分。只有此后才按 (35) 和空间平方和证明 (79)，使长端点在对偶范数中消失。(80) 与 (115) 尚未闭合。

## R9 两个配对各自的无限体极限

[R9 (78) 到 (79)](../rounds/ROUND9_SECOND_COLLISION.md#L108-L122) 需要在取体极限后分别估计力配对和未微分的上端点。固定 $X$，记 $c_z(a)=\int a(X,k)\overline{\chi_z(k)}\,dk$，其中 $dk$ 为归一 Haar 测度。有限板对应的是除以体积的网格系数 $c_z^{n,M}$，字符符号按 [网格行](../../lean/SlabHeat3D/BareGridLine.lean) 约定。对在该切片连续的四个符号，沿任意 $n,M(n)\to\infty$ 有

$$
 \sum_{z\in\Lambda_{n,M}}\prod_{i=1}^4 c_z^{n,M}(a_i)
 \longrightarrow \sum_{z\in\mathbb Z^3}\prod_{i=1}^4 c_z(a_i).
$$

[有限网格 Parseval](../../lean/SlabHeat3D/BareGridMass.lean) 给出每行平方和至多 $K^2$，其中 $K$ 同时控制四个符号和近似。对[有限平移](../../lean/SlabHeat3D/BareFourGrid.lean)直接使用 R5 的四行极限，冻结位置使位置平均为常数。若各符号一致误差至多 $\delta$，有限板四行比较的误差至多 $4K^3\delta$。Haar 一侧用 Bessel 和已有四行极限传递。这样得到[连续切片的极限](../../lean/SlabHeat3D/BareFourVolume.lean)，保留共同位移和每格点归一化。

固定 $L\ge0$ 和一种原输入。先在[传播后的右行](../../lean/SlabHeat3D/BareRaySides.lean)选好满测位置集，对右行保留 $-k$。在该集上，[切片收敛](../../lean/SlabHeat3D/BareSliceLine.lean)对几乎每个波数同时覆盖 $0\le s\le L$，允许随后任取多项式测试及两种左行。每阶 Fejér 输入先用上面的连续切片极限，再用[四行比较](../../lean/SlabHeat3D/BareFourPass.lean)撤去近似。原可测射线无需在有限网格上取值。

记 [6 型与 18 型之和](../../lean/SlabHeat3D/BareInfinitePair.lean)在初始力行和上端点行分别为 $W(s),E(s)$。两者均已分别识别。[固定区间的支配收敛](../../lean/SlabHeat3D/BareTimePass.lean)按相同次序通过两层极限。由有限板零端点得 $E(0)=0$。对[端面与反射波包](../../lean/SlabHeat3D/BareVolumeRead.lean)及每个三角多项式 $h$，得到

$$
 \int h(X,k)\left(\int_0^L d_s(f)(X,k)\,ds\right)dk
 =-\int_0^L W(s)\,ds+E(L).
$$

**当时余项。** 上述支配可依赖 $L$。下一步对位置线调用 [R4 (35)](../rounds/ROUND4_REFLECTED_PROPAGATION.md#L121-L129)，按原文对两类收缩分别分配最大元和空间平方和。仍缺 (79) 的两个长时界、碰撞形式的符号与系数、一般 $L^2$ 推广及 (80) 的单位球对偶。R13 (115) 尚未闭合。

## R9 两个衰减界和半轴积分误差

沿用上节的 $W,E$。本节只在无限体中使用 [R4 (35)](../rounds/ROUND4_REFLECTED_PROPAGATION.md#L121-L129)。由[裸谐极化行](../../lean/SlabHeat3D/BarePolarRows.lean)，初始位置行只有位置坐标，反波数保持频率。两个时间符号相加后，位置线恰为
$$
 a_s(k)=\frac{e^{is\omega(k)}+e^{-is\omega(k)}}{2\omega(k)^2}.
$$
钉扎给出[倒数振幅的条带界](../../lean/SlabHeat3D/BareEnergyStrip.lean)。沿用已经形式化的 (35) 和[归一 Haar 换元](../../lean/SlabHeat3D/BareWeightedKernel.lean)，共轭字符对应负位移。于是[位置线系数](../../lean/SlabHeat3D/BarePositionDecay.lean)对所有 $z\in\mathbb Z^3$ 满足 $|c_z(a_s)|\le C_\nu(1+s)^{-7/6}$。

固定 $X$，以归一 Haar 范数计。[特殊行](../../lean/SlabHeat3D/BareSpecialRows.lean)只用到输入在 $k,-k$ 的值和一致有界的能量矩阵。反波数保测，故左右特殊行分别受 $C_\nu\|h\|_2,C_\nu\|f\|_2$ 控制。按 [R9 (79)](../rounds/ROUND9_SECOND_COLLISION.md#L116-L122) 分配各线。

- 6 型用一条位置线的最大元，另外两条的位置系数用 [Bessel 平方和](../../lean/SlabHeat3D/BareSliceNorm.lean)。两特殊行之间的系数逐元用积分 Cauchy–Schwarz，只需乘积可积。
- 18 型的两条位置线都用最大元。[两条混合线](../../lean/SlabHeat3D/BareLinkNorm.lean)各有一个有界位置因子，故可分别用空间平方和。两份衰减中保留一份即可。

[同位移求和](../../lean/SlabHeat3D/BareFourNorm.lean)后，[两类收缩](../../lean/SlabHeat3D/BareContractionDecay.lean)给出 [两个完整配对的 (79)](../../lean/SlabHeat3D/BarePairDecay.lean)。对任意两个 $L^2$ 波数切片，常数可在选时间、位置和输入之前固定。写 $H=\|h\|_2\|f\|_2$，则
$$
 \max(|W(s)|,|E(s)|)\le C_\nu(1+s)^{-7/6}H,\qquad s\ge0 .
$$

**代回 (78)。** 对端面或反射波包，固定 $L\ge0$。由整数短时窗的可数交得到在整个正半轴可测的 $W$，位置例外集仍可在选择三角多项式测试之前去掉。由 (79) 得半轴绝对可积，[积分尾](../../lean/SlabHeat3D/BareTimeTail.lean)至多 $6C_\nu(1+L)^{-1/6}H$。上端点至多 $C_\nu(1+L)^{-7/6}H$。因此对[两类原输入](../../lean/SlabHeat3D/BareRayTail.lean)均有
$$
 \left|\int h(X,k)\int_0^L d_s(f)(X,k)\,ds\,dk
       +\int_0^\infty W(s)\,ds\right|
 \le 7C_\nu(1+L)^{-1/6}H .
$$
尺寸极限引理保留任意发散横向尺寸。末式已无板参数，实际输入推论在调用该引理时可取 $M(n)=n+1$，不限制原问题的尺寸序列。

**当时余项。** 按 [R9 时间积分](../rounds/ROUND9_SECOND_COLLISION.md#L123-L130) 逐项识别正号半轴项。与 [R6 (53)](../rounds/ROUND6_FIRST_COLLISION.md#L110-L134) 对照时须去掉 $\Theta$，核对槽符号、余弦化和撤宽后的碰撞系数。还需推广积分式至 $L^2$ 测试并取对偶。(80) 与 R13 (115) 未闭合。

## R9 碰撞形式和对角强估计

本节完成 [R9 (79) 后至 (80)](../rounds/ROUND9_SECOND_COLLISION.md#L123-L130) 在 [R13 (115)](../rounds/ROUND13_WEAK_TRANSPORT.md#L95-L102) 的实际调用。先固定位置 $X$，从连续的波数切片开始，沿用三份自由波数的归一 Haar 测度。

**无动量反演的四腿公式。** [两槽读取](../../lean/SlabHeat3D/BareSlotRead.lean)保留每个 $B$ 自带的负号。以传播槽的波数为 $k$，初始槽取 $-k$ 和共轭极化，双线性测试本身没有复共轭。两份 $B$ 的负号相消后，传播槽和初始槽的替换比分别为 $-i\sigma\Omega f_\sigma(k)$ 和 $+i\sigma\Omega h_\sigma(k)$，其中 $g_+=g,\ g_-(k)=g(-k)$。这决定了与 [R6 (53)](../rounds/ROUND6_FIRST_COLLISION.md#L110-L134) 不同的符号。

[逐线极化](../../lean/SlabHeat3D/BareSlotLine.lean)后，[四槽平均](../../lean/SlabHeat3D/BareSignedAverage.lean)把四个同位选择和十二个异位选择接回 6 型、18 型收缩。[有限平移逼近](../../lean/SlabHeat3D/BareClosedRows.lean)和 R6 的第四波数约束给出[连续切片公式](../../lean/SlabHeat3D/BarePhaseIntegral.lean)。写 $D_g=\sum_j\sigma_j\Omega_j g_{\sigma_j}(k_j)$ 和 $\Phi=\sum_j\sigma_j\Omega_j$，得到
$$
 W(t)=\frac{3}{32}\sum_\sigma\int_{\sum k_j=0}
 e^{-it\Phi}\frac{D_hD_f}{\prod_j\Omega_j^2}\,dk_0dk_1dk_2 .
$$
[同时翻转全部波数和极化](../../lean/SlabHeat3D/BareReverseSigns.lean)使两个 $D$ 各变号，分母不变，频率反号。由此[取余弦](../../lean/SlabHeat3D/BareCosIntegral.lean)，无需输入为实数或偶函数。

**半轴积分。** 固定正宽时，[阻尼积分](../../lean/SlabHeat3D/BareDampedLimit.lean)逐支用 R6 的余弦变换。让宽度趋零时，时间侧对完整配对用 (79) 撤去阻尼。频率侧的非二对二分支由频率非零和紧性消失。[置换和同时反转](../../lean/SlabHeat3D/BareWidths.lean)将[六个二对二分支](../../lean/SlabHeat3D/BareSixSigns.lean)化为同一支。将第三个自由波数取反，约束变成 $k_3=k_0+k_1-k_2$。两槽都得到原碰撞差。[撤宽](../../lean/SlabHeat3D/BareCollisionWidth.lean)直接调用已证的正则共振测度极限，保留 Poisson 归一化的 $\pi$。故[连续切片的半轴项](../../lean/SlabHeat3D/BareContinuousCollision.lean)等于原形式 $q_3(h,f)$，系数为 $6\pi(3/32)=9\pi/16$。式 (78) 在这一整项外还有负号。

**原输入和强估计。** [正则面单腿边际](../../lean/SlabHeat3D/BareCollisionLeg.lean)受常数倍 Haar 测度控制。把分母的每个频率各分一份到两槽，即得[形式有界性](../../lean/SlabHeat3D/BareFormBound.lean)和[对输入的连续性](../../lean/SlabHeat3D/BareFormLimit.lean)。原射线的 Fejér 近似在冻结位置的波数 $L^2$ 中收敛。利用整数窗上的逐时收敛和 (79) 的可积支配，[通过半轴积分](../../lean/SlabHeat3D/BareInputPass.lean)，从而对全部多项式测试[识别两类原输入](../../lean/SlabHeat3D/BareRayCollision.lean)。

[双线性形式](../../lean/SlabHeat3D/BareFormMap.lean)由 [R1 指定的正则面](../rounds/ROUND1_CROSSING.md#L136-L146)确定。对 Riesz 代表取复共轭，得到唯一满足 $\int h A_3 f\,dk=q_3(h,f)$ 的[有界线性算子](../../lean/SlabHeat3D/BareCollisionOperator.lean)，该配对等式对全部 $L^2$ 测试成立。[固定位置的多项式稠密性和单位球对偶](../../lean/SlabHeat3D/BareWaveDual.lean)将上节误差转为[原式 (80)](../../lean/SlabHeat3D/BareStrongRead.lean)。
$$
 \left\|\int_0^L d_s(X,\cdot)\,ds+A_3 f(X,\cdot)\right\|_2
 \le C_\nu(1+L)^{-1/6}\|f(X,\cdot)\|_2 .
$$
同一常数覆盖端面和反射波包。每个固定 $L\ge0$、固定输入有一个满测位置集。这里的范数只对波数取。

**当时余项。** 在 R13 (115) 中还要接回位置积分、两支量化与真实逐板返回。非对角极化按 [R9 的交换方程](../rounds/ROUND9_SECOND_COLLISION.md#L86-L92) 和 [R12 (105)](../rounds/ROUND12_TRUE_QUADRATIC.md#L87-L100) 处理，保留 R13 的真实温差源、镜像消去和频率支配。(115) 尚未闭合。

## R13 逐板对角替换与冻结交换方程

对应 [R13 (115) 第二、三项](../rounds/ROUND13_WEAK_TRANSPORT.md#L85-L102)，调用 [R9 (80)](../rounds/ROUND9_SECOND_COLLISION.md#L123-L130) 和 [R12 (106) 前及 (108) 后的量化步骤](../rounds/ROUND12_TRUE_QUADRATIC.md#L104-L128)。

**按位置积分。** 记 $D_L=\int_0^L d_s\,ds$。对同一输入的两个窗口，在切片上相减消去 $A_3 f$，按 $dX\,dk$ [积分平方误差](../../lean/SlabHeat3D/BarePositionEnergy.lean)。于是整数窗口的 $D_j$ 在联合空间是 Cauchy 列。[取联合极限](../../lean/SlabHeat3D/BarePositionLimit.lean)后，用几乎处处收敛的子列、Fubini 和每条好切片上的依测度极限唯一性，[识别负极限](../../lean/SlabHeat3D/BarePositionAction.lean)为逐位置作用的原 $A_3 f$。整数只用于取得联合可测代表。对两种输入和每个实 $L\ge0$，[同一常数给出](../../lean/SlabHeat3D/BarePositionRead.lean)
$$
 \|D_L+A_3 f\|_{L^2(dX\,dk)}
 \le C_\nu(1+L)^{-1/6}\|f\|_{L^2(dX\,dk)} .
$$

**实际板。** 固定 $\eta$，令 $T=Bn,\ \xi=\eta/n$。沿用 [RayShortReturn](../../lean/SlabHeat3D/RayReturnLimit.lean) 的同一有限平移近似，记其符号为 $T_j$，逐板矩阵为 $M_{n,j}$，正支为 $a_j=e_+^*T_j e_+$。转置条件给负支 $a_j(X,-k)$。[按帧测度拉回](../../lean/SlabHeat3D/BareFrameDiagonal.lean)是等距的，$a_j$ 在该空间趋于 $D_{L'}$，其中 $B>0$ 时 $L'=L$，$B=0$ 时 $L'=0$。以 $P_n$ 表示 R12 两支 Hessian 量化，包含镜像奇投影。逐板保留
$$
 E_{n,j}=M_{n,j}-P_n(a_j).
$$
令 $r_n$ 为能量坐标谐 Wick 二次式与真实 $S_\eta$ 的原归一化配对，$v_n$ 为四次输入短段二次输出与同一源的配对。由 R12 的 $\sqrt2$ 界和 (102)–(103)，[逐板误差](../../lean/SlabHeat3D/BareFrameSource.lean)满足
$$
 |v_n+r_n(P_n(A_3 f))-r_n(E_{n,j})|
 \le |v_n-r_n(M_{n,j})|+
 K_{\nu,B}\sqrt2\,\|a_j+A_3 f\|_2 .
$$
源始终积分到 $Bn$。第一项在固定 $j$ 后对充分大的板小于 $1/(j+1)$。第二项先令 $j$ 增大再用 (80)。当 $B=0$，$K_{\nu,0}=0$。因此对任意容差，[先选充分大的实短窗，再选充分大的近似指标，最后对所有充分大的板](../../lean/SlabHeat3D/BareCutComparison.lean)，左边小于该容差。[端面和反射波包](../../lean/SlabHeat3D/BareDiagonalReturn.lean)均已代入。负号对角项移到左侧后取加号。

**冻结交换方程。** 对同一 $T_j$ 取镜像奇部 $A$。[两支投影恒等式](../../lean/SlabHeat3D/BareProjector.lean)给出 $A$ 减去 $a_j$ 镜像奇部的两支矩阵恰等于两个非对角块之和。依 [R9 (75) 后](../rounds/ROUND9_SECOND_COLLISION.md#L86-L92)，[令](../../lean/SlabHeat3D/BarePolarEquation.lean)
$$
 R=\frac{P_+ A P_- -P_- A P_+}{2i\Omega},\qquad
 C=-i\Omega(P_+-P_-).
$$
已证分母模至少为 $2\nu$，$R$ 连续、反波数转置对称且镜像奇，[同时满足](../../lean/SlabHeat3D/BareFrozenCommutator.lean) $C^*R+RC=P_+ A P_-+P_- A P_+$。

**当时余项。** $E_{n,j}$ 在有限板上的配对还没有消失。须将其接到上述镜像奇符号，用固定有限平移近似和实际漂移控制归一化 HS 误差，计入端阻尼。再按 [R12 (105)](../rounds/ROUND12_TRUE_QUADRATIC.md#L87-L100) 的 R13 版本，用真实温差源的详细平衡、非线性差估计、常数投影消去和频率支配完成 (115)。当前结论逐频率成立。

## R13 实际板漂移和真实详细平衡

**①，[(115) 第三项](../rounds/ROUND13_WEAK_TRANSPORT.md#L95-L102)。** 沿用上节 $E_{n,j}$。以下用 $r_n(h)=[h,S_\eta]$ 表示作用在多项式上的配对，$U_Q$ 表示能量坐标中带 $1/2$ 的谐 Wick 二次式。令 $\xi=\eta/n$，$T=Bn$。只有四次输入的二次输出截在 $\min(L,T)$，真实源一直积分到 $T$。

**从同一余项到实际板。** [两类输入](../../lean/SlabHeat3D/PolarInputMirror.lean)经过传播后给出[转置对称、镜像奇的短段输出](../../lean/SlabHeat3D/PolarOutputMirror.lean)。因而将有限平移近似改为其对称镜像奇部，改变量至多是原逼近误差的两倍。这里没有假设未知真实源另具某种极限。[镜像作用](../../lean/SlabHeat3D/PolarReadModes.lean)在纵坐标格点 $r\mapsto n-r$ 留下一个网格相位，其归一化 HS 误差趋零。[两支量化和有限平移比较](../../lean/SlabHeat3D/PolarRemainderBlocks.lean)用全波数反号，将投影的 $E_{n,j}$ 接到前节同一解的 $C^*R+RC$。

[有限平移逼近](../../lean/SlabHeat3D/PolarSolutionModes.lean)给每个固定近似一个逐板算子界 $K_i$。[选择漂移近似](../../lean/SlabHeat3D/PolarSpatialChoice.lean)使其误差 $r_i$ 满足 $K_i r_i\to0$，故无需假设 $\sup_i K_i<\infty$。[符号极限](../../lean/SlabHeat3D/PolarSymbolLimit.lean)在联合位置和波数空间取。由[周期乘子](../../lean/SlabHeat3D/PolarDriftGrid.lean)到[实际能量漂移](../../lean/SlabHeat3D/PolarDriftGap.lean)的归一化 HS 距离至多
$$
 \sqrt2\,\frac{3\epsilon/\nu^2+2/\sqrt{n+1}}{\nu}
 +\frac{2}{\sqrt{n+1}}.
$$
末项来自端阻尼。[逐板乘积估计](../../lean/SlabHeat3D/PolarBoardApprox.lean)同时控制两侧乘法。实际漂移与镜像对易，故[可取](../../lean/SlabHeat3D/PolarRemainderDrift.lean)同一个固定有限平移在各板的对称镜像奇部 $Q_n$。对任意容差，充分大的板上投影余项与 $C_n^TQ_n+Q_nC_n$ 的归一化 HS 距离低于容差。这里是普通转置。

**真实详细平衡。** 对 $h=U_Q$，令 $P(h,t)$ 为未除以体积、含动量反转的真实配对。写 $\mathcal B$ 为真实生成元与谐生成元之差除去耦合系数后的扰动算子。[逐标签积分](../../lean/SlabHeat3D/PolarWickBalance.lean)得到
$$
 r_n(U_{C_n^TQ+QC_n})=
 \frac{e^{i\xi T}P(h,T)-P(h,0)}{V}
 -i\xi r_n(h)-\epsilon r_n(\mathcal B h).
$$
此处用 R13 的原温差源，两个端点都没有 [R12 (105)](../rounds/ROUND12_TRUE_QUADRATIC.md#L87-L100) 另一种源的额外 $\epsilon$。在[两个端点换中心](../../lean/SlabHeat3D/PolarEndpoint.lean)只差常数，温差源均值为零。用 R21 整块 Gram 界已有的二次推论和 (102)，[前两部分的合计模](../../lean/SlabHeat3D/PolarEndpointBound.lean)至多
$$
 C_{\nu,K}\left(2/\sqrt{n+1}+|\eta/n|\sqrt B\right).
$$
先固定近似和频率，此量趋零。

**代回。** 对[端面输入和反射波包](../../lean/SlabHeat3D/PolarPhysicalBalance.lean)，$z=A_3 f$ 取上节同一联合代表。每个 $\delta>0$、充分大的 $L$，可先固定一个有限平移及其界，再对所有充分大的板得到
$$
 |v_n+r_n(U_{P_n(z)})+\epsilon r_n(\mathcal B U_{Q_n})|<\delta .
$$
还须按 [R8 (65) 首式](../rounds/ROUND8_TRUE_RETURN.md#L27-L47) 和 [R12 (102)](../rounds/ROUND12_TRUE_QUADRATIC.md#L39-L46) 控制最后一项。端点换中心只处理二次测试中的常数。完整 (115) 仍需原常数投影的镜像消去及原权下的频率支配。

**当时待接的调用。** 对固定 $Q$，由[动量行展开](../../lean/SlabHeat3D/ForceSample.lean)取得 (65) 中的 $W$。只需 $X=Z$ 的首式。可沿用 R7 [辅助梯度流协方差界](../../lean/SlabHeat3D/StaticGradientBound.lean)在[真实端点](../../lean/SlabHeat3D/StaticRankBounds.lean)的情形。取两槽相同，利用[裸 Green 矩阵](../../lean/SlabHeat3D/BareGreen.lean)的非负、对称与行和 $1/\nu^2$，即可着手原文的方差估计。这里尚须在 Lean 中接上方差界、镜像中心化和所需方向矩，再用原源界。此调用不需要 (65) 的相关随机方向次式。

## R13 消去非线性差并撤去短窗

**① 的变化。** [R13 (115) 第三项](../rounds/ROUND13_WEAK_TRANSPORT.md#L95-L102) 中的 $\epsilon r_n(\mathcal B U_Q)$ 已在两类原输入上消去。下面只用 [R8 (65)](../rounds/ROUND8_TRUE_RETURN.md#L27-L47) 在 $X=Z$、原 Gibbs、固定有界镜像奇测试矩阵上的首式，保留 $3\epsilon<\nu^4$。记 $V=(n+1)M^2$，$Q$ 是上一节逐板构造的转置对称测试，逐板双线性界为 $K$。

**方向估计。** 对实函数，在 R7 梯度流的协方差界中取两槽相同。裸 Green 核非负对称且行和为 $1/\nu^2$。故[真实方差界](../../lean/SlabHeat3D/TrueForceVariance.lean)为
$$
 \operatorname{Var}_\mu h\le (1+\nu^{-2})\sum_a E_\mu|\partial_a h|^2.
$$
这里 $a$ 遍历全部位置与动量坐标。沿 R8 对中心线性读数 $b$ 和 $b^2$ 依次使用此式，得到[实际需要的四阶矩](../../lean/SlabHeat3D/TrueForceLinear.lean)。若物理行的平方长度至多 $D$，则 $E b^4\le 5[(1+\nu^{-2})D]^2$。

对 $\mathcal B U_Q$ 的实部和虚部分别取出负号，所得函数是 $F=\sum_i \chi_i(q)b_i$，其中 $b_i$ 为 $Q$ 动量行在原能量坐标上的相应实读数。一阶导数分别作用于二次式的两个因子，转置对称使两项相等，抵消 $1/2$。[行界](../../lean/SlabHeat3D/TrueForceRows.lean)在换回物理变量后给 $D=\mathrm{forwardCost}(\nu,1)^2 K^2$。用 R8 原[三项 Hessian](../../lean/SlabHeat3D/TrueForceHessian.lean)，在方差界实际用到的坐标方向上[求平方和](../../lean/SlabHeat3D/TrueForceAxisSum.lean)，得
$$
 \sum_{a,b}|\partial_b\partial_a F|^2
 \le 3\sum_i\left((6q_i b_i)^2+2(\chi'_i)^2\sum_b|\partial_b b_i|^2\right).
$$
两项互为转置的矩阵各计一次。由四阶矩和 $0<c_i\le1/\nu^2$，[每格期望](../../lean/SlabHeat3D/TrueForceMoment.lean)有统一界。这里把原文最后要相加的坐标方向一起估计，只用一阶导数的二阶矩。

**两次中心化。** 整体取负保持真实 Gibbs，每个 $\partial_a F$ 为奇。另由[交换两面保持真实 Gibbs](../../lean/SlabHeat3D/TrueForceMirror.lean)、Hartree 轮廓与根矩阵的镜像对称以及 $Q$ 的镜像奇性，得 $E F=0$。[分别对 $F$ 和每个 $\partial_a F$ 使用方差界](../../lean/SlabHeat3D/TrueForceReal.lean)，再合并实虚部。[结果](../../lean/SlabHeat3D/TrueForcePower.lean)为
$$
 V^{-1}E_\mu|\mathcal B U_Q|^2\le C_{\nu,K},\qquad
 |\epsilon r_n(\mathcal B U_Q)|\le\epsilon\sqrt B\,\sqrt{C_{\nu,K}} .
$$
后式调用 [R12 (102)](../rounds/ROUND12_TRUE_QUADRATIC.md#L39-L46)。常数可以依赖固定近似。受控的是同一真实源上的非线性差。

**代回原式。** 对固定 $\eta$ 和容差，先取大短窗 $L$，再固定上节的有限平移，最后令板尺寸增长。此时 $\epsilon_n\to0$。[撤窗](../../lean/SlabHeat3D/TrueForceUncut.lean)使用已有 $O((1+L)^{-1/13})$ 时间尾。令 $D_F^{(4)}$ 表示 (110) 中只保留 $W_F$ 四次谐 Wick 输入所得的返回。由[有限板投影等式](../../lean/SlabHeat3D/FourthIntegrated.lean)识别整个时间积分。对[端面与反射波包](../../lean/SlabHeat3D/TrueForceRays.lean)，已证明
$$
 [\Pi_2^H D_F^{(4)},S_\eta]+[\mathcal Q_n(A_3 f_\eta),S_\eta]\longrightarrow0 .
$$
两处时钟都到 $Bn$，波包输入保留 $1/n$。$A_3$ 在几乎每个位置切片上就是已识别的波数算子。

**当时余项。** 上式逐频率成立。还需选择随 $\eta$ 可测的碰撞读数并证明积分支配，对端面用 (88) 的移动权，对波包用 Schwartz 权，合并[二次输入的积分误差](../../lean/SlabHeat3D/FourthReduction.lean)才得到完整 (115)。本节的镜像中心化针对真实 Gibbs 中的 $\mathcal B U_Q$。原返回 $D_F$ 的谐常数投影仍需按原文另行消去。

## R13 两类输入的完整二次投影

**调用。** [R13 (115)](../rounds/ROUND13_WEAK_TRANSPORT.md#L85-L102) 在 (112) 中替换二次投影，反射波包用于 (116)，端面用于 (117)。沿 $n\epsilon_n^2\to\ell>0$、最终 $n\le R M_n$ 的原序列取极限。时钟仍为 $T=Bn$，频率为 $\xi=\eta/n$。保留 (111) 中端面的无限时积分和波包的 $1/n$，以及真实源配对中的动量反演、体积除数与复双线性约定。

**碰撞项随频率可测。** 对[两类射线](../../lean/SlabHeat3D/FrequencyRays.lean)，在共同的满测度非掠射集合上，端面碰撞级数由几何级数控制，反射波包由有限时积分控制，故 $f_\eta$ 逐点随 $\eta$ 连续。记 $z_\eta$ 为上节逐频率得到的联合 $L^2(dX\,dk)$ 类。几乎每个位置上它等于 $A_3 f_\eta(X,\cdot)$。[对切片算子界积分](../../lean/SlabHeat3D/FrequencySlice.lean)给出
$$
 \|z_\eta-z_\zeta\|_2^2
 \le \|A_3\|^2\int |f_\eta-f_\zeta|^2\,dX\,dk .
$$
由射线一致界和支配收敛，[联合类连续且有界](../../lean/SlabHeat3D/FrequencyCollision.lean)。这里的几乎处处等式只需对每对频率成立。[原源对波包的读数](../../lean/SlabHeat3D/FrequencyPacketRead.lean)因此可测，借 (102) 和波包矩阵界得到与尺寸、频率无关的上界。

**在原权下积分。** [四次输入返回](../../lean/SlabHeat3D/FrequencyProjection.lean)在整个时间区间的界取自已有时间尾估计的 $L=0$ 情形。将它与碰撞读数相加，逐频率趋零。端面保留 (88) 的 $b_n$，用 $C(1+|\eta|)^{-3}$ 共同支配。波包用 $|\beta|$ 支配，包含 (116) 所用的 $\beta_\psi$。[对带权误差的模用支配收敛](../../lean/SlabHeat3D/FrequencyDomination.lean)，无需假设 $b_n$ 固定或误差在频率上一致趋零。再[合并](../../lean/SlabHeat3D/FrequencyReturnLimit.lean)已在同一权下控制的[二次输入](../../lean/SlabHeat3D/FourthReduction.lean)。

**代回 (115)。** 记 $l_n=b_n[\Pi_2^H D_F,S_\eta]$，$r_n=b_n[\mathcal Q_n(z_\eta),S_\eta]$，波包情形取 $b_n=\beta$。[端面与波包两条定理](../../lean/SlabHeat3D/FrequencyPhysicalProjection.lean)逐板给出原 $D_F$ 的二次投影身份（对充分大的板成立），并证明两项各自可积和
$$
 \left|\int l_n+\int r_n\right|
 \le \int |l_n+r_n|\longrightarrow0 .
$$
相加对应原式右侧的负号。波包情形同一个 $z$ 适用于全部 Schwartz 权。[物理命题检查](../../lean/PhysicalStatementChecks.lean)展开了归一化和波数切片作用。

**当时余项。** (115) 到此已验证。R13 §4 另用镜像奇性消去 $\Pi_0^H D_F$，这一步待证。之后仍须在 (112) 中留下 (110) 的真实四、六次配对，按原核积分和分部积分得到 (116)、(117)。

## R13 原返回的谐投影分解

**调用位置。** [R13 (110)–(112)](../rounds/ROUND13_WEAK_TRANSPORT.md#L16-L49) 的第二次返回是整个 $D_F$。在两类原积分里使用 (115) 后，(116)、(117) 都要保留
$\mathcal R_n(F;\eta)=[(\Pi_4^H+\Pi_6^H)D_F,S_\eta]$。
下面补明 [§4 末句](../rounds/ROUND13_WEAK_TRANSPORT.md#L102) 的镜像消去以及这一分解所用的正交条件。

**交换两面消去常数。** [谐参考律](../../lean/SlabHeat3D/MirrorReference.lean)的二次能量和体积元在交换两面时不变。由原来的第一次力分解，[四次部分](../../lean/SlabHeat3D/MirrorFourthInput.lean)的三个位置行和剩余行随镜像重标，系数矩阵变号。[二次部分](../../lean/SlabHeat3D/MirrorQuadraticInput.lean)的内部收缩也变号。两部分经原谐传播后仍为镜像奇函数。[动量方向导数](../../lean/SlabHeat3D/MirrorPerturbation.lean)与格点一起反射，自洽轮廓不变，故第二次力保留奇性。乘原相位并积分到 $T$ 后，[逐板逐频率](../../lean/SlabHeat3D/MirrorReturn.lean)得到
$$
 D_F(\mathfrak m x)=-D_F(x),\qquad D_F\in L^1(\mu_H),\qquad
 \Pi_0^H D_F=\int D_F\,d\mu_H=0 .
$$
这里 $\mathfrak m$ 交换两面。此前真实 Gibbs 下对 $\mathcal B U_Q$ 的中心化只用于 (115)。

**同时取负排除奇数阶。** 另一个对称是 $(q,p)\mapsto(-q,-p)$。[原返回为偶](../../lean/SlabHeat3D/ReturnEvenForce.lean)，次数至多六。[参考律的取负不变性与正密度](../../lean/SlabHeat3D/ReturnReferenceSign.lean)保证谐正交条件唯一确定多项式。[偶次 Wick 张量为偶](../../lean/SlabHeat3D/ReturnEvenWick.lean)。[按奇偶性降次](../../lean/SlabHeat3D/ReturnParityDegree.lean)时，用 $P(x)+P(-x)$ 消去奇数最高次，适用于原分解中的五次余项及低阶测试。

**原四、六次投影。** 记 $Q=\Pi_2^H D_F$，$S=\Pi_6^H D_F$。由均值为零、二次正交条件和偶性，[低阶测试](../../lean/SlabHeat3D/ReturnLowerTests.lean)给 $D_F-Q\perp\mathcal P_{\le3}$。沿用 [R15 原六次标签积分](../../lean/SlabHeat3D/IntegratedSixthProjection.lean)，端点单点为零测集。扣去 $S$ 后余项次数至多五且为偶，故至多四，仍与次数不超过三的全部测试正交。[提取四次张量](../../lean/SlabHeat3D/ReturnFourthSpace.lean)并用正密度把参考律下的等式提升为逐点等式。[完整分解](../../lean/SlabHeat3D/ReturnGrades.lean)验证该张量对所有四次 Wick 测试的正交条件。[代回原力和时钟](../../lean/SlabHeat3D/ReturnSplit.lean)得到
$$
 D_F-Q=\Pi_4^H D_F+S
$$
逐点成立，可以在真实 Gibbs 和原温差源中读取。未对未知的真实高阶传播作谐替换。

**代回两个原积分。** 记
$$
 H_n=\int b(\eta)\mathcal R_n(F;\eta)\,d\eta,\qquad
 C_n=\int b(\eta)[\mathcal Q_n(A_3 f_\eta),S_\eta]\,d\eta .
$$
[频率误差](../../lean/SlabHeat3D/ReturnIntegralError.lean)乘上[原外系数](../../lean/SlabHeat3D/WeightedReturn.lean)后仍趋零，因为 $n\epsilon_n^2\to\ell$。[两类原命题](../../lean/SlabHeat3D/PhysicalWeightedReturn.lean)分别给出两项可积，且在各自的输入和权下有
$$
 L_{\rm mid}=\epsilon_n^2(n+1)(H_n-C_n)+o(1),\qquad
 \int_0^{\ell B}\psi(t)(g,h_n(t)-h_0(t))_X\,dt
 =\epsilon_n^2 n(H_n-C_n)+o(1).
$$
左侧在 Lean 中分别使用原中窗差和原波包响应读数。端面保留 (88) 的移动权，波包保留同一个 $\psi$ 的 Fourier 反演。$H_n$ 中的四、六次之和作为整体可积。[物理命题检查](../../lean/PhysicalStatementChecks.lean)展开了六次标签、四次正交条件、真实配对和两个外系数。

**当时余项。** [R13 §5](../rounds/ROUND13_WEAK_TRANSPORT.md#L104-L137) 还要对 $C_n$ 用 [R12 (106)、(107)](../rounds/ROUND12_TRUE_QUADRATIC.md#L110-L121)。波包由 $k_\psi(a+b/\ell)$ 分部积分得到 $\mathcal K h_n$。端面由[三角核](../rounds/ROUND12_TRUE_QUADRATIC.md#L130-L144)得到含 $\ell$ 的 $p$。这两个响应配对及 (116)、(117) 仍待验证，真实四、六次返回的消失也未证明。

## R12 真实响应与时间增量

① 的直接调用处是 [R13 §5](../rounds/ROUND13_WEAK_TRANSPORT.md#L104-L137)。此前已把两类 (112) 化成四、六次返回减碰撞读数。现在可在两式中用同一条真实响应读取碰撞项。

**(106) 和 (107)。** 固定板和单位窗，在两个观察时刻之间用 [(102) 的原区间估计](../../lean/SlabHeat3D/ResponseSourceGap.lean)。对 $0\le c\le b$，微观区间是 $[nc/\ell,nb/\ell]$。源增量的二次矩至多为端面面积乘区间长度。[真实 Gibbs 配对](../../lean/SlabHeat3D/ResponseReadGap.lean)保留动量反演和 $1/V$，两端都可换成真实中心化。接 (103) 的整块估计和[原帧量化](../../lean/SlabHeat3D/ResponseSymbol.lean)的归一化 HS 界，得到[线性泛函增量](../../lean/SlabHeat3D/ResponseFormGap.lean)。由 [Riesz 表示](../../lean/SlabHeat3D/ResponseVector.lean)并对表示向量取共轭，得到原文的复双线性配对
$$
 (f,h_n(b))_X=V^{-1}\int \mathcal Q_n(f)(\Theta x)
    \left(\int_0^{nb/\ell}P_t\sigma(x)\,dt\right)d\mu(x),\qquad
 h_n(0)=0,\qquad
 \|h_n(b)-h_n(c)\|_2\le C_{\nu,\ell}\sqrt{|b-c|}.
$$
这里 $\mu$ 是原板的真实 Gibbs 测度。符号配对用 $dX\,dk$。常数与板尺寸、允许的耦合和单位窗无关。Lean 为定义全实轴函数，在负时间沿用零时刻值。原式和导数结论只用非负时间。

固定板时，[有限槽的连续泛函](../../lean/SlabHeat3D/ResponseRateDual.lean)通过[实线性 Riesz 映射](../../lean/SlabHeat3D/ResponseRiesz.lean)给出[连续范数导数](../../lean/SlabHeat3D/ResponseDerivative.lean)，零点取右导数。未使用导数的尺寸一致界。[时钟换元](../../lean/SlabHeat3D/ResponseClock.lean)保留导数中的 $n/\ell$。于是对任意联合符号有
$$
 [\mathcal Q_n(f),S_\eta]
   =\int_0^{\ell B}e^{i\eta b/\ell}(f,h'_n(b))_X\,db.
$$
[原波包测试](../../lean/SlabHeat3D/ResponsePacket.lean)的左槽也已识别为同一 $h_n$ 的读数。[逐板等式](../../lean/SlabHeat3D/ResponseTransform.lean)和[代回](../../lean/SlabHeat3D/ResponseReturn.lean)用于[两类原积分](../../lean/SlabHeat3D/PhysicalResponseReturn.lean)。波包保留 $\epsilon_n^2 n$，端面保留 $\epsilon_n^2(n+1)$，括号内均为四、六次返回减上述碰撞读数的加权积分。

**(116) 的核计算。** 若 $Y$ 在 $(0,B]$ 上可积，取 $z_\eta^Y=\int_0^B e^{i\eta a}Y(a)\,da$。由[频率泛函界](../../lean/SlabHeat3D/ResponseFourierDual.lean)可在 Bochner 积分中换序。[频率平均和分部积分](../../lean/SlabHeat3D/ResponseTimeKernel.lean)使用两个正相位，得到 $k_\psi(a+b/\ell)$。右端由支撑消失，左端由 $h_n(0)=0$ 消失。将[固定传播时间等式](../../lean/SlabHeat3D/ResponseShift.lean)对 $a$ 积分，得[双时间公式](../../lean/SlabHeat3D/ResponsePacketKernel.lean)
$$
 \int\beta_\psi(\eta)[\mathcal Q_n(z_\eta^Y),S_\eta]\,d\eta
 =\int_0^B da\int_0^{\ell B}\psi(\ell a+b)(Y(a),h_n(b))_X\,db .
$$

**当时余项。** 这里的 $Y$ 尚须按 (113) 取成 $A_3 V_0(\ell a)g$，并在联合空间证明 $z_\eta^Y$ 就是已代回的逐位置碰撞符号。还须限制到 R13 的镜像奇、横向反射偶测试空间，移槽并用 $\epsilon_n^2 n/\ell\to1$ 和 (107) 接 $\mathcal K h_n$。端面按 [R12 §6 第三项](../rounds/ROUND12_TRUE_QUADRATIC.md#L130-L144)处理移动权、撞击测度和三角核，接带 $\ell$ 的 $p$。两条弱方程与后面的真实高阶返回估计仍待证。

## R13 原反射射线代入弱方程

① 本轮直接调用 [R13 (113)](../rounds/ROUND13_WEAK_TRANSPORT.md#L52-L59)、[R12 (107)](../rounds/ROUND12_TRUE_QUADRATIC.md#L116-L121) 和 [R13 (116) 下方的计算](../rounds/ROUND13_WEAK_TRANSPORT.md#L104-L124)。沿用上轮的真实 $h_n$。以下用 $V_0$ 记原文给出的正向终点公式。它与齐次反射输运的伴随关系仍须验证。

**逐位置作用。** [截面可测性](../../lean/SlabHeat3D/RaySections.lean)和 [Fubini 等距同构](../../lean/SlabHeat3D/WaveSlices.lean)把联合空间精确写成
$$
 L^2(dX\,dk)\simeq L^2(dX;L^2(dk)).
$$
对可积平方的联合代表，几乎处处的截面属于波数空间。到稠密列的距离平方由截面积分给出可测性。满射性由位置指示函数乘波数向量、加法和闭值域得到。[联合算子](../../lean/SlabHeat3D/JointCollision.lean)在此同构下逐位置使用原来的有界碰撞算子。已证其取值与 (115) 留下的逐位置条件等价。[共振双线性形式的对称性](../../lean/SlabHeat3D/JointCollisionPair.lean)给出 $(A_3 f,y)_X=(f,A_3 y)_X$，没有额外共轭。

**(113) 的代入。** [正向射线](../../lean/SlabHeat3D/ForwardRay.lean)用可测法向角代表、原撞墙次数 $j$、末端位置和反射后的波数读取 $g$，乘能量权 $R^j$。恰好撞墙时沿用出射段约定。[联合可积性](../../lean/SlabHeat3D/ForwardClass.lean)由非掠射满测集上的统一界给出。[对联合测试换序](../../lean/SlabHeat3D/RaySectionIntegral.lean)后，原矩阵极限的频率符号在联合空间等于 (113) 的 Bochner 积分。于是[原逐位置碰撞读数](../../lean/SlabHeat3D/ForwardCollision.lean)满足
$$
 z_\eta=\int_0^B e^{i\eta a} A_3 V_0(\ell a)g\,da .
$$
该等式对每个频率成立，故[上轮双时间核](../../lean/SlabHeat3D/ForwardPacketKernel.lean)现已用于实际输入。

**时间和外系数。** [换元](../../lean/SlabHeat3D/PacketTimeScale.lean)取 $w=\ell a$。由 (107)，$\sup_{0\le b\le\ell B}\|h_n(b)\|_2\le C_{\nu,\ell}\sqrt{\ell B}$。结合 $\psi$ 的紧区间界和 $A_3 V_0(\ell a)g$ 的时间可积性，原双积分在尺寸上一致有界。因此[将 $\epsilon_n^2 n$ 换成 $\ell$](../../lean/SlabHeat3D/PacketTimeLimit.lean)只引入趋零误差。保留 $dX\,dk$。移过 $A_3$ 后，按 $t=w+b$ [核对可积性](../../lean/SlabHeat3D/PacketLagPair.lean)并[交换时间积分](../../lean/SlabHeat3D/PacketLagChange.lean)。两个多出的三角区域分别由 $h_n(0)=0$ 和 $\psi$ 的支撑消去。[合并原测试](../../lean/SlabHeat3D/ForwardLagRead.lean)后得到
$$
 \int_0^{\ell B}\psi(t)\left[
 (g,h_n(t)-h_0(t))_X+
 \int_0^t (V_0(w)g,A_3 h_n(t-w))_X\,dw
 \right]dt
 =\epsilon_n^2 n\int\beta_\psi(\eta)\mathcal R_n(F_g;\eta)\,d\eta+o(1).
$$
[机器命题](../../lean/SlabHeat3D/PhysicalForwardReturn.lean)保留原窗、尺度和横向尺寸条件。对固定测试及任意正容差，沿允许序列最终误差小于该容差。右侧保留 (110) 的四、六次投影、动量反演、真实源与体积除数。[独立检查](../../lean/PhysicalStatementChecks.lean)展开了这些读数和时间积分。

**当时余项。** 上式仍把正向传播放在测试槽。须证明它是 [R1 原齐次反射输运](../rounds/ROUND1_CROSSING.md#L154-L155)的伴随，核对 [R13 指定的对称闭子空间](../rounds/ROUND13_WEAK_TRANSPORT.md#L29)和响应投影，再把时间积分写成 $\mathcal K h_n$。尚未证明 (116) 的完整算子形式、(117) 的端面核或高阶返回消失。

## R13 反射输运伴随与时空弱式

① 本轮完成 [R13 §2](../rounds/ROUND13_WEAK_TRANSPORT.md#L52-L59) 的伴随识别和 [(116) 最后的移槽](../rounds/ROUND13_WEAK_TRANSPORT.md#L104-L124)。先在 $H=L^2(dX\,dk)$ 上计算。保留 $X=x/\ell$、原归一化波数测度和 $a=w/\ell$。下式中的 $h_n$ 暂取全空间响应。

**同一条特征线。** 按 [R1 齐次反射输运](../rounds/ROUND1_CROSSING.md#L154-L155)，[正反射线](../../lean/SlabHeat3D/SlabRay.lean)沿用原来的段号、终点和能量权 $R^j$。[段号及终点联合可测](../../lean/SlabHeat3D/SlabRayMeas.lean)。固定 $a\ge0$，从终点按相反方向走相同时间，[几乎处处返回起点](../../lean/SlabHeat3D/SlabRayReverse.lean)，撞墙次数与能量权不变。固定 $j$ 的[仿射位置变换和法向波数反射](../../lean/SlabHeat3D/SlabLegLaw.lean)保持整条位置轴上的乘积测度。回到板内，将目标集按反走时的次数分拆。各段的原像由相应整轴变换的原像覆盖，目标分块互不相交，故推前测度至多为原测度。两者总质量相等，得到[板内无权射线保测](../../lean/SlabHeat3D/SlabRayLaw.lean)。

乘 $0\le R^j\le1$ 得到[两个方向的收缩](../../lean/SlabHeat3D/RayTransport.lean)。变元替换和反走时权重相同给出[伴随与双线性等式](../../lean/SlabHeat3D/RayAdjoint.lean)
$$
 V_0(w)=U_0(w)^*,\qquad (V_0(w)g,z)_X=(g,U_0(w)z)_X .
$$
第二式直接使用原文的复双线性延拓。固定时刻的端点由保测性知几乎处处在板内，因而[局部段号固定](../../lean/SlabHeat3D/RayTimeLeg.lean)。先对[有界连续函数](../../lean/SlabHeat3D/RayTimeBounded.lean)用支配收敛，再用稠密性和收缩得到[强连续性](../../lean/SlabHeat3D/RayStrongContinuity.lean)。Lean 将负的历时参数延拓为零时刻的取值，所有物理积分只读非负历时。

**代回原式。** 对连续的实际响应，[时间积分](../../lean/SlabHeat3D/SlabVolterra.lean)在 $H$ 中给出
$$
 (\mathcal K h_n)(t)=\int_0^t U_0(w)A_3 h_n(t-w)\,dw .
$$
[零碰撞项](../../lean/SlabHeat3D/ZeroCollisionVector.lean)仍按 $x=\ell X$ 读取原反向撞击累积。三项均在 $L^2((0,\ell B);H)$ 中。[时空配对](../../lean/SlabHeat3D/SlabTimePair.lean)用 $(0,\ell B]$，单点不影响积分。[逐项代回](../../lean/SlabHeat3D/SlabWeakPair.lean)后，[机器命题](../../lean/SlabHeat3D/PhysicalWeakReturn.lean)给出
$$
 (\psi g,(I+\mathcal K)h_n-h_0)_{L^2((0,\ell B);H)}
 =\epsilon_n^2 n\int \beta_\psi(\eta)\mathcal R_n(F_g;\eta)\,d\eta+o(1).
$$
对每个连续镜像奇符号和原时间测试，沿允许序列，误差最终小于任给正数。[独立检查](../../lean/PhysicalStatementChecks.lean)展开能量权、双线性移槽、零碰撞、卷积和原返回积分，保留动量反演、Gibbs 测度及体积除数。右侧的返回仍在。

**当时余项。** [原文](../rounds/ROUND13_WEAK_TRANSPORT.md#L29)取镜像奇、横向各反射偶的光滑测试闭包 $\mathscr X$，随后在 $\mathscr Y=L^2((0,\ell B);\mathscr X)$ 使用 (118)–(119)。须识别该闭包，核对输运、$h_0$ 的对称性和 [R12 所用的共振共同反射不变性](../rounds/ROUND12_TRUE_QUADRATIC.md#L102-L106)，证明投影可移过 $A_3$ 和输运。上式尚未给出一般时空输入的逆算子，也未给出 [(117) 端面权](../rounds/ROUND13_WEAK_TRANSPORT.md#L126-L137)。后者仍按 [R12 的原三角核](../rounds/ROUND12_TRUE_QUADRATIC.md#L138-L144)处理，保留从 $dx$ 换到 $dX$ 的 $\ell$。

## R13 对称空间与响应投影

① 本轮完成 [R13 (116)](../rounds/ROUND13_WEAK_TRANSPORT.md#L104-L124) 对[原测试空间](../rounds/ROUND13_WEAK_TRANSPORT.md#L29)的要求。记 $H=L^2(dX\,dk)$，$P$ 为到 $\mathscr X$ 的正交投影。以下 $h_n$ 表示全空间响应，原文只读 $P h_n$。

**共同反射。** 按 [R12 §5](../rounds/ROUND12_TRUE_QUADRATIC.md#L102-L106)，[三个反射](../../lean/SlabHeat3D/SlabAxes.lean)分别为 $(X,k_1)\mapsto(1-X,-k_1)$、$k_2\mapsto-k_2$、$k_3\mapsto-k_3$。[共振测度](../../lean/SlabHeat3D/AxisResonance.lean)中三个自由波数同时作相同反射，动量约束给出的第四个波数也作该反射。频率不变，故正宽密度与归一化 Haar 乘积测度均不变。连续推前保持已证的有限测度弱极限，得到原正则共振测度的不变性。[原双线性碰撞形式](../../lean/SlabHeat3D/AxisCollision.lean)因此给出波数算子与反射交换，逐位置作用后同样成立。

**墙与投影。** [原射线](../../lean/SlabHeat3D/AxisRay.lean)在镜像下交换每次所撞的墙，撞击时间、次数和能量权不变，带号源变号。两个横向反射分别保持源。[输运与零碰撞项](../../lean/SlabHeat3D/AxisTransport.lean)据此满足原对称关系。[三个拉回](../../lean/SlabHeat3D/AxisPull.lean)是互相交换的等距对合。[正交投影](../../lean/SlabHeat3D/SlabProjection.lean)等于镜像取奇和两横向各取偶的复合。该空间对复共轭封闭，故原双线性配对也能移过投影。

**光滑闭包。** 按 [R13 §6](../rounds/ROUND13_WEAK_TRANSPORT.md#L139-L151) 将已有的四变量三角多项式逼近经帧等距映射读回 $H$，再[逐点投影](../../lean/SlabHeat3D/ParitySymbols.lean)。[投影后的多项式](../../lean/SlabHeat3D/SmoothParity.lean)在真实角变量的提升下光滑，在紧板上有界，并稠密于整个对称子空间。反向包含由逐点对称和闭性给出。故该空间恰为 $\mathscr X$。这一步处理空间变量，(118) 的时间测试逼近尚待接入。

**代回。** [算子交换](../../lean/SlabHeat3D/ProjectedTransport.lean)和 $P h_0=h_0$ 给出
$$
 P\big(h_n(t)+(\mathcal K h_n)(t)-h_0(t)\big)
 =P h_n(t)+\int_0^t U_0(w)A_3 P h_n(t-w)\,dw-h_0(t).
$$
[投影后的响应](../../lean/SlabHeat3D/ParityResponse.lean)保留 (106) 的真实读数、固定板连续导数和 [(107)](../rounds/ROUND12_TRUE_QUADRATIC.md#L116-L121) 的原尺寸统一常数。没有使用尺寸一致的导数界。在[取值于该子空间的时空积分](../../lean/SlabHeat3D/ParityTime.lean)中，对原积测试 $\phi=\psi g$，[已证](../../lean/SlabHeat3D/PhysicalParityReturn.lean)
$$
 (\phi,(I+\mathcal K)P h_n-h_0)_{\mathscr Y}
 =\epsilon_n^2 n\int\beta_\psi(\eta)\mathcal R_n(F_g;\eta)\,d\eta+o(1).
$$
沿用上轮的半开时间窗，单点不影响积分。误差对每个固定测试沿允许序列趋零。[独立命题检查](../../lean/PhysicalStatementChecks.lean)分别写出三个反射、卷积内的投影和右侧原 Gibbs 积分。原四、六次返回没有消去。下一步由[端面频率式](../../lean/SlabHeat3D/PhysicalResponseReturn.lean)按 [R12 §6 第三项](../rounds/ROUND12_TRUE_QUADRATIC.md#L138-L144)计算 (117) 的三角核，再接 (118)–(119)。

**当时待接的 (117)。** 已有[角频率反演](../../lean/SlabHeat3D/FaceAngularInversion.lean)、[三角核分解](../../lean/SlabHeat3D/FaceRecordClock.lean)、[撞击读数的积分交换](../../lean/SlabHeat3D/SourceHitIntegral.lean)和[法向反演](../../lean/SlabHeat3D/FaceHistory.lean)。仍须把响应时刻 $b$ 的相位与正向撞击时刻 $d$ 的相位合并，在 $(d+b)/\ell$ 读取原核。再对固定板的 $dh_n(b)$ 分部积分并替换移动权，才得到原式中的 $p$。原返回前的 $\epsilon^2 N$ 保留。

## R13 端面三角核与真实响应

① 本轮完成 [R13 (117)](../rounds/ROUND13_WEAK_TRANSPORT.md#L126-L137)。起点为[原板端面频率式](../../lean/SlabHeat3D/PhysicalResponseReturn.lean)。记 $N=n+1$，$z=\alpha\epsilon_n^2$，$\rho_n(h)=(zn)^2h e^{-znh}$。位置仍用 $X=x/\ell$，积分测度为 $dX\,dk$。以下按 [R12 §6 第三项](../rounds/ROUND12_TRUE_QUADRATIC.md#L138-L144) 明列的指示函数分解先积 $dh_n$。

**先积频率。** 对撞击物理时刻 $d$ 和响应时刻 $b$，两个正相位相乘，在 $(d+b)/\ell$ 读取 (88)。令
$$
 W_n(t)=\int_\delta^B\frac{\rho_n(h)}{\ell h}{\bf1}_{t\le\ell h}\,dh .
$$
[权重](../../lean/SlabHeat3D/FaceTentWeight.lean)在 $h>0$ 上正是原系数，代码约去 $h$ 以便连续延拓到零。[三角核恒等式](../../lean/SlabHeat3D/FaceTailClock.lean)给出
$k_n((d+b)/\ell)=\int_0^{\ell B}W_n(r+b){\bf1}_{d\le r}\,dr$。
[法向反演](../../lean/SlabHeat3D/ForwardHistory.lean)把正向累计撞击识别为 $\vartheta h_0(r)$，保留每次撞击的符号和权重。它属于 $\mathscr X$，范数至多 $1/2$。[逐条射线反演](../../lean/SlabHeat3D/FaceShiftRead.lean)、[联合配对换序](../../lean/SlabHeat3D/FacePairRead.lean)和[固定板时间积分](../../lean/SlabHeat3D/FaceResponseClock.lean)将二次项写为含 $W_n(b+r)(A_3\vartheta h_0(r),h_n'(b))_X$ 的双积分。

**固定板等式。** [对指示函数积分](../../lean/SlabHeat3D/FacePrefix.lean)时，$r\le\ell h$ 给出 $h_n(\ell h-r)-h_n(0)$，其余为零。因 $h_n(0)=0$，没有端点余项。[三角区域换序](../../lean/SlabHeat3D/FaceTriangleSwap.lean)并取 $b=\ell h-r$，得到[精确的二次贡献](../../lean/SlabHeat3D/FaceTimeWindow.lean)
$$
 -\epsilon_n^2N\int_\delta^B\frac{\rho_n(h)}{\ell h}
 \int_0^{\ell h}(\vartheta h_0(\ell h-b),A_3h_n(b))_X\,db\,dh .
$$
此步只用逐板连续导数。

**尺寸极限和端面权。** [紧窗上系数一致收敛](../../lean/SlabHeat3D/FaceSlopeLimit.lean)，其中 $\epsilon_n^2N\to\ell$，$zn\to\alpha\ell$。由 (107) 得 $\|h_n(b)\|\le C_{\nu,\ell}\sqrt{\ell B}$，故[替换误差](../../lean/SlabHeat3D/FaceWindowLimit.lean)对所有满足该界的原响应趋零。将 $A_3$ 移到正向累计撞击后，[端面权](../../lean/SlabHeat3D/FaceWeight.lean)取值于 $\mathscr X$ 且在时间上平方可积。[换元](../../lean/SlabHeat3D/FaceWeightScale.lean) $y=\alpha\ell h$ 后已证原积分可积，且
$$
 p(b)=-\ell\int_{\alpha\delta\ell}^{\alpha B\ell}
 y e^{-y}\frac{{\bf1}_{b\le\tau}}{\tau} A_3\vartheta h_0(\tau-b)\,dy,
 \qquad \tau=y/\alpha .
$$
[时空配对](../../lean/SlabHeat3D/FaceWeightPair.lean)因此只读 (116) 的同一投影响应。回代得[原弱式](../../lean/SlabHeat3D/PhysicalFaceWeak.lean)
$$
 L_{\rm mid}=(p,h_n)_{\mathscr Y}
  +\epsilon_n^2 N\int b_n(\eta)\mathcal R_n(F_\partial;\eta)\,d\eta+o(1).
$$
[独立检查](../../lean/PhysicalStatementChecks.lean)展开固定板权、反演、时空积分及含动量反演和原体积除数的真实 Gibbs 返回。误差对任给正容差沿允许序列最终小于该容差。高阶返回前的 $\epsilon_n^2 N$ 未替换，也未证明该返回趋零。

**下游。** (116) 与 (117) 已可使用同一板、同一窗和同一响应。仍须按 [R13 (118)–(119)](../rounds/ROUND13_WEAK_TRANSPORT.md#L139-L168) 在整个时空空间构造预定伴随测试，按 [R1 (11)](../rounds/ROUND1_CROSSING.md#L154-L161) 识别目标，先对固定有限和合并两式，再撤去测试逼近。合并后的真实返回仍须另证。

## R13 预定伴随测试

**① 的本轮变化。** 对照 [R13 §§5–6](../rounds/ROUND13_WEAK_TRANSPORT.md#L104-L168)。令 $T=\ell B$，保留 $dX\,dk$ 的空间配对及其实双线性形式的复延拓。以下命题在原对称空间取值的 $\mathscr Y=L^2((0,T);\mathscr X)$ 上成立。

**时间平移与伴随。** [零延拓](../../lean/SlabHeat3D/WindowShift.lean)后，平移保持全线平方积分，限制回原窗是收缩。[空间因子](../../lean/SlabHeat3D/TimeFlight.lean)正向为 $U_0(w)A_3$，反向为 $A_3 V_0(w)$，其中原射线参数为 $w/\ell$。在非负时滞，二者保持原对称空间。将其作用在 $t-w$ 或 $t+w$ 的延拓值，[每个时滞的范数](../../lean/SlabHeat3D/LagSection.lean)至多为 $\|A_3\|\|f\|$。用到稠密序列的距离平方证明[强可测与可积](../../lean/SlabHeat3D/LagMeasurable.lean)，得到[时空算子](../../lean/SlabHeat3D/TimeVolterra.lean)。

[在任意可测时间子集上积分](../../lean/SlabHeat3D/WindowIntegral.lean)并用 [Fubini](../../lean/SlabHeat3D/TimeFubini.lean) 识别代表元，得到[原式的两个积分](../../lean/SlabHeat3D/TimeFields.lean)，几乎处处成立。正向上限为 $t$，反向上限为 $T-t$。由空间交换律与全线平移换元，[双线性配对](../../lean/SlabHeat3D/TimeDual.lean)满足[原伴随等式](../../lean/SlabHeat3D/TimeExchange.lean)。这一步没有给测试加复共轭。

**有序时间单纯形。** 设 $M=\|A_3\|$。若[剩余时间](../../lean/SlabHeat3D/LagRoom.lean)最多为 $r$，即正向输入支撑于 $T-t<r$ 或反向输入支撑于 $t\le r$，一次时滞 $w$ 后最多剩 $r-w$。当 $w\ge r$ 时该向量为零。把首个时滞积分移过其余 $j$ 次有界算子，[递推](../../lean/SlabHeat3D/TimeSimplex.lean)只需[原单纯形积分](../../lean/SlabHeat3D/OrderedLagVolume.lean)
$$
 \int_0^r \frac{((r-w)M)^j}{j!}M\|f\|\,dw
 =\frac{(rM)^{j+1}}{(j+1)!}\|f\|.
$$
取 $r=T$ 即得两方向的任意次幂界。与指数级数比较，[交错 Neumann 级数](../../lean/SlabHeat3D/TimeResolvent.lean)在算子范数下收敛并给出左右逆。无须 $TM<1$。

**代回原式。** [原弱向量](../../lean/SlabHeat3D/TimeWeak.lean)正是 $(I+\mathcal K)h_n-h_0$，其中 $h_n$ 与 (117) 完全相同。取原端面权 $p$，按 (118) 构造 $\phi_*$，令 $h_1=(I+\mathcal K)^{-1}h_0$。[消去恒等式](../../lean/SlabHeat3D/PrescribedTimeTest.lean)给出
$$
 (\phi_*,(I+\mathcal K)h_n-h_0)=(p,h_n)-(p,h_1).
$$
[独立命题检查](../../lean/PhysicalStatementChecks.lean)展开两方向的传播、配对、任意次幂界、求逆和代回。这里仅在时空配对中使用 $\phi_*$。[R1 (11)](../rounds/ROUND1_CROSSING.md#L154-L161) 的边界读数识别仍待证。真实微观返回只对固定光滑积测试已有 (116)，还须按 (119) 逼近、控制误差并保留 $n/N$。高阶返回的消去也仍待证。

## R1 出射浴读数与原中窗

**① 的本轮变化。** 按 [R1 (11)](../rounds/ROUND1_CROSSING.md#L146-L161) 在 [R13 (118)–(119)](../rounds/ROUND13_WEAK_TRANSPORT.md#L139-L168) 用到的 $a=1$ 证明。只用原反射输运、原碰撞算子和固定正厚度。沿原特征线求和，先积分浴观测时间。

**出射面与体积分。** 每个非掠射波数只在一面出射。[按波数选面](../../lean/SlabHeat3D/ExitWave.lean)等价于原来的两个半空间积分，左正右负。用 $X=x/\ell$、$v=|v_1|$、$d$ 表示起点到首面的无量纲距离。已有 $j$ 次反射后到达下一面的时间为 $r=\ell(d+j)/v$。[反向追踪](../../lean/SlabHeat3D/ExitGeometry.lean)恢复原位置和波数，保留 $R^j$。只去掉零测的掠射波和位置端点。[时钟换元](../../lean/SlabHeat3D/ExitClock.lean)给出 $v\,|dr|=\ell\,dX$，法向波数乘 $(-1)^j$ 保持 Haar 测度。[每次出射的权](../../lean/SlabHeat3D/ExitFlux.lean)换回板内是 $\eta_b(1-R)R^j/2$ 乘到时指示。

[联合可测性](../../lean/SlabHeat3D/ExitMeasurable.lean)、[逐段积分及绝对值换元](../../lean/SlabHeat3D/ExitIntegral.lean)、[撞击部分和](../../lean/SlabHeat3D/CellHitSeries.lean)及[可和性](../../lean/SlabHeat3D/CellHitIntegral.lean)给出全部反射的绝对积分上界 $\ell\int |f|\,dX\,dk/2$。这允许直接对任意空间二次可积输入求和。[积分 Green 公式](../../lean/SlabHeat3D/ReflectedBathGreen.lean)为
$$
 \int_0^t \mathcal B U_0(r)f\,dr
 =\ell\int h_0(\ell X,t,\vartheta k) f(X,k)\,dX\,dk .
$$
此处出射值用反射特征线定义，避免在零测的面上任意取体积等价类的值。

**同一驱动解。** [构造联合可测代表元](../../lean/SlabHeat3D/TimeSourceField.lean) $F(b,X,k)$，其截面几乎处处为 (118) 中 $A_3 h_1(b)$。沿同一个齐次反射路径积分 $F$ 并从 $h_0$ 扣除。[板内积分](../../lean/SlabHeat3D/BulkRayIntegral.lean)和[共同特征线](../../lean/SlabHeat3D/CommonCharacteristic.lean)证明它在板内就是 (118) 的解，在出射面给出[驱动迹](../../lean/SlabHeat3D/DrivenExit.lean)。两处都证明了所需时间可积性。[自由端面注入和浴读数](../../lean/SlabHeat3D/ExitBath.lean)保留原 $\eta_b/2$ 与 $|v_1|(1-R)$。

对在 $b$ 时刻加入的源，[平移](../../lean/SlabHeat3D/ExitDelay.lean)将剩余时窗送到 $(b,\tau]$。[延迟通量](../../lean/SlabHeat3D/DelayedExit.lean)由前述绝对积分界可积，先对浴观测时间积分再用 Green 公式。[R1 (11) 的实际调用](../../lean/SlabHeat3D/DrivenBathFormula.lean)得到
$$
 \bar J_0(\tau)-\bar J_1(\tau)
 =-\frac{\ell}{\tau}\int_0^\tau
 (\vartheta h_0(\tau-b),A_3 h_1(b))_{dX\,dk}\,db,
 \qquad 0<\tau\le\ell B .
$$
任取满足上述条件的 $F$，每个这样的终点给出相同的时间平均读数。

**接回 R13。** [中窗核可积性](../../lean/SlabHeat3D/BathWindowKernel.lean)只用 $h_1$ 在时空二次可积，不假定逐时连续。用碰撞交换律和[原窗换序](../../lean/SlabHeat3D/DrivenWindow.lean)得到
$$
 (p,h_1)=\int_{\alpha\delta\ell}^{\alpha B\ell}
 y e^{-y}(\bar J_0-\bar J_1)(y/\alpha)\,dy .
$$
[代回 (118)](../../lean/SlabHeat3D/PrescribedBath.lean)已将消去恒等式中的目标替换为这个浴读数。[独立检查](../../lean/PhysicalStatementChecks.lean)展开实际射线、体内碰撞源、出射迹、两面浴权、时间平均和中窗。尚须对固定光滑积测试有限和代入 (116)、(117)，按原次序得到 (119)，再处理真实高阶返回。这里的有效输运浴读数尚未证明等于原非线性板的微观极限。

## R13 固定测试与同号返回

**原文与用途。** [R13 §6 (119)](../rounds/ROUND13_WEAK_TRANSPORT.md#L139-L168) 消去未知的二次响应。后面的 [R14 (128)](../rounds/ROUND14_FOURTH_RETURN.md#L119-L137) 要分别估计端面和固定积测试的四阶返回，再对固定有限和合并。六阶仍用同一个真实温差源。

**逼近。** [积测试](../../lean/SlabHeat3D/FixedProduct.lean)取支撑紧含于 $(0,\ell B)$ 的光滑时间因子，空间因子复用 [R13 的投影多项式](../../lean/SlabHeat3D/SmoothParity.lean)。[稠密性](../../lean/SlabHeat3D/ProductDensity.lean)按原文的张量积论证补足。若时空向量与所有积测试正交，先对任意实光滑紧支时间函数积分，所得空间向量与全部投影多项式正交，故为零。光滑测试分离局部可积函数，端点零测，原向量为零。由此在整个对称空间中选有限和 $\phi_m\to\phi_*$。原文允许先截断级数。这里直接逼近 (118) 已构造的逆所给的向量，选列只依赖预定输运。

**替换。** [尺寸一致界](../../lean/SlabHeat3D/WeakSubstitution.lean)用 (107) 的 $h_n(0)=0$ 及半阶时间差界，得到投影后的响应由 $|C|\sqrt{\ell B}$ 逐时控制。取同一时间测度下的二次可积范数，再乘 $\|I+\mathcal K\|$、加 $\|h_0\|$，得到与尺寸无关的 $C_*$。因此
$$
 |(\phi_*-\phi_m,(I+\mathcal K)h_n-h_0)|
 \le C_*\|\phi_*-\phi_m\|_{\mathscr Y}.
$$
这一估计只作用于弱方程左侧。

**原输入。** [线性与投影唯一性](../../lean/SlabHeat3D/ReturnInput.lean)保留原力作用、谐传播和第二次力作用。两个二次投影的差与自身正交，用谐参考律的满支撑得到多项式逐点相同，因而可以在真实 Gibbs 配对中使用。[真实源读数](../../lean/SlabHeat3D/CombinedRead.lean)对这些输入复线性。[合并输入](../../lean/SlabHeat3D/TotalInput.lean)仍对称且镜像奇，直接满足 (110) 的四、六阶投影识别。

[固定测试](../../lean/SlabHeat3D/FixedReturn.lean)沿用 (116) 的 Schwartz 权及其半轴逆变换。对给定允许序列，一次选定所有积测试的权，随后对所有逼近指标和尺寸使用。权存在性的原证明在 [WeakSourceFrequency](../../lean/SlabHeat3D/WeakSourceFrequency.lean) 由时间测试构造。有限和只逐项使用固定测试的误差。按 [R1 的记号](../rounds/ROUND1_CROSSING.md#L17)，层数 $N=n+1$，横截面积 $D=M^2$。代入 (117) 得到
$$
 F^{\rm tot}_{m,n}=b_nF_\partial+\frac nN\sum_j\beta_{\psi_{mj}}F_{g_{mj}} .
$$
两项同号。[频率积分](../../lean/SlabHeat3D/ReturnWindowError.lean)中精确保留 $\epsilon^2N(n/N)=\epsilon^2n$。

**回到原板。** [逐板估计](../../lean/SlabHeat3D/PhysicalTotalReturn.lean)给出对每个固定 $m$、每个 $r>0$，所有充分大的尺寸上合并返回可积，且
$$
 \left|L_{\rm mid}-\langle\bar J_0-\bar J_1\rangle_{\rm win}
 -\epsilon^2 N\int\mathcal R_n(F^{\rm tot}_{m,n}(\eta);\eta)\,d\eta\right|
 < C_*\|\phi_*-\phi_m\|_{\mathscr Y}+r .
$$
[原次序的 (119)](../../lean/SlabHeat3D/MiddleReturnLimit.lean)先取尺寸上极限，再令 $m$ 增大。为在 Lean 中写全自然数序列，Hartree 小量条件以外的误差定义为零。同一定理证明充分大时该条件成立，并核对同一输入的投影与可积性。[独立命题检查](../../lean/PhysicalStatementChecks.lean)展开两类 Hessian、原频率、真实源和完整极限。仍缺返回本身趋零。此处未假定未知响应收敛，也未对高阶返回施加测试范数下一致有界的条件。

## R14 连通偶度图与相对位移

**调用。** [R13 (119)](../../lean/SlabHeat3D/MiddleReturnLimit.lean) 还含真实四、六阶返回。[R14 (120)](../rounds/ROUND14_FOURTH_RETURN.md#L16-L39) 用 [R11 第二、三节](../rounds/ROUND11_TWO_TIMES.md#L49-L69) 的相对位移展开和 Euler 回路体积估计，为 (121) 的真实源平均及 (128) 的四阶消去提供范数与协方差控制。本轮验证到一个连通分拆图的带号估计。

**回路。** 顶点集 $X$ 非空，边集 $E$ 独立编号，两端为 $a_e,b_e$。自环在度数中计两次，允许重边。连通性表示没有非空真子集对所有边封闭。[不重边的行走](../../lean/SlabHeat3D/EulerTrail.lean)可以在已访问顶点插入不相交的闭行走。[逐边删除](../../lean/SlabHeat3D/EulerExcursion.lean)保持剩余奇度只可能在起点与当前点。只要两点不同，当前点就还有可用边。取使用边数最多且余图为偶度的闭行走，若仍有可插入的回路即矛盾。连通性给出[经过全部边与顶点的回路](../../lean/SlabHeat3D/EulerCircuit.lean)，调用者无需另给回路。

**复制与取迹。** [标签操作](../../lean/SlabHeat3D/EulerRegister.lean)在基向量上记录每个顶点的空位或站点。第一次经过且还会重访时写入活动标签，再次经过要求相等，末次核对后清空。固定活动标签时，写入在通过核对的基向量上单射，所以复制和伴随核对均无额外范数代价。边矩阵只作用于活动标签，逆向通过时转置，保留复数符号。

[逐步乘积](../../lean/SlabHeat3D/EulerTransfer.lean)只在第一次经过时计顶点权。在回路任一切口，恰好在两边都出现的顶点有已存标签。[一致性等式](../../lean/SlabHeat3D/EulerLabels.lean)及[基向量展开](../../lean/SlabHeat3D/EulerExpansion.lean)证明，每次矩阵乘法的下一活动指标等于下一顶点的标签。起终存储全空，起终活动指标相等。逐项取迹恰好恢复原和。[R11 体积界](../../lean/SlabHeat3D/EulerVolume.lean)为
$$
 \left|\sum_{f:X\to\Lambda}\prod_{v\in X}w_v(f_v)
              \prod_{e\in E} A_e(f_{a_e},f_{b_e})\right|
 \le |\Lambda|\prod_v D_v\prod_e C_e ,
 \qquad |w_v|\le D_v,\quad \|A_e\|_{\rm op}\le C_e .
$$
唯一的 $|\Lambda|=(n+1)M^2$ 来自起点取迹，与原协方差分母相消。

**多点块。** 固定各腿的位置或动量分量，以第一次出现的站点为中心。法向用 $[-n,n]$ 的[带号位移](../../lean/SlabHeat3D/SlabOffsets.lean)，横向保留周期并用最短代表元计算距离。每个位移在任一端固定时，另一端至多有一个可能值。[越界行置零](../../lean/SlabHeat3D/OffsetRows.lean)的平移不增加矩阵算子范数。

对块权 $W(p,z)$ 记固定位移 $d$ 的系数为 $W_d(p)$。图估计需要
$$
 |W_d(p)|\le B(d)\quad\text{对所有中心 }p,\qquad \sum_d B(d)\le C .
$$
固定中心之后才估计绝对和，无法直接交换最大值和位移求和。[位移乘积界](../../lean/SlabHeat3D/OffsetWeight.lean)使用 (58) 的锚点指数衰减，给出共用的 $B(d)$。对[真实与谐累积量之差](../../lean/SlabHeat3D/CumulantOffsets.lean)，沿原 Hartree 插值微分一次。保留所有原腿的位移指数，只先求和新增插入点，再在单位插值区间上取差，得到带 $\epsilon$ 的同类界。两端分别识别为原 Gibbs 律和原 Hartree 谐律。

**回到未平移的单图。** [精确展开](../../lean/SlabHeat3D/OffsetExpansion.lean)先固定全部相对位移，连接多点块的行取相应平移。对每组位移先用带号体积界，再[对位移绝对求和](../../lean/SlabHeat3D/OffsetGraphBound.lean)。[逐因子替换](../../lean/SlabHeat3D/GraphReplacement.lean)和[图差值界](../../lean/SlabHeat3D/GraphDifference.lean)保留每一项的一处两态差。[实际坐标顶点](../../lean/SlabHeat3D/PhysicalVertex.lean)和[两态比较](../../lean/SlabHeat3D/VertexComparison.lean)允许各腿站点重合，普通顶点只带逐点权。

[单图定理](../../lean/SlabHeat3D/PhysicalGraphComparison.lean)对边矩阵两态范数至多 $C_e$、差至多 $\epsilon C_e$ 的图，记 $P$ 为各边的算子范数界、顶点权界和固定块阶数所需累积量常数的乘积，则
$$
 |Q_\mu|/|\Lambda|\le P,\qquad
 |Q_\mu-Q_H|/|\Lambda|\le (|X|+|E|)\epsilon P .
$$
[独立检查](../../lean/PhysicalStatementChecks.lean)展开原顶点求和、度数、法向位移、原坐标累积量和两态图和。上述 $X,E$ 与分量选择在 (120) 中按固定次数处理。

**尚缺的调用。** 还要把真实中心化配对逐项写成上述图，证明其连通性、偶度与实际边矩阵界，包括内部二点 $\Delta$ 和跨槽二点。再作用一次力时，要追踪微分边、三条位置腿的收缩和中心化去常数。完整 (120)、(121) 和 (128) 尚未由此得到。

下次从 [R11 第二节](../rounds/ROUND11_TWO_TIMES.md#L49-L53) 的两组生成函数比较系数。这里的 Wick 消去因子取谐律，联合矩取真实律。中心化只消去完全断开的分拆，故要求**至少一个块跨槽**，其余块可以留在同槽。已有 [two_slot_expansion](../../lean/SlabHeat3D/CrossLog.lean) 用同一律消去两槽的全部纯项，要求**每个块跨槽**。可复用有标号的子集乘法和矩与累积量互换，须另保留同槽累积量及内部二点修正。

## R14 中心化分拆与协方差

**本轮对应①。** [R14 (120)](../rounds/ROUND14_FOURTH_RETURN.md#L30-L39) 的协方差比较已在两个固定图输入上验证。下游 [R14 (121)](../rounds/ROUND14_FOURTH_RETURN.md#L41-L57) 要将短时平均的真实均方换成谐均方，因此需要两段时间的交叉项。这里允许两个不同图、任意两个有限次数、复系数与重复坐标。原文此处固定图和次数。R21 第二节另外控制随尺寸增长的最高次数。

**已证的式子。** [输入图](../../lean/SlabHeat3D/WickDiagrams.lean)有原顶点权、内部矩阵和挂在各顶点的未配行。在原位置、动量坐标中形成谐 Wick 张量 $Z_X,Z_Y$。两图各自连通，每个顶点的内部度数加未配腿数为偶数。以 $L\ge1$ 共界逐点权、内部矩阵及各行矩阵的位置和动量两部分，矩阵均取算子范数。可将任一给定界与 1 取最大值以容纳新增顶点的单位权。按 R14 单位弹簧参数，$V=(n+1)M^2$，$\nu>0$，$\epsilon\ge0$，$3\epsilon<\nu^4$。对 $\rho=\mu,H$ 记
$$
 Q_\rho=\rho(\overline{Z_X} Z_Y)-\overline{\rho(Z_X)}\,\rho(Z_Y).
$$
[wick_covariance_bound](../../lean/SlabHeat3D/WickCovarianceBound.lean) 证明
$$
 |Q_\mu/V|\le C,\qquad |(Q_\mu-Q_H)/V|\le\epsilon C'.
$$
$C,C'$ 是在固定分拆和位置、动量分量选择上的有限和，只依赖两个固定图的指标集、次数、$\nu,L$。两端的均值都实际扣除，单个图没有镜像奇性也适用。左槽取共轭，右槽保留原系数。R8 源配对的动量反演和双线性约定保持原样。

**[R11 第二节](../rounds/ROUND11_TWO_TIMES.md#L49-L53) 的两组生成函数。** 令 $m,h$ 为测量律和谐律的有标号矩，$S_Ah(s)=h(s\cap A)h(s\setminus A)$。用子集卷积作乘法，谐 Wick 的两组消去因子给出 $f=m/(S_Ah)$。只比较有限个标签的系数，无指数可积性前提。[取对数](../../lean/SlabHeat3D/CenteredPartitions.lean)后，跨槽块只读测量律累积量，同槽块还要减谐累积量。两槽均值之积恰为 $S_A f$。在 $f-S_Af$ 中，完全断开的分拆逐项抵消，留下**至少一个块跨槽**的分拆。其余块可以留在同槽。

[逐块规则](../../lean/SlabHeat3D/WickCovariance.lean)和[两种物理律](../../lean/SlabHeat3D/PhysicalWickBlocks.lean)用整体变号消去真实奇块，用谐线性累积量只剩二点的结论处理谐消去因子。同槽二点为 $\Delta$，跨槽二点为测量律协方差，较大偶块为测量律累积量。两态共用同一分拆集合，谐律下同槽二点和较大块为零。[有限复和的积分](../../lean/SlabHeat3D/TensorCentering.lean)保留共轭、乘积和两端均值的可积性。[张量展开](../../lean/SlabHeat3D/TensorPartitions.lean)使用现有 `energyAppellTensor`，两槽各有独立标签。

**生成图和体积归一化。** [二点块直接连边](../../lean/SlabHeat3D/PartitionEdges.lean)，每个较大块添一个顶点。原顶点度数恰为内部度数加原未配腿数，新顶点度数恰为块大小，自环计两个端点。[连通性](../../lean/SlabHeat3D/PartitionConnection.lean)由两张原图各自连通、至少一个混合块连接两侧、其余新增顶点均有附着边得到。没有要求每个块都跨槽。

[按块重排站点](../../lean/SlabHeat3D/BlockLabels.lean)是双射。二点保留两个站点，高阶块[选择一个中心](../../lean/SlabHeat3D/DiagramSites.lean)并保存每条其余腿的站点。选择只改变编号。[站点和](../../lean/SlabHeat3D/DiagramSummation.lean)把二点的两个指标移到内层，[收缩成矩阵](../../lean/SlabHeat3D/PairContractionSum.lean)后保留对角项和重边。[顶点系数](../../lean/SlabHeat3D/DiagramWeights.lean)逐项等于实际坐标累积量。由此得到[原和与图和相等](../../lean/SlabHeat3D/SitePartitionGraph.lean)，再按[两图协方差](../../lean/SlabHeat3D/DiagramCovariance.lean)接上轮 Euler 体积界。取迹只付一次 $V$。

**二点矩阵。** [原位置、动量行](../../lean/SlabHeat3D/PhysicalPairRows.lean)通过逆能量坐标代入已证的 [R10 (84)](../rounds/ROUND10_LONG_STATIC.md#L41-L51) 自洽估计。保留 $\|\Delta\|_{\rm op}=O(\epsilon^2)$ 在每种分量块上的强度，再由 $3\epsilon<\nu^4$ 取得 (120) 所需的 $O(\epsilon)$。若两条行是 $L_1,L_2$，二点矩阵是 $K$，则[收缩边](../../lean/SlabHeat3D/PairOperator.lean)为 $L_1 K L_2^T$。左图共轭已作用于行系数。两态的[收缩边差](../../lean/SlabHeat3D/PairMatrixComparison.lean)均由同一 $\Delta$ 控制。[全部边的界](../../lean/SlabHeat3D/DiagramBounds.lean)只需原图输入界，不另假设分拆后矩阵有界。[命题核对](../../lean/PhysicalStatementChecks.lean)中两个常数的存在量词位于尺寸、耦合和两项测试之前。

**尚缺的调用。** 还须把两段 $P_t^H$ 在原输入上识别为未配行右乘 $E(t)$，验证同一输入界与时间无关。对 $B P_t^H Z$ 须保留动量微分边、新增三条位置腿及其与剩余腿的全部谐收缩。固定有限和使用中心化，镜像奇性在总和上去均值，才能回到 (120) 的两个原范数。完整 (120)、(121) 和四阶消去 (128) 仍待证。

**下一步可直接复用的原证明。** [harmonic_wick_transition](../../lean/SlabHeat3D/ConditionalWick.lean#L53) 已在每个初态上证明任意次数的谐 Wick 传播，系数用[能量坐标](../../lean/SlabHeat3D/CoefficientKernel.lean#L45-L55)。这里的图以原坐标读出。须对同一谐律逐腿接上[坐标变换](../../lean/SlabHeat3D/EnergyAppell.lean#L32)及其逆向，核对行右乘与系数转置的方向。正向、逆向和中间演化的整块范数分别已有 [physical_chart_bound](../../lean/SlabHeat3D/EnergyChartMatrix.lean#L41)、[inverse_chart_bound](../../lean/SlabHeat3D/TwoLegBound.lean#L31) 和 [coefficient_array_contract](../../lean/SlabHeat3D/CoefficientKernel.lean#L45)。剩下的接合要保留原图顶点求和和固定次数下的整块行界。

## R14 两时间传播与镜像去均值

[R14 (120)](../rounds/ROUND14_FOURTH_RETURN.md#L30-L39) 允许两段时间独立，图和次数在取尺寸极限前固定。取 $\nu>0$、$0\le\epsilon$、$3\epsilon<\nu^4$，原权、边矩阵和行的分量块共用上界 $L\ge1$。固定有限和允许不同项有不同的次数、顶点和边。以下常数只依赖这些固定指标、$\nu,L$。随板尺寸增长的次数仍用 R21 第二节的统一估计。

**原行怎样传播。** 令 $D$ 为能量坐标变换，$S(t)$ 为能量坐标中的谐演化。[原物理基列](../../lean/SlabHeat3D/PhysicalEvolution.lean)给出 $E(t)=D^{-1}S(t)D$。[坐标变换](../../lean/SlabHeat3D/DiagramChart.lean)始终保持同一谐 Wick 减项。把[各行右乘](../../lean/SlabHeat3D/DiagramRows.lean)展开后，已有的浴条件平均给出[逐初态恒等式](../../lean/SlabHeat3D/DiagramTransition.lean)。每条未配行变成 $vE(t)$，所有顶点权和内部边不变。由能量收缩和正逆坐标界得到整块算子界。将输入列按位置、动量零延拓再限制到输出分量，得到[传播后的共同行界](../../lean/SlabHeat3D/DiagramColumnBound.lean)，与时间和尺寸无关。

**两态比较。** 对任意 $t,t'\ge0$，将上述两组行代入[静态比较](../../lean/SlabHeat3D/WickCovarianceBound.lean)，得到[两图的估计](../../lean/SlabHeat3D/TwoTimeWick.lean)。写 $F=P_t^H Z$、$G=P_{t'}^H Y$。[有限和的证明](../../lean/SlabHeat3D/WickSumBounds.lean)保留不同图之间的交叉项，第一槽取复共轭。两种律分别减去各自的均值乘积，得

$$
 V^{-1}|\operatorname{Cov}_\mu(F,G)|\le C,\qquad
 V^{-1}|\operatorname{Cov}_\mu(F,G)-\operatorname{Cov}_H(F,G)|\le C'\epsilon .
$$

这一步不需要奇性，取 $Y=Z$ 即为 (120) 第二式。它给出 [(121)](../rounds/ROUND14_FOURTH_RETURN.md#L41-L57) 中两时间积分所需的逐时误差。

**总和去均值。** [谐传播与反射交换](../../lean/SlabHeat3D/MirrorWickTransition.lean)，故只要 $Z$ 的总和镜像奇，$F$ 也镜像奇。取 $G=F$，由真实 Gibbs 反射不变性，[真实均值为零](../../lean/SlabHeat3D/FiniteWickCentering.lean)。于是 $F\in L^2(\mu)$ 且 $\|F\|_*^2=V^{-1}\int |F|^2\,d\mu\le C$。[原命题检查](../../lean/PhysicalStatementChecks.lean)直接展开浴平均、两态均值和平方根内的体积因子，常数在尺寸、耦合、两段时间和输入系数之前选定。

**第一式还缺力项。** 已证 [$BF$ 仍镜像奇](../../lean/SlabHeat3D/WickSumTransition.lean)。还须按原文写出动量微分边及新增三条位置腿与原剩余腿的谐收缩，证明每项的图条件和共同界。三条全收缩时仍保留微分边。中心化消去常数后才可用总和奇性得到 $\|BF\|_*$ 一致界。(121) 的生成元误差和短时平均尚待接入。

下一步在[原算子](../../lean/SlabHeat3D/HartreePerturbation.lean#L19-L22)中保留符号。若一项的未配行为 $v_i$，尚须把
$B=-\sum_l :q_l^3:_H\,\partial_{p_l}$
代入图和。对每个被微分的标号 $i$，边系数应为 $v_i(p_l)$。若新增位置腿与原剩余标号 $j$ 收缩，另得 $(v_j\Sigma P_q^T)_l$。同一个位置出现多次仍须区分标号。[逐标号方向导数](../../lean/SlabHeat3D/AppellDirection.lean#L49)允许保留这一求和。[能量坐标的插入公式](../../lean/SlabHeat3D/HarmonicCreation.lean#L28)中配对核是单位阵，回到物理坐标时须恢复 $\Sigma$，并消去三条新增腿内部的配对。这里列出的是尚待接合的公式。

## R14 力项与完整的 (120)

[原文第一节](../rounds/ROUND14_FOURTH_RETURN.md#L30-L39)的剩余项是未乘 $\epsilon$ 的 $B P_t^H Z$。现在 [r14_120](../../lean/SlabHeat3D/FourthReturnBounds.lean) 同时给出两项的真实 $L^2$ 可积性和

$$
 \|P_t^H Z\|_*+\|B P_t^H Z\|_*\le C,\qquad
 V^{-1}\left|\operatorname{Cov}_\mu(P_t^H Z,P_{t'}^H Z)
 -\operatorname{Cov}_H(P_t^H Z,P_{t'}^H Z)\right|\le C\epsilon .
$$

固定有限和的各图可有不同次数。常数只依赖固定指标、$\nu>0$ 和共同输入界 $L\ge1$，适用于任意板、$0\le\epsilon$ 且 $3\epsilon<\nu^4$、任意 $t,t'\ge0$ 和满足原图条件的系数。第一式只需总和镜像奇。第二式对不同输入及无奇性情形仍有[上轮的两输入估计](../../lean/SlabHeat3D/WickSumBounds.lean)，第一槽取复共轭。

**动量微分。** 取 $F=P_t^H Z$。谐传播已吸收到各未配行。由[原算子](../../lean/SlabHeat3D/HartreePerturbation.lean#L19-L22)，

$$
 -BF=\sum_l (q_l^3-3c_lq_l)\,\partial_{p_l} F,\qquad c_l=\Sigma_{q_l q_l}.
$$

[逐标号求导](../../lean/SlabHeat3D/LabelledRemoval.lean)允许同一坐标重复出现。移走第 $r$ 条腿时保留余腿各自的行，动量列 $v_r(p_l)$ 成为连到新顶点 $l$ 的边。[固定顶点标签的等式](../../lean/SlabHeat3D/ForceAtoms.lean)先对原坐标求和，再将 $l$ 纳入顶点求和。零次输入的导数为零。

**三条位置腿的谐 Wick 乘积。** 写 $D_l$ 为沿 $\Sigma P_q^T e_l$ 的方向导数，$A_l=q_l-D_l$。由谐分部和带标号归一化，[物理坐标插入式](../../lean/SlabHeat3D/PhysicalInsertion.lean)表明 $A_l$ 在原 Wick 张量中[添一条未配位置腿](../../lean/SlabHeat3D/LabelledPosition.lean)。$D_l$ 则移去一个旧标号 $j$，添边 $(v_j\Sigma P_q^T)_l$。由 $D_l A_l=A_lD_l+c_l$ 与原自洽方差，[三次乘积](../../lean/SlabHeat3D/NormalCubic.lean)正好是

$$
 q_l^3-3c_lq_l=A_l^3+3A_l^2D_l+3A_lD_l^2+D_l^3 .
$$

右侧各项先收缩，再添未配腿。内部配对由 $3c_lq_l$ 消去。[逐项展开](../../lean/SlabHeat3D/ForceBranches.lean)中每次收缩都对剩余标号求和，故同坐标的不同标号也保留全部重数。[原力等式](../../lean/SlabHeat3D/ForceExpansion.lean)保留负号。

**图条件和尺寸一致性。** 在[图的度数](../../lean/SlabHeat3D/ForceGraphs.lean)中先将待处理的位置腿都记在新顶点。该点起初有一条微分边和三条待处理腿。每次收缩将两端各一条腿替成一条边，未配时直接保留位置腿，因而最终各点偶度。动量微分边始终在，三条全收缩时新顶点仍与原图相连。[边矩阵界](../../lean/SlabHeat3D/ForceGraphBounds.lean)使用原动量列、位置单位行及谐二点矩阵的整块算子界。

[固定有限和](../../lean/SlabHeat3D/FixedGraphSums.lean)将图的指标与界放在变化参数之外。[按剩余腿展开](../../lean/SlabHeat3D/ExpandedBranches.lean)与[实际传播](../../lean/SlabHeat3D/PropagatedForce.lean)证明原输入满足这一表示。所有随板变化的站点求和均留在图内。[中心化估计](../../lean/SlabHeat3D/ExpandedPower.lean)保留所有交叉项，常数项自动消失，最后只用总和的镜像奇性消去真实均值。由此得到第一式的力项界。[独立命题检查](../../lean/PhysicalStatementChecks.lean)展开实际浴平均、力的符号和重数、三条全收缩后微分边的端点与列，以及两个平方根内各自唯一的体积因子。

**下一次调用。** [R14 (121)](../rounds/ROUND14_FOURTH_RETURN.md#L41-L57) 需在 $1\le R\le T$ 时将真实源配对中的测试换成短时谐平均，误差为 $O(R(\epsilon+N^{-1/2}+|\xi|))$。均方比较还要对两段时间积分。谐均方的 $O(1/R)$ 需要按原顺序连接余腿，并在平稳谐路径的未对称张量中保留三条指定腿。上述步骤和 [R14 第三节](../rounds/ROUND14_FOURTH_RETURN.md#L59-L82) 对具体输入的应用仍待验证。

接 (121) 第一段时可复用[真实源分部式](../../lean/SlabHeat3D/SourceReadTime.lean#L75)、[源配对范数界](../../lean/SlabHeat3D/OscillatorySource.lean#L51)和[端点源二次矩](../../lean/SlabHeat3D/SourcePower.lean#L33-L46)。写 $F_t=P_t^H Z$。分部式保留 $T$ 与零时两个端点及 $-i\xi$ 项。结合 $L_H=L-\epsilon B$，待接的逐时界为

$$
 |[L_H F_t,S_\eta]|\le C\left(\frac{2}{\sqrt{n+1}}+
 (|\xi|+\epsilon)\sqrt{\frac{T}{n+1}}\right).
$$

其中 $n+1$ 来自原板体积除以端面面积。还要验证在真实源配对下对谐传播时间求导和积分的交换，再代入 $T=Bn$。这里的 $B$ 在 $T=Bn$ 中表示固定时间窗参数，在 $L_H=L-\epsilon B$ 中表示力算子。

## R14 短时平均与无偏移三条位置腿

[R14 第二节 (121)](../rounds/ROUND14_FOURTH_RETURN.md#L41-L57) 用于[第三节的真实四阶返回](../rounds/ROUND14_FOURTH_RETURN.md#L59-L82)。这里 $N=n+1$，$V=NM^2$，$T=\beta n$。在 $n\le AM$、$1\le R\le T$ 下，[r14_121_positions](../../lean/SlabHeat3D/PositionSourceBound.lean) 对无偏移位置腿证明

$$
 |[Z,S_\eta]|\le K\left(R^{-1/2}+\sqrt\epsilon+
 R(\epsilon+N^{-1/2}+|\xi|)\right).
$$

耦合上限 $E>0$ 和 $K$ 先于两种尺寸、$0\le\epsilon\le E$、频率、时间窗及图系数选定。$3E<\nu^4$ 已证，故定义 Hartree 根所用的不等式自动满足。各项可有不同的固定图和次数，只对总和要求镜像奇。原配对在真实 Gibbs 律下翻转测试的动量并除以 $V$，保留振荡源，无复共轭。下游取 $\xi=\eta/n$。

1. **短时替换。** 令 $Y=R^{-1}\int_0^R P_t^H Z\,dt$。[逐标签微分](../../lean/SlabHeat3D/ShortSourceSlope.lean)在真实源上用生成元分部式，保留两个端点、$-i\xi$ 和 $-\epsilon B$。由 (120)、(102) 和原源界，[积分后的误差](../../lean/SlabHeat3D/ShortAverage.lean)至多为 $CR[2/\sqrt N+(|\xi|+\epsilon)\sqrt{T/N}]$。另将 (120) 的两时协方差依次在两槽平均，镜像奇性消去总均值，得到 $|\|Y\|_*^2-V^{-1}\mathbb E_H|Y|^2|\le C\epsilon$。[开方后](../../lean/SlabHeat3D/ShortAverageRate.lean)只余谐均方待估。这一步没有限制三条腿。
2. **按原序连接余腿。** [指定前三个标签](../../lean/SlabHeat3D/ThreeLegTail.lean)，从共同基点 $l$ 拆出余张量 $T_l$。共轭图与原图之间用恒等矩阵识别两个基点，同名余腿逐一相连。[连接后的偶度与连通性](../../lean/SlabHeat3D/JoinedTailGraph.lean)和[确切求和](../../lean/SlabHeat3D/JoinedTailSum.lean)允许应用 Euler 界，给出 [$\sum_l\|T_l\|_{\rm HS}^2\le CV$](../../lean/SlabHeat3D/JoinedTailBound.lean)。这里也允许空余腿。此步只要求共同基点。
3. **平稳谐路径与对称化。** [换到能量坐标](../../lean/SlabHeat3D/ThreePositionMean.lean)后，三条原位置行成为同一逆根行。[条件 Wick 投影](../../lean/SlabHeat3D/ConditionalWick.lean)逐腿作用。对每一组余腿坐标，把其投影系数放入时间积分，复用[平稳路径三腿投影的 Gram 不等式](../../lean/SlabHeat3D/InitialTriple.lean)。它把指定三腿的核控制到时差协方差的逐元立方。由 [(26)](../../lean/SlabHeat3D/SlabPositionDecay.lean)、另两条线的行列平方和与余腿传播收缩，[有序平方和](../../lean/SlabHeat3D/FullTripleIntegral.lean)受 $\int_0^R|1/R|^2\,dt\sum_l\|T_l\|_{\rm HS}^2$ 的常数倍控制。[时间平均](../../lean/SlabHeat3D/MeanLayer.lean)后才用 [Wick 对称投影收缩与固定阶乘](../../lean/SlabHeat3D/WickMeanGram.lean)。这保留全部换腿贡献，给出除以 $V$ 后的 $O(1/R)$。固定有限和用有限和平方界，故得到 (121)。

**适用边界。** 下一处 (122) 要核对实际 $D_{42}/m_F$、零系数情形和两种频率权下的支配与极限。(123) 的固定近似还用到不同偏移及位置、动量混合的三条行，需要原文 $H,H',-H',-H''$ 各块的估计。这部分未完成。这里固定图的阶乘界只在 R14 所需范围使用，增长阶仍沿 R21 的统一累积量与矩阵估计。

## R14 二次输入的四次输出

[R14 第三节 (122)](../rounds/ROUND14_FOURTH_RETURN.md#L59-L69) 处理第一次力作用产生的二次输入。记 $T=Ln$、$\xi=\eta/n$，这里 $L$ 是原穿越窗系数。令
$$
 I_{42,n}(\eta)=\int_0^T e^{i\xi t}[D_{42}(t),S_\eta]\,dt .
$$
[端面和体内两条定理](../../lean/SlabHeat3D/Return42Inputs.lean)分别证明固定 $\eta$ 时 $I_{42,n}(\eta)\to0$、充分大时 $|I_{42,n}(\eta)|\le C(1+|\eta|)$，以及原权 $b$ 下的可积性和 $\int |b(\eta)I_{42,n}(\eta)|\,d\eta\to0$。端面取随尺寸变化的 (88) 密度，体内可直接取 (112) 已选的 $\beta_\psi$。

1. **原四次输出。** [第一次力的分解](../../lean/SlabHeat3D/ReturnFirstProjection.lean)给出位置二次项的系数 $-3d_{Fi}$。[传播及第二次力](../../lean/SlabHeat3D/Return42Rows.lean)产生另一个负号和两个微分选择。减去确切二次投影后，余项是纯四次 Wick 多项式。[两顶点图](../../lean/SlabHeat3D/Return42Graph.lean)和[能量坐标恒等式](../../lean/SlabHeat3D/Return42Identity.lean)将它识别为
   $6\sum_{il}d_{Fi}p_{il}(a)e_l^{\otimes3}\otimes a_i$ 的原 Wick 读数。动量边和最后一腿都来自同一位置传播行。[整块算子界](../../lean/SlabHeat3D/Return42Bounds.lean)和[镜像奇性](../../lean/SlabHeat3D/Return42Mirror.lean)给出 (120)、(121) 的图条件。
2. **原尺度和极限。** 沿用 [R13 两个 $m_F$](../rounds/ROUND13_WEAK_TRANSPORT.md#L69-L75)。若 $m_F=0$，对角系数全为零。[归一化后](../../lean/SlabHeat3D/Return42Source.lean)，(120) 提供一致支配，(121) 提供任意 $1\le R\le T$ 的小量。[恢复时间积分](../../lean/SlabHeat3D/Return42Window.lean)时二者都只乘 $Tm_F\le L(1+|\eta|)$。固定 $\eta,R$ 取尺寸极限，上界只余常数乘 $R^{-1/2}$，再令 $R$ 增大。[频率可测性](../../lean/SlabHeat3D/Return42Measurable.lean)和[支配收敛](../../lean/SlabHeat3D/Return42Limit.lean)只需权的一阶矩有共同可积上界。端面的三次衰减及体内的 Schwartz 权分别满足。无需端面权本身逐点收敛。
3. **代回 (119)。** [时间积分恒等式](../../lean/SlabHeat3D/Return42Clock.lean)在原真实源上逐项成立。[精确差值](../../lean/SlabHeat3D/Return42Removal.lean)给出原高阶返回读数减去仅保留四次输入且扣除其二次投影的读数，恰为 $I_{42,n}$。[逐板定义](../../lean/SlabHeat3D/Return42Board.lean)在 Hartree 根定义域外补零。[eventually_remove42](../../lean/SlabHeat3D/Return42Inputs.lean)证明沿原序列充分大时，对全部频率同时恢复这个等式。

尚需按 [(123)–(124)](../rounds/ROUND14_FOURTH_RETURN.md#L71-L82) 识别并控制 $D_{44}$ 的有界外段，按 (125)–(127) 控制长外段，最后接 (128) 的固定有限和与 $\epsilon^2N$。六次输出 $D_{64}$ 另行保留。

## R14 四次输入的单收缩

[原文 (123)](../rounds/ROUND14_FOURTH_RETURN.md#L71-L76) 在 (119) 的四次输入上取四次谐投影。以下各式逐板成立。这里的四次和六次来自原文的两次力作用，后续任意增长阶仍按 R21 第 2 节统一处理。

[输入与物理行](../../lean/SlabHeat3D/Return44Rows.lean)从原 `fourthInput` 得到带负号的四条带标签的行 $R=(a_i,a_i,a_i,b_i)$。前三条是 $P_q E(s)$，末条是 $Y E(s)$。进入第二次力作用时两个负号相消。

[系数](../../lean/SlabHeat3D/Return44Graph.lean)先选 $v$ 微分，再从其余三条中选 $w$ 收缩。`pairedTail` 依次删除已选标签，保留 $y,z$。令输出坐标矩阵为单位矩阵，`graph44_tensor` 和 `slots44` 给出

$$
 3\sum_{v}\sum_{w\ne v}\sum_{i,l}
 p_{il}(v)\,h_{il}(w)\, e_l\otimes e_l\otimes y_i\otimes z_i .
$$

这里 $p$ 取动量列，$h$ 使用谐协方差的两块位置列。因子 $3$ 来自三个新位置槽中任选一个。即使三条 $a_i$ 的值相同，仍保留所有有序选择。逐项的连通性和偶度已证。给定输入图的行界，`graph44_bound` 用同一矩阵界控制两个顶点之间的边。

[投影](../../lean/SlabHeat3D/Return44Normal.lean)沿原 Wick 乘积追踪余下次数。零、二、三次收缩分别落在六、二、零次，与任意四次谐测试正交。故上式给出完整的 $D_{44}(s)$。[时间积分](../../lean/SlabHeat3D/Return44Clock.lean)用逆坐标变换和有限维线性读数保留这个等式。

[代回原式](../../lean/SlabHeat3D/Return44Projection.lean)时，沿用原输入的对称性和镜像奇性。扣除已知二次投影、(122) 的四次输出和原六次张量后，余项与上述积分之差既是四次谐多项式，又与自身正交，故逐点为零。`projected_source_split` 因此给出 (119) 被积函数中高阶读数的逐板、逐频率分解

$$
 \mathrm{read}_{42}+
 \int_0^T e^{i\xi s}[D_{44}(s),S_\eta]\,ds+
 [\Pi_6^H D_F,S_\eta].
$$

三项保留同一真实源和终时。这个等式保留了每一项的符号。(119) 外层的频率权、有限和、因子 $\epsilon^2N$ 与极限次序保持原样。第一项已按 (122) 处理。第二项还缺 [固定外段 (124)](../rounds/ROUND14_FOURTH_RETURN.md#L75-L82) 和 [长外段至 (128)](../rounds/ROUND14_FOURTH_RETURN.md#L83-L133)。第三项原样留给后续六次返回。

## R14 四次输出的有限平移逼近

[原文 (123) 至 (124)](../rounds/ROUND14_FOURTH_RETURN.md#L71-L82) 要在固定外时刻 $t$ 和频率 $\eta$ 下，先选有限平移，再令尺寸增长。对端面和体内两种输入，[`fixed44_face` 与 `fixed44_packet`](../../lean/SlabHeat3D/Return44Inputs.lean) 已给出这一步及固定区间支配。对任意 $r>0$，存在一组不随板尺寸改变的平移偏移量，使得在所有充分大的板上，谐均方误差除以 $V$、真实均方误差除以 $V$ 和真实源读数的绝对误差都小于 $r$。源的终时始终是 $Bn$，频率是 $\eta/n$。支配界在选取外时刻前成立。

### 两条边与两条余腿

令 $Q=(\Sigma P_q^\top)^\top$。把四条带标签的行和 $Q$ 换成近似行，设每个矩阵及近似的算子范数至多 $K$，每个差的 Hilbert–Schmidt 范数除以 $\sqrt V$ 至多 $d$。对每个有序选择，令 $C_{il}=p_{il}(v)h_{il}(w)$。[行堆叠](../../lean/SlabHeat3D/Return44Stack.lean)将张量积限制在两个行指标相同处。[矩阵证明](../../lean/SlabHeat3D/Return44Matrix.lean)把四个槽分成两对，得到

$$
 (e\otimes e)^\top C^\top (y\otimes z).
$$

这里每个张量积均按行堆叠。$p$ 是动量列，$h$ 是与 $Q$ 的行配对。沿用 R9 的矩阵乘积差和逐元乘积差，先控制 $C$ 的误差，再用 $C$ 的算子界控制两条余腿的误差。对 (123) 的全部有序选择求和并保留系数 $3$，得到 $\|T_4-T'_4\|_{\rm HS}/\sqrt V\le180K^4d$。常数只需独立于尺寸。

### 镜像、真实误差与支配

[镜像证明](../../lean/SlabHeat3D/Return44Reflection.lean)追踪唯一变号的旧行。它可落在任一边或余腿上，整个原张量都是奇的。取近似的镜像奇部不会增大到原张量的距离。[差的图展开](../../lean/SlabHeat3D/Return44ApproxGraph.lean)使用同一对求和指标，镜像作用于开放列。[均方估计](../../lean/SlabHeat3D/Return44Power.lean)先合并带号系数，再作逆坐标变换。由谐 Wick 等距和对称化收缩，归一化谐均方误差至多

$$
 4!\left[(1+1/\nu)^4\,180K^4d\right]^2.
$$

[代入 (120)](../../lean/SlabHeat3D/Return44Difference.lean) 时保留差的全部交叉项。奇性保证总和在两种平衡下均值为零。因此真实归一化均方误差只需再加 $C(\nu,K)\epsilon$。由 (102)，取平方根后乘 $\sqrt{Bn/(n+1)}$ 控制原读数之差。[支配界](../../lean/SlabHeat3D/Return44Domination.lean)直接作用于原输入，对全部非负外时刻使用同一常数。

### 两种原输入与剩余步骤

[物理行](../../lean/SlabHeat3D/Return44Covariance.lean)从两时协方差 $X(t)$ 和正向能量坐标矩阵 $D$ 恢复 $E(t)=X(t)D^2$。$Q$ 取 $X(0)$ 的位置行，末条输入行取 $A D E(t)$ 的动量行。[R9 的固定时间近似](../../lean/SlabHeat3D/Return44Finite.lean)、[端面 (51) 和体内 (113) 的 Fejér 近似](../../lean/SlabHeat3D/Return44Polynomials.lean)经[行选择与乘积](../../lean/SlabHeat3D/Return44ShiftRows.lean)给出固定平移。算子界先于容差选定。尺寸门槛可依赖已选多项式。体内测试使用纸面规定的镜像奇性，由[板测试对称性](../../lean/SlabHeat3D/ParitySymbols.lean)给出。对 Hartree 小量范围外的有限前缀，证明仅在辅助序列上补零，再把结论逐板移回原序列。

(124) 仍缺固定平移项本身的消去。须展开共同基点的偏移，控制跨周期接缝的行，再用 (121) 的固定偏移和混合分量估计。原文对一阶导数调用 [R10 (83)](../../lean/SlabHeat3D/BackwardDecay.lean)，二阶导数还需按 [R14 第 2 节](../rounds/ROUND14_FOURTH_RETURN.md#L55-L57) 用节点 $0,\ldots,26$ 验证可积衰减。随后用支配收敛处理固定外段。长外段的 (125)–(127)、频率合并 (128) 和六次返回仍待证。

## R14 固定偏移和周期接缝

对应 [R14 (123) 后至 (124)](../rounds/ROUND14_FOURTH_RETURN.md#L76-L82)。本次只取固定频率 $\eta$、固定外时刻 $s$，源仍取 $T=Bn$ 和 $\xi=\eta/n$。

**共同基点。** [两边的展开](../../lean/SlabHeat3D/Return44Offsets.lean)先将 $h$ 中的同一收缩列求和，再要求 $p,h$ 在有限板上指向同一个 $l$。所有模周期重合的项都保留。对两个剩余开放行分别展开位置、动量列。[合并后](../../lean/SlabHeat3D/Return44Expand.lean)每项以 $i$ 为基点，前两腿同取 $l=i+d$ 的位置，后两腿分别在 $i+d_y,i+d_z$，分量各自固定。三条平移行的标量乘积成为顶点权。有限列表含全部有序标签。

**接缝费用。** 在所选列表中取所有偏移各坐标绝对值的最大值 $r$。从每个方向的两端各去掉至多 $r$ 层。记保留基点的行投影为 $P_r$，行算子界为 $K$。[计数与整数偏移](../../lean/SlabHeat3D/Return44Seam.lean)和[矩阵估计](../../lean/SlabHeat3D/Return44Cut.lean)给出

$$
 \frac{\|(1-P_r)A\|_{\rm HS}^2}{V}
 \le K^2\,2r\left(\frac1{n+1}+\frac2M\right),
 \qquad \|P_r A\|_{\rm op}\le K .
$$

在 (123) 的四条输入行上使用同一个投影，协方差近似行保持原样。求和中同一个基点的指示函数相乘仍是该指示函数。于是删行只计入一次行逼近预算。先把容差的一半给平移矩阵，固定 $r$ 后让上式的平方根小于另一半。[代回原误差](../../lean/SlabHeat3D/Return44LocalError.lean)仍可沿用展开前的算子界和 (120) 的 $O(\epsilon)$ 费用。

**镜像和原输入。** [单顶点图](../../lean/SlabHeat3D/Return44LocalGraph.lean)各开放列由平移和分量选择给出，算子范数至多一。保留行的实际整数差逐坐标等于指定偏移。反射副本对四列共同作用。[完整图和](../../lean/SlabHeat3D/Return44LocalSum.lean)取两侧系数 $3/2,-3/2$，因此只对总和使用奇性。[端面和体内两类输入](../../lean/SlabHeat3D/Return44LocalInputs.lean)的谐均方、真实均方、源读数误差均可任意小。固定列表的图界可依赖容差。

**尚缺的原式。** 对上述图和 $Z$，仍须按 [R14 (121)](../rounds/ROUND14_FOURTH_RETURN.md#L42-L57) 证明

$$
 V^{-1}\left\|\frac1R\int_0^R P_t^H Z\,dt\right\|_{L^2(H)}^2
 \le D/R,\qquad 1\le R\le Bn .
$$

[Mean44](../../lean/SlabHeat3D/Return44LocalMean.lean)逐字保留这项依赖，$D$ 可依赖已固定的图族。给定该界，已有的短平均归约允许先令尺寸增长，再令 $R$ 增长，最后缩小逼近误差。原输入的支配与近似列表无关，故无需随外时刻可测地选择列表。[固定区间积分](../../lean/SlabHeat3D/Return44FixedWindow.lean)已与截断的原四次投影精确对应，并在该前提下对两类输入得到 (124)。混合协方差的衰减及其在未对称张量中的使用仍待证。长外段另需 (125)–(127)。

## R14 混合协方差与固定外段消去

[R14 (121) 末段](../rounds/ROUND14_FOURTH_RETURN.md#L55-L57)在 (123) 中的实际调用有两条同址位置腿，第三条腿可带另一偏移并取位置或动量。剩余腿保持原顺序。上节的 Mean44 已证，见 [r14_mean44](../../lean/SlabHeat3D/Return44Mean.lean)。

### 两时协方差

对正时差 $h$，记向后读数 $f(s)=H(h-s)$。由漂移和转置分别作用于位置行，[四个物理块](../../lean/SlabHeat3D/MixedLagDerivative.lean)在初端、末端次序下是 $f(0),-f'(0),f'(0),-f''(0)$。负时差交换两端。位置块用 (26)，一阶导数用 [R10 (83)](../../lean/SlabHeat3D/NewLegCovariance.lean)。

二阶导数按 [27 个原节点](../../lean/SlabHeat3D/MixedBackwardNodes.lean)抽取二次 Taylor 系数。令 $b=(1+h)^{-7/162}$。当 $h\ge52$ 时，所有 $h-jb$ 都在 $[h/2,h]$ 内。漂移的尺寸一致界控制 27 阶余项。[差商主项和余项](../../lean/SlabHeat3D/MixedBackwardScale.lean)分别受
$b^{-2}(1+h)^{-7/6}$ 和 $b^{25}$ 控制，二者均为 $(1+h)^{-175/162}$。短时差直接用漂移界。合并时沿用 (83) 的可积权 $d(h)=(1+h)^{-14/13}$。

### 按原顺序配对

[两时矩阵减去初态投影的 Gram 矩阵](../../lean/SlabHeat3D/MixedLagProjection.lean)为半正定。证明将共同观察起点移到最早时刻，保留该处全部交叉项，再用谐流收缩。[三个指定槽的乘积](../../lean/SlabHeat3D/MixedTripleProjection.lean)也满足该投影比较。这样在路径空间的未对称张量内，三个指定槽始终按原顺序相配。

[双时间积分](../../lean/SlabHeat3D/MixedTripleIntegral.lean)将这一比较用于各实坐标。两条同址位置线给行列平方和，平移和镜像仅置换求和指标。第三条线用[混合块的逐元界](../../lean/SlabHeat3D/MixedLagBound.lean)。[时间积分](../../lean/SlabHeat3D/MixedTimeSchur.lean)使用 $\int_0^R d(|s-t|)\,dt\le26$。合回[复系数和余腿](../../lean/SlabHeat3D/MixedTripleSignal.lean)时，余腿传播在有序张量范数下收缩。

[谐平均](../../lean/SlabHeat3D/MixedTripleMean.lean)使用常权 $1/R$，其平方积分为 $1/R$。最后在 Wick 读数处付对称化阶乘。[代回原图](../../lean/SlabHeat3D/Return44MixedGraph.lean)时，把两幅图的同名余腿连接并识别共同基点，沿用连通偶图的 Euler 界，得到 $\sum_l\|T_l\|^2\le CV$。对整个固定图族求和，归一化谐均方至多 $D/R$，对 $1\le R\le Bn$ 一致。$D$ 可依赖选定的有限近似。奇性只对图和使用。

### 代回原式

[端面与体内两式](../../lean/SlabHeat3D/Return44BoundedInterval.lean)均由上述估计消去旧前提。在原允许尺寸序列上，固定 $\eta,L$，取 $T=Bn,\ \xi=\eta/n$。先固定平均窗让尺寸增长，再增大平均窗，最后缩小有限平移误差。由原输入支配得到

$$
 \int_0^L e^{i\xi s}[D_{44}(s),S_\eta]\,ds\longrightarrow0 .
$$

同一结论已接到截断后的四次 Wick 投影。尚需 [R14 (125)](../rounds/ROUND14_FOURTH_RETURN.md#L84-L119) 处理长外段的真实内部收缩，随后才能令 $L$ 增大并作频率合并。此次没有证明 (128) 或六阶返回的消去。

## R14 长外段的两腿收缩

对应 [R14 §4](../rounds/ROUND14_FOURTH_RETURN.md#L84-L117)，用于 (127) 和 (128)。令
$T=Bn,\ \xi=\eta/n$，记 $X=\int_L^T e^{i\xi s}T_4(s)\,ds$，积分取 $(L,T]$。
[物理张量](../../lean/SlabHeat3D/Return44LongIntegral.lean)直接使用 (123) 全部有序项。
当 $0\le L\le T$ 时，[四腿逆能量变换](../../lean/SlabHeat3D/Return44LongProjection.lean)后恰为全时段四次投影系数减去 (124) 所用的截断系数。

### 谐尾界与四种跨点收缩

[两条边](../../lean/SlabHeat3D/Return44DecayingLeg.lean)的标签互异，至多一条来自 $b$。对来自 $a$ 的那条，分别把动量读数和协方差列识别成 (83) 的原读数。因此[逐元积矩阵](../../lean/SlabHeat3D/Return44EdgeDecay.lean)满足
$\|C(s)\|_{\rm HS}/\sqrt V\le C_0(1+s)^{-14/13}$。
另一条边只付行平方和。[两侧行堆叠](../../lean/SlabHeat3D/Return44LongEstimate.lean)保留同一对 $i,l$。由此得到
$\|X\|/\sqrt V\le b_L=13C_1(1+L)^{-1/13}$。
长外段的**谐**投影均方至多 $4!((1+1/\nu)^4 b_L)^2$。

[二点差](../../lean/SlabHeat3D/Return44TrueGap.lean)直接取真实 Gibbs 二点矩减谐参考二点矩。由 (84) 的分块算子界，$\Delta_{q_l,\cdot}$ 的行长至多 $C_\nu\epsilon^2$。[四种跨点选择](../../lean/SlabHeat3D/Return44CrossTrace.lean)分别从前两槽和后两槽各取一条。收缩使 $C_{il}$ 逐元乘上 $\sum_b\Delta_{q_l b}y_i(b)$ 或同式的 $z_i$。未收缩的两行只付算子范数。相位模为一，故每种配对都满足
$$
  V^{-1/2}\|X:_{\rm cross}\Delta\|_{\rm HS}\le b_L C_\nu\epsilon^2 .
$$
[原输入的算子界](../../lean/SlabHeat3D/Return44LongRows.lean)直接用于[端面和镜像奇体内两式](../../lean/SlabHeat3D/Return44CrossLimit.lean)。尺寸门槛与常数均不依赖 $\eta,L$。固定任意实数 $\eta$ 和 $L\ge0$。沿原序列 $\epsilon\to0$，上述四式趋零。

### 两种同点项与分部

[交换标签](../../lean/SlabHeat3D/Return44Exchange.lean)时保留有序余腿。记
$E(v,w)=p(v)h(w)+h(v)p(w)$，积均为逐元积。原式 (123) 的十二项及外因子 3 合为两组，每组系数为 9。第一组用 $E(a,a)$，余腿是 $a,b$。第二组用 $E(a,b)$，余腿是 $a,a$。两组均保留 $e_l,e_l$。

[同点收缩](../../lean/SlabHeat3D/Return44SameTrace.lean)直接保留 $\Delta$，相当于把原文的 $\epsilon^2$ 放回 $H_*$。故收缩 $e_l,e_l$ 时，余腿 $y_i,z_i$ 前是 $\sum_l\Delta_{q_l q_l}E_{il}(v,w)$。收缩 $y_i,z_i$ 时，余下位置对角的系数为 $\sum_i t_i E_{il}$，其中 $t_i=y_i\Delta z_i^T$。
由[两种行共同满足的导数式](../../lean/SlabHeat3D/Return44EdgeDerivative.lean) $h'=-p$，
$E_{il}=-(h_{il}(v)h_{il}(w))'$，得到 [(126)](../../lean/SlabHeat3D/Return44SameRate.lean)。

记 $P_l(D)=\sum_i(y_i D z_i^T)h_{il}(v)h_{il}(w)$。
[漂移项](../../lean/SlabHeat3D/Return44InnerDrift.lean)中 $C_{\rm ph}$ 由能量漂移变回物理坐标。
[代回长外段](../../lean/SlabHeat3D/Return44Parts.lean)后，第二类每组在 $L\le T$ 时都精确等于
$$
 e^{i\xi L}P_l(\Delta)(L)-e^{i\xi T}P_l(\Delta)(T)
 +i\xi\int_L^T e^{i\xi s}P_l(\Delta)(s)\,ds
 +\int_L^T e^{i\xi s}P_l(C_{\rm ph}\Delta+\Delta C_{\rm ph}^T)(s)\,ds .
$$

**接下来的原文依赖。** [R10 (84)](../rounds/ROUND10_LONG_STATIC.md#L41-L51) 的位置分部已有 [force_gap_ward](../../lean/SlabHeat3D/ForceStaticDifference.lean)。用它还需要 [R11 (95)](../rounds/ROUND11_TWO_TIMES.md#L147-L155) 的带号首项和算子余项。纸面由 $T_n=-6G^{\circ3}G+O_{\rm op}(\epsilon)$ 得 $H_{*,qq}=-GT_n=6GG^{\circ3}G+O_{\rm op}(\epsilon)$。上述有界性证明没有验证这个展开。两类对角都需要 [R11 (93)–(96)](../rounds/ROUND11_TWO_TIMES.md#L136-L168) 的反向波包论证，须允许任意有界对角权。

还须证明前面端点及相位项的 $O(\epsilon^2(1+|\xi|T))$ 均方根界，并证明归一化位置块 $H_*=\Delta/\epsilon^2$ 的实偶体内符号及相应的极化交换。另须逐时界用于频率支配。只有完成这些步骤并按 (103) 处理真实均方后，才能主张 (127)。

## R11 (95) 与 R14 的位置块

[R14 (125)](../rounds/ROUND14_FOURTH_RETURN.md#L84-L116) 在两处使用 $H_*=\Delta/\epsilon^2$。收缩两条 $e_l$ 时取位置对角，收缩 $y_i,z_i$ 并按 (126) 分部后要对整个矩阵左右乘漂移。两处都要保留符号。设 $G=K_H^{-1}$，$G^{\circ3}$ 表示逐元立方。以下取原板单位弹簧、$\nu>0$、$0<3\epsilon<\nu^4$，常数与板的尺寸无关。

1. [谐端配对](../../lean/SlabHeat3D/Static44Vertex.lean)按带标签的 Wick 恒等式恢复普通位置矩。自洽给 $c_i=G_{ii}$。[两个观测标签](../../lean/SlabHeat3D/Static44Labels.lean)的非空谐矩均为零，故插入累积量可直接计算。位置重合仍保留标签。扰动中的常数和次数不足四的测试没有贡献。
2. [一次插入](../../lean/SlabHeat3D/Static44Insertion.lean)在 $l$ 给 $4!G_{il}^3G_{lj}/4$。按 [R7 (58)](../rounds/ROUND7_STATIC_GIBBS.md#L36-L49) 乘 $-\epsilon$ 后对 $l$ 求和。[二次余项](../../lean/SlabHeat3D/Static44Taylor.lean)用同一插值参数下的累积量求和界，分别固定两个观测端中的一个，对另一端和两个插入点求和。两种绝对和在除以 $\epsilon$ 前都至多 $C_\nu\epsilon^2$。因而得到 [R11 (95)](../rounds/ROUND11_TWO_TIMES.md#L147-L158)
   $$
   \left\|\epsilon^{-1}\mu(\chi q^T)+6G^{\circ3}G\right\|_{\rm op}
   \le C_\nu\epsilon .
   $$
3. [物理四块](../../lean/SlabHeat3D/Static44Ward.lean)将 [R10 (84)](../rounds/ROUND10_LONG_STATIC.md#L41-L51) 的分部等式从能量坐标拉回原坐标。含动量的三个块精确为零，$\Delta_{qq}=-\epsilon G\mu(\chi q^T)$。由钉扎界 $\|G\|\le\nu^{-2}$，[位置块展开](../../lean/SlabHeat3D/Static44Expansion.lean)给
   $$
   \left\|(H_*)_{qq}-6G G^{\circ3}G\right\|_{\rm op}
   \le \nu^{-2} C_\nu\epsilon .
   $$

下一步仍按 (95) 后的原文，在 $\|\cdot\|_{\rm HS}/\sqrt V$ 下换成裸周期协方差并处理逐元立方，识别实偶乘子，再用 (93)–(96) 的反向包。尚未得到同点项的宏观时间消去，也未完成 (126) 的端点、相位界和频率支配。

## R14 周期比较和位置对角替换

[R14 §4](../rounds/ROUND14_FOURTH_RETURN.md#L97-L116) 取 $H_*=\Delta/\epsilon^2$。记 $G=K_H^{-1}$，$P$ 为同尺寸、单位弹簧、无自洽修正的全周期刚度的逆，$F(A)=6A(A^{\circ3}A)$。以下写 $|A|_V=\|A\|_{\rm HS}/\sqrt V$，$V=(n+1)M^2$。

**整块比较。** [逆矩阵比较](../../lean/SlabHeat3D/Period44Green.lean)沿用开板和周期板的刚度差及逆矩阵恒等式，只取位置块。令 $L=1+\nu^{-2}$，得到
$$
 |G-P|_V\le L^2(3\epsilon/\nu^2+2/\sqrt{n+1}).
$$
[逐元立方及左右乘法](../../lean/SlabHeat3D/Period44Product.lean)逐因子取差。每项的一个差按归一化 HS 估计，其余四个因子用一致算子界。逐元积使用已有的行矩阵界，逐元幂的误差也按同一归一化累计。由 [R11 (95)](../rounds/ROUND11_TWO_TIMES.md#L147-L158) 及前节的算子余项，
$$
 |(H_*)_{qq}-F(P)|_V\le
 \nu^{-2}C_\nu\epsilon+30L^4 L^2(3\epsilon/\nu^2+2/\sqrt{n+1}).
$$
这里只替换比较矩阵。真实二点差始终由原开板 Gibbs 积分和同板谐积分给出。

**先固定路径长度。** 令 $a=(\nu^2+6)^{-1}$，$T$ 为六个带权 $a$ 的周期平移之和，$q=6a<1$。[周期差分式](../../lean/SlabHeat3D/Period44Walk.lean)给 $P=aI+TP$。短周期中重合的邻点仍按六个方向计。取 $P_0=0$、$P_{k+1}=aI+TP_k$。[余项](../../lean/SlabHeat3D/Period44Tail.lean)保留完整逆，算子范数至多 $q^kL$。从而在上式右端另加 $30(2L)^4q^kL$ 即可将 $F(P)$ 换成 [有限路径矩阵](../../lean/SlabHeat3D/Period44Approx.lean) $F(P_k)$。

**同一实常数。** 普通矩阵相乘将[位移相加](../../lean/SlabHeat3D/Period44Steps.lean)，逐元乘法要求[位移重合](../../lean/SlabHeat3D/Period44Coincidence.lean)。固定 $k$ 后只有有限个位移，两周期足够大时不同位移不会绕回同一点。故 $F(P_k)$ 的对角等于仅由 $\nu,k$ 决定的实数 $d_k$。取对角不增 HS 范数。对任意两次截断，在能同时分开两组位移的板上比较，得到
$$
 |d_k-d_j|\le 30(2L)^4L(q^k+q^j).
$$
[完备性](../../lean/SlabHeat3D/Period44Constant.lean)给出 $d_\nu$。先固定截断令尺寸增长，再撤去截断。[原板结论](../../lean/SlabHeat3D/Period44Limit.lean)为
$$
 \left(V^{-1}\sum_l |(H_*)_{q_lq_l}-d_\nu|^2\right)^{1/2}\longrightarrow0 .
$$
$d_\nu$ 在选择宽度、耦合序列和光学厚度之前确定。证明使用 $n\epsilon^2\to\ell>0$ 和最终的 $n\le A M$，覆盖所需的全部序列。

**代回 (125)。** [两种微分位置](../../lean/SlabHeat3D/Period44Exchange.lean)合并后用行矩阵估计，再用另外两条腿的张量积估计输出。[原张量](../../lean/SlabHeat3D/Period44Native.lean)保留两个交换组和因子九。在原输入界固定时，[替换误差](../../lean/SlabHeat3D/Period44Replacement.lean)对全部 $s\ge0$ 一致趋零，度量为除去 $\epsilon^2$ 后的归一化 HS。剩下的常数对角交换和还须用 [R11 (93)–(96)](../rounds/ROUND11_TWO_TIMES.md#L136-L168) 的极化交换和反向包消去。对另一类收缩，(126) 分部后的漂移需要整个位置矩阵的近似。两项都还需回到时间积分和频率支配。

## R11 反向波包和任意对角权

[R11 §6](../rounds/ROUND11_TWO_TIMES.md#L129-L169) 在 (96) 固定三个有限平移近似。记其能量坐标矩阵为 $L,R,F$，真实开板传播为 $S=S(na)$，$C=LSF(RS)^T$。末因子 $F$ 的符号在位置和动量基下对角为零、两个非对角元相同。[本轮定理](../../lean/SlabHeat3D/Opposite44Translations.lean)沿每条允许序列给出，对几乎每个 $a\in(0,B]$，

$$
 V^{-1}\sum_i |C_{ii}|\longrightarrow 0,\qquad
 \sup_{|w_i|\le1} V^{-1}
 |\operatorname{Tr}(S^*R^T\operatorname{diag}(w)LSF)|\longrightarrow0 .
$$

1. [交换极化](../../lean/SlabHeat3D/Opposite44Flip.lean)把起点包送到同中心、同载波、反极化的包乘标量，向量误差趋零。[实际开板传播](../../lean/SlabHeat3D/Opposite44Flight.lean)沿用 (47)–(49) 的反射振幅。把行位置减去折回位置乘进每个固定平移的系数，由 (51) 得[距离加权向量的范数趋零](../../lean/SlabHeat3D/Opposite44Local.lean)。
2. 对内点和非掠射载波，[两折回位置相等](../../lean/SlabHeat3D/Opposite44Geometry.lean)要求行进距离为整数。去掉这些时刻及撞墙时刻后，位置 $x,y$ 分离。记两输出为 $u,v$，行位置乘法为 $X$。[重叠估计](../../lean/SlabHeat3D/Opposite44Overlap.lean)给出
   $|x-y|\sum_i|u_i||v_i|\le\|(X-x)u\|\|v\|+\|u\|\|(X-y)v\|$。
   结合收缩，得到[逐起点消去](../../lean/SlabHeat3D/Opposite44Point.lean)。
3. [联合可测性](../../lean/SlabHeat3D/Opposite44Frame.lean)允许交换两次几乎处处量词。再按两极化求和，用统一界作[帧平均的支配收敛](../../lean/SlabHeat3D/Opposite44Average.lean)。[复数帧恒等式](../../lean/SlabHeat3D/Opposite44Resolution.lean)保留体积 $V$ 和两极化计数。[右侧系数取共轭](../../lean/SlabHeat3D/Opposite44Matrix.lean)恢复原式的双线性转置。于是得到[绝对对角平均](../../lean/SlabHeat3D/Opposite44Limit.lean)和[循环迹界](../../lean/SlabHeat3D/Opposite44Weight.lean)。权可依赖尺寸和时间，无需光滑性。小耦合范围仅在序列尾部使用。

[R14 §4](../rounds/ROUND14_FOURTH_RETURN.md#L97-L116) 的两个调用仍缺实际矩阵代入。第一类从已证的位置对角常数替换出发，第二类要处理 $C_{\rm ph}H_*+H_*C_{\rm ph}^T$。须验证能量坐标中的交换符号，对两类输入撤去 (51) 近似，并用原最大元界、时间和频率估计完成 (125)。本轮没有给 (125) 或 (128) 标记完成。

## R14 两条位置腿的真实收缩

[R14 (125)](../rounds/ROUND14_FOURTH_RETURN.md#L84-L108) 对有序四阶张量的前两槽收缩。设 $A$ 是端面或体内输入，$U$ 为真实 Hartree 刚度的正平方根，$D=\operatorname{diag}(U,1)$，$S$ 为原开板能量传播。先用[位置对角替换](../../lean/SlabHeat3D/Period44Replacement.lean)将 $\Delta_{q_l q_l}/\epsilon^2$ 换为共同实常数 $d$。

**交换和的精确矩阵。** [原行计算](../../lean/SlabHeat3D/Transfer44Native.lean)给出位置行来自 $D^{-1}SD$ 的位置输出，另一种来自 $ASD$ 的动量输出。收缩时，物理位置旁的协方差留下一个 $U^{-1}$。因此两种微分位置之和的内部能量矩阵恰为
$$
 F=\begin{pmatrix}0&U^{-1}\\ U^{-1}&0\end{pmatrix}.
$$
记 $P$ 为交换位置和动量输出的行置换。两种对角都读 $D^{-1}S F (R S)^T$ 的位置半块，分别取 $R=D^{-1}$ 和 $R=PA$。常数 $d$ 留在外面。

**按 (51) 和 (96) 撤近似。** [零时协方差乘正向能量矩阵](../../lean/SlabHeat3D/Transfer44Chart.lean)给出真实逆矩阵。先换为裸周期乘积，再对同一网格的乘子作[固定有限平移逼近](../../lean/SlabHeat3D/Transfer44Inverse.lean)。把同一个位置块放在[两个非对角位置](../../lean/SlabHeat3D/Transfer44Switch.lean)，每次近似都只交换极化。端面和体内的 $A$ 沿用[原 Fejér 近似](../../lean/SlabHeat3D/Transfer44Inputs.lean)。

三处归一化 HS 差均至多 $\delta$，左右和内部算子界依次为 $l,r,b$ 时，[乘积误差](../../lean/SlabHeat3D/Transfer44Product.lean)至多 $[r(b+l)+lb]\delta$。取位置对角不增 HS，固定近似的最大元有界，故 (94) 给出[均方消去](../../lean/SlabHeat3D/Transfer44Diagonal.lean)。只对可数精度取满测集交，得到[真实矩阵极限](../../lean/SlabHeat3D/Transfer44Limit.lean)。这一估计也供 (126) 调用，后者的内部矩阵仍需单独识别。

**回代与积分。** [放回两个未收缩行](../../lean/SlabHeat3D/Transfer44Stack.lean)，保留有序张量两项各自的系数 9。令 $r_n(s)$ 为用真实 $\Delta/\epsilon^2$ 收缩后除以 $\sqrt V$ 的 HS 范数。[逐时结论](../../lean/SlabHeat3D/Transfer44Point.lean)是对几乎每个 $a\in(0,B]$ 有 $r_n(na)\to0$。[一致上界](../../lean/SlabHeat3D/Transfer44Bound.lean)直接使用真实二点差和有界行，不依赖近似精度或频率。由[相位积分与换元](../../lean/SlabHeat3D/Transfer44Time.lean)，(125) 中这一配对的左边至多
$$
 n\epsilon^2\int_0^B r_n(na)\,da .
$$
按 $n\epsilon^2\to\ell>0$ 作[支配收敛](../../lean/SlabHeat3D/Transfer44Integrated.lean)。[最终命题](../../lean/SlabHeat3D/Transfer44Position.lean)分别取原端面和体内 Hessian，沿所有允许序列、固定 $\eta,L$ 得到零极限。另有对全部 $\eta$ 和 $L\ge0$ 一致的界。小耦合只在序列尾部使用。

余下的是 [R14 (126)](../rounds/ROUND14_FOURTH_RETURN.md#L109-L119) 中两条余腿的收缩，涉及分部后的真实漂移、端点及相位。尚未得到完整 (125)。

## R14 最后一对的分部误差与漂移矩阵

[原式 (125)–(126)](../rounds/ROUND14_FOURTH_RETURN.md#L86-L119) 中收缩 $y_i,z_i$，保留同一 $l$ 的两条位置腿。以下 $V$ 是物理格点数，$\Delta$ 是真实 Gibbs 与 Hartree 参考的二点差。记 $R$ 为该配对在 $[L,T]$ 上带相位积分的有序矩阵，$D$ 为分部后仅保留内对角导数的矩阵。两者都含原来的两组系数 9。

**频率支配。** [二点差的算子界](../../lean/SlabHeat3D/Parts44Gap.lean)来自位置块，另外三块严格为零。[两种逐元积](../../lean/SlabHeat3D/Parts44Rows.lean)直接作用在[格点均方根](../../lean/SlabHeat3D/Parts44RMS.lean)上。分部前每一组的均方根至多 $C\epsilon^2$。把[两个位置行放回](../../lean/SlabHeat3D/Parts44Lift.lean)，得到 $\|R\|_{\rm HS}/\sqrt V\le C T\epsilon^2$。此界对所有频率和 $L\ge0$ 一致，包含空积分区间。

**固定频率误差。** [按 (126) 分部](../../lean/SlabHeat3D/Parts44Ends.lean)。两个端点各付一次原逐元积界，相位导数付 $|\xi|T$ 倍。[代回原收缩](../../lean/SlabHeat3D/Parts44Physical.lean)后，当 $0\le L\le T$，
$$
 \|R-D\|_{\rm HS}/\sqrt V\le C\epsilon^2(2+|\xi|T).
$$
在 $T=Bn,\ \xi=\eta/n$ 下，固定 $\eta,L$ 时该误差趋零。[尺寸极限](../../lean/SlabHeat3D/Parts44Scale.lean)和[端面、体内两类输入](../../lean/SlabHeat3D/Parts44Inputs.lean)均已验证。频率支配使用分部前的估计。

**尚需消去的对角。** 令 $U$ 为真实刚度根，$P$ 为 $H_*=\Delta/\epsilon^2$ 的位置块，$Q=UPU$。[能量坐标中的内部矩阵](../../lean/SlabHeat3D/Parts44Drift.lean)精确为
$$
 F=\begin{pmatrix}0&-QU\\-UQ&0\end{pmatrix}.
$$
这里先保留原端面摩擦，再由位置支撑消去含摩擦的乘积。有限板上没有交换 $U,Q$。设 $E(s)$ 为真实开板传播，$X$ 为逆能量坐标变换，$Y$ 分别为换行后的原 Hessian 和 $X$。[两组被积系数的均方根](../../lean/SlabHeat3D/Parts44Diagonal.lean)各自至多
$$
 C\epsilon^2\left(V^{-1}\sum_i
 |[XE(s)F(YE(s))^T]_{q_iq_i}|^2\right)^{1/2}.
$$
接下来须按 (51)、(95) 支付两块到共同体内乘子的误差，接 (94)–(96) 和宏观时间支配，才可得 $D$ 趋零。这里的有限时间积分与⑥.7 的累计漂移是不同问题。

## R14 六个配对的极限和频率支配

[原文 (125)–(126)](../rounds/ROUND14_FOURTH_RETURN.md#L86-L119) 的最后一对在分部后留下两个漂移积分。按 [R11 (93)–(96)](../rounds/ROUND11_TWO_TIMES.md#L129-L169) 处理。以下 $V$ 为格点数，$U$ 为真实刚度根，$P$ 为 $H_*$ 的位置块，$Q=UPU$。

**两个漂移块的共同近似。** 对任给精度，先固定有限位移和权重，再让两个周期增长。[刚度根](../../lean/SlabHeat3D/Mixed44Root.lean)先与裸周期根比较，再取 (51) 的有限平移近似，限制到位置块。真实端面差包含在第一次归一化 HS 比较中。[位置块](../../lean/SlabHeat3D/Mixed44Position.lean)沿 (95) 后的 Neumann 路径截断，近似为 $6G_k(G_k^{\circ3}G_k)$。截断误差随 $k$ 消失，固定 $k$ 后的其余误差随尺寸消失。真实 $P$ 和近似矩阵均有独立于精度的算子界。

令 $\widetilde U,\widetilde P$ 为两种有限平移，$\widetilde Q=\widetilde U\widetilde P\widetilde U$。用[乘积的归一化 HS 误差](../../lean/SlabHeat3D/Mixed44Product.lean)分别比较 $-QU$ 和 $-UQ$。只有在[周期平移](../../lean/SlabHeat3D/Mixed44Shifts.lean)上才使用
$$
 -\widetilde Q\widetilde U=-\widetilde U\widetilde Q .
$$
于是[整个内部矩阵](../../lean/SlabHeat3D/Mixed44Exchange.lean)可近似为两个混合块相同、另两块为零的有限平移。原文用实偶体内乘子说明极化交换。这里直接在同一乘子的有限平移近似上验证每一精度都交换极化，未另作极限符号公式或要求各截断系数实偶。

**时间积分。** [撤近似和反向包消去](../../lean/SlabHeat3D/Mixed44Average.lean)给出两组真实对角在几乎每个宏观时间的均方根趋零。固定一次粗近似即给真实矩阵一致算子界，由此支配格点均方根。令 $r_{1,n},r_{2,n}$ 为这两个均方根。[恢复原时间](../../lean/SlabHeat3D/Mixed44Time.lean)后，漂移积分的归一化 HS 范数至多
$$
 C n\epsilon^2 \int_0^B(r_{1,n}(na)+r_{2,n}(na))\,da .
$$
因此 [漂移积分趋零](../../lean/SlabHeat3D/Mixed44Integrated.lean)。加回已证的端点和相位误差，得到[最后一对](../../lean/SlabHeat3D/Mixed44Tail.lean)。只在允许序列尾部用小耦合和 $\epsilon>0$，两种输入均保留 $\xi=\eta/n$。

**代回 (125)。** 对原有序张量 $X=\int_L^{Bn} e^{i\xi s}T_4(s)\,ds$，[两类物理定理](../../lean/SlabHeat3D/Mixed44Six.lean)给出
$$
 \sum_{1\le i<j\le4}\frac{\|X:_{ij}\Delta\|_{\rm HS}}{\sqrt V}
 \longrightarrow 0
 \qquad(\eta,L\ \text{固定},\ L\ge0).
$$
在同一个尺寸阈值之后，上式左端对全部下截点 $L\ge0$ 和任意实频率 $\eta$ 一致有界。四个跨点项保留原来的 $\epsilon^2(1+L)^{-1/13}$ 界，两种同点项使用分部前的估计。取各范数后相加，未假定有序张量已对称化。下一步按 [R12 (103)](../rounds/ROUND12_TRUE_QUADRATIC.md#L50-L61) 把这些量放入真实中心化方差，仍须证明 [R14 (127)–(128)](../rounds/ROUND14_FOURTH_RETURN.md#L121-L137)。

## R14 真实方差与长外段

[R12 (103) 第二式](../rounds/ROUND12_TRUE_QUADRATIC.md#L50-L61)在这里要作用于 (123) 的有序物理张量 $X$。记 $\Delta$ 为真实与参考二点之差，$X:_{ij}\Delta$ 保留余下两条腿的顺序。[机器结论](../../lean/SlabHeat3D/Variance44Power.lean)为

$$
 V^{-1/2}\|Q_X-\mathbb E_\mu Q_X\|_{L^2(\mu)}
 \le C_\nu V^{-1/2}
 \left(\|X\|_{\rm HS}+\sum_{i<j}\|X:_{ij}\Delta\|_{\rm HS}\right).
$$

对称输入的六项相同。这里直接保留六项，以便逐项调用 [(125)](../../lean/SlabHeat3D/Mixed44Six.lean)。

1. [带标签的子集展开](../../lean/SlabHeat3D/Variance44Subsets.lean)先取两个相点的值之差。内部四点块乘常数之差，奇块由同时变号消失。[内部配对](../../lean/SlabHeat3D/Variance44Internal.lean)给出六个 $\Delta$。[重排求和](../../lean/SlabHeat3D/Variance44Collect.lean)并对第二个相点取真实平均，得到[中心化恒等式](../../lean/SlabHeat3D/Variance44Shift.lean)。剩下真实四次 Appell 项和收缩后的真实二次 Appell 项。
2. [跨槽 Gram 界](../../lean/SlabHeat3D/Variance44Gram.lean)直接用 R21 §2 已证的整块累积量行列和，随后用 Schur 界。复系数的第一份取共轭。这里只将原有统一估计代入 (103) 所需的次数。
3. [坐标恒等式](../../lean/SlabHeat3D/Variance44Chart.lean)将两个外积分之差写回物理张量。[长外段测试](../../lean/SlabHeat3D/Variance44Long.lean)逐点等于原时间积分。镜像奇性和真实平衡态的反射不变性给出零均值，故方差界控制整个 $\|\cdot\|_*$。
4. 令 $T=Bn,\ \xi=\eta/n$。[长外段极限](../../lean/SlabHeat3D/Variance44Limit.lean)代入 (125) 的张量与六个收缩界，得到 [R14 (127)](../rounds/ROUND14_FOURTH_RETURN.md#L121-L137)。固定任意 $\eta\in\mathbb R$ 和 $L\ge 0$。尺寸上极限至多 $C(1+L)^{-1/13}$，另有同时控制所有频率和截点的常数。
5. [真实温差源](../../lean/SlabHeat3D/Variance44Source.lean)始终运行至 $Bn$。由 (102)，截断误差至多是长外段范数乘 $\sqrt B$。[先取尺寸极限再放大截点](../../lean/SlabHeat3D/Variance44Read.lean)，用 (124) 消去有界外段。取 $L=0$ 另得全时配对的频率一致界。

[端面与归一化波包](../../lean/SlabHeat3D/Variance44Physical.lean)均已实例化。至此可将 $D_{44}$ 项送入 (128) 的频率积分。完整 (128) 仍需接上其余项、原权与归一化。六阶返回另有纸面步骤。

## R14 合并测试与六阶余项

本节更新前文关于 (119)、(128) 尚待接合的记录。[R13 (119)](../rounds/ROUND13_WEAK_TRANSPORT.md#L149-L166) 的合并输入取
$$
 F^{\rm tot}=b_n F_\partial+\frac nN\sum_j\beta_{\psi_j}F_{g_j},
 \qquad N=n+1,\quad T=Bn,\quad \xi=\eta/n.
$$

1. [第四投影](../../lean/SlabHeat3D/FourthPart.lean)从原高阶余项中扣去已识别的谐六阶投影。由 (110) 的分解，所得多项式属于谐第四阶，原 $D_F$ 减去它后对任意谐第四阶测试正交。用正交条件与参考态的非退化性得唯一性，再得[对合并输入的线性](../../lean/SlabHeat3D/FourthLinear.lean)。这里的投影在谐态下做，随后用真实源读取。
2. 投影的源配对精确等于 $D_{42}$ 与 $D_{44}$ 两个时间积分之和。[可测性](../../lean/SlabHeat3D/FourthFrequency.lean)由带标签行、有限张量和及固定多项式的真实源读数给出。[(122)](../../lean/SlabHeat3D/Return42Inputs.lean)已处理第一项。第二项用 (124)、(127) 给出的固定频率零极限和一致界。
3. [频率积分](../../lean/SlabHeat3D/FourthWeighted.lean)在充分大的板上同时验证可积性与积分极限。[端面权与波包权](../../lean/SlabHeat3D/FourthInputs.lean)分别用 (88) 的三次衰减和 Schwartz 一阶绝对矩。端面权可随板变化，无需它逐点收敛。有限和先固定，再逐板代入原系数。[归一化](../../lean/SlabHeat3D/FourthIntegral.lean)保留 $n/N$ 和 $\epsilon^2N$，后者趋于 $\ell$。
4. 因此对任一固定有限测试，得到 [R14 (128)](../rounds/ROUND14_FOURTH_RETURN.md#L121-L137) 的[机器证明](../../lean/SlabHeat3D/FourthTotal.lean)。由原配对和第四投影的可积性相减，[六阶余项](../../lean/SlabHeat3D/SixthMiddle.lean)也可积。原误差加上 (128) 左端的模控制只留六阶后的误差。
5. [代回中窗](../../lean/SlabHeat3D/SixthMiddleLimit.lean)使用 (118) 的预定测试序列与满足原反演式的同一组时间权，先取尺寸上极限，再撤去测试近似。已证
$$
 \lim_{m\to\infty}\limsup_n
 \left|L_{\rm mid}-\langle\bar J_0-\bar J_1\rangle_{\rm win}
 -\epsilon^2N\int [\Pi_6^H D_{F^{\rm tot}_{m,n}(\eta)},S_\eta]\,d\eta\right|=0 .
$$

这里的六阶项仍含全时谐 Wick 多项式。[R17 (148)](../rounds/ROUND17_RIGHT_SOURCE.md#L15-L42) 展开后，四次与二次修正的带号积分须按 [(154)](../rounds/ROUND17_RIGHT_SOURCE.md#L108-L121) 消去，才能接真实六阶 Appell 读数。尚未得到 (190) 或宏观积分的消失。

## R17 六阶展开与带号修正

[R17 (146)、(148)](../rounds/ROUND17_RIGHT_SOURCE.md#L15-L38) 中 $Z$ 和 $\widehat Z$ 使用同一张量，分别按谐态和真实态归一化。Lean 使用自洽能量坐标。对带标签的线性观测 $Y_i$，令 $r$ 为真实矩生成函数除以谐矩生成函数的系数列。这里的乘法为标签子集卷积，在有限标签集上精确成立。

1. [生成函数换算](../../lean/SlabHeat3D/AppellRatio.lean)给出 $\mathcal A^H=\mathcal A^\mu*r$，$\log r$ 的正阶系数是两态累积量之差。由同时变号奇块消失，谐态只有二点连通块。[内部系数](../../lean/SlabHeat3D/SixthBlocks.lean)在一对标签上是二点差 $\Delta$。四个标签上是一个真实四点累积量加三种两对 $\Delta$ 的积。[固定一个标签](../../lean/SlabHeat3D/AppellInternal.lean)选出包含它的第一对，其余两条构成第二对，每种分拆只计一次。
2. [收集外腿](../../lean/SlabHeat3D/SixthCollect.lean)按剩余标签的原顺序把系数写成 $K_4,K_2$。两者各有十五种外腿集合。坐标相同也保留不同标签。所有系数都作用于同一原六阶张量。
3. [逐时反射](../../lean/SlabHeat3D/SixthReflection.lean)保留 (130) 中动量微分腿和余腿的符号。[积分张量](../../lean/SlabHeat3D/SixthCut.lean)在任一公共截段上镜像奇。两态的矩均镜像不变，故完全内部的项在[对整个张量求和](../../lean/SlabHeat3D/SixthConstant.lean)后为零。由此得[逐相点的 (148)](../../lean/SlabHeat3D/SixthExpansion.lean)，没有假定真实态下不同 Appell 阶正交。
4. [真实源配对](../../lean/SlabHeat3D/SixthReadChange.lean)始终保留完整 $T=Bn$。全时段的真实六阶系数与 R21 两次升阶的系数相等。[合并输入的频率抵消](../../lean/SlabHeat3D/CombinedLate.lean)使用 (88)、时间测试支集和非负延迟。按 [R21 (181)](../rounds/ROUND21_MACRO_DENSITY.md#L16-L25) 取单位时间权，[交换积分](../../lean/SlabHeat3D/SixthExchange.lean)得到真实带号时间密度。由原六阶读数和真实六阶项的可积性相减，得到两项修正之和可积。
5. [代回原中窗](../../lean/SlabHeat3D/MiddleExpansion.lean)时，记 $j_{m,n}$ 为合并输入的真实带号时间密度，$c_{m,n}(\eta)=[\mathcal A_4(K_4)+\mathcal A_2(K_2),S_\eta]$。两者均已含原频率权和 $n/N$。现已证

$$
\lim_{m\to\infty}\limsup_n
\left|L_{\rm mid}-\langle\bar J_0-\bar J_1\rangle_{\rm win}
-\epsilon^2 N\left(\int_0^T j_{m,n}(s)\,ds+\int_{\mathbb R}c_{m,n}(\eta)\,d\eta\right)\right|=0.
$$

**仍需支付的修正。** [R17 (149)–(154)](../rounds/ROUND17_RIGHT_SOURCE.md#L47-L121) 要求对固定测试证明后一个带号积分趋零。尤其要保留 $\kappa_\mu(q_l,q_l,q_l,q_j)$，把能量坐标收缩代回物理行，使用对称矩阵和准确生成元方向。四次项也要按原文控制。这里尚未完成这些估计，亦未把 (188) 应用于上述合并密度得到 (190)。

## R17 同点四点收缩

① 的 [R17 第三节 (149)–(150)](../rounds/ROUND17_RIGHT_SOURCE.md#L48-L79) 用在 (152) 的分部积分。沿用原板、单位弹簧和 $0<\epsilon,\ 3\epsilon<\nu^4$。下文 $G=K_H^{-1}$，$\Delta_q$ 为真实位置协方差减 $G$，$D_\Delta$ 取其对角。Lean 中 sym149 是纸面的 $J$。

[带标签的四点块](../../lean/SlabHeat3D/CoincidentLabels.lean)允许任选一个标签作为末腿。其余三个标签均读 $q_l$。即使末腿也读 $q_l$，按含末标签的二元子集计数仍有三种配对。[位置分部](../../lean/SlabHeat3D/CoincidentWard.lean)沿用原板 (84)，再用 Hartree 自洽关系还原真实中心差。[真实累积量](../../lean/SlabHeat3D/CoincidentCumulant.lean) 的动量列为零，位置块为
$$
 T^{(4)}=-\epsilon^{-1}K_H\Delta_q-3D_\Delta(G+\Delta_q)
        =JG+R,\qquad
 J=-\epsilon^{-1}K_H\Delta_q K_H-3D_\Delta=J^T,\quad
 R=-3D_\Delta\Delta_q .
$$
[算子估计](../../lean/SlabHeat3D/CoincidentNorm.lean)使用 (84) 的二点差界和刚度的绝对行列和，得到 $\|J\|\le C_\nu\epsilon$ 和 $\|R\|\le C_\nu\epsilon^4$，全程不交换 $D_\Delta$ 与 $\Delta_q$。

[能量坐标收缩](../../lean/SlabHeat3D/CoincidentChart.lean)对标记累积量逐槽使用多线性。把 (130) 的三个逆能量位置行读回 $q_l$，最后一条能量腿按正向坐标展开。[物理行](../../lean/SlabHeat3D/CoincidentRead.lean) 给出 $p(v)Jh(w)^T+p(v)R q(w)^T$ 的逐点对角，这里的 $q(w)$ 是传播行的位置分量，$h(w)=q(w)G$。所有配对为双线性。

[交换两腿](../../lean/SlabHeat3D/CoincidentExchange.lean)时仅对 $J$ 用对称性。由 $h'=-p$ 得到 $-c'_i$，其中 $c_i=(h(v)Jh(w)^T)_{ii}$。[逐行界](../../lean/SlabHeat3D/CoincidentBounds.lean) 对 $s\ge0$ 给 $|c_i|+|c_i'|\le C\epsilon$，每个有向余项至多 $C\epsilon^4$，常数只依赖钉扎和输入矩阵界。[能量行上的等式](../../lean/SlabHeat3D/CoincidentReturn.lean)允许剩余两腿给任意对交换不变的权。十二个有序选择按标签分成六对。[物理检查](../../lean/PhysicalStatementChecks.lean)包括四位置全同、末腿读动量和两条剩余行读同一能量向量。

上段完成 (149)–(150) 中选出的同点收缩。下面沿 (125) 在同一传播行上证明 (151)。

## R17 空间平方平均

对应 [R17 (150)–(152)](../rounds/ROUND17_RIGHT_SOURCE.md#L65-L98)。写 $U=K_H^{1/2}$，$N=-K_H\Delta_q K_H$，$D_\Delta=\operatorname{diag}(\Delta_q)$（取对角矩阵）。由 (149) 得 $J=N/\epsilon-3D_\Delta$。[能量矩阵](../../lean/SlabHeat3D/MeanBlocks.lean)和[两侧读取](../../lean/SlabHeat3D/MeanRead.lean)给出 (125) 所用矩阵 $E$ 的精确关系
$$
\epsilon^2 E=\begin{pmatrix}0&(NU^{-1})^T\\ NU^{-1}&0\end{pmatrix}.
$$
逆平方根乘在右边。由 (150)，$c'_i/\epsilon$ 等于 $3/\epsilon$ 乘以 $D_\Delta$ 的两种交换读取之和，再减去传播后的 $E$ 的同点读取。[对角误差](../../lean/SlabHeat3D/MeanDiagonal.lean)和[平方平均界](../../lean/SlabHeat3D/MeanEstimate.lean)把前者的均方根控制在 $C\epsilon$。后者正好可用 [(125) 的交换比较](../../lean/SlabHeat3D/Mixed44Exchange.lean)和 [(94)–(96) 的反向包分离](../../lean/SlabHeat3D/Transfer44Limit.lean)，保留普通行与带 Hessian 的行。

[端面及 (113) 镜像奇波包](../../lean/SlabHeat3D/MeanInputs.lean)由有限平移逼近接入。[线性组合](../../lean/SlabHeat3D/MeanWeights.lean)保留 [(119) 的实际频率权和 $n/(n+1)$](../../lean/SlabHeat3D/MeanTotal.lean)。在 $n\epsilon_n^2\to\ell>0$ 和原横向尺寸条件下，正耦合及 Hartree 小量条件最终成立。[尾段等同](../../lean/SlabHeat3D/MeanTail.lean)允许略去有限个尺寸。[原输入定理](../../lean/SlabHeat3D/MeanPhysical.lean)给出每个固定测试列和频率 $\eta$、几乎每个 $a\in(0,B)$、同时对所有 $v<w$ 的
$$
V^{-1}\sum_i |c_i'(na)/\epsilon_n|^2\longrightarrow 0.
$$

[时间支配收敛](../../lean/SlabHeat3D/MeanLimit.lean)用于上式的平方根。[两条剩余传播行](../../lean/SlabHeat3D/MeanLift.lean)按原顺序张量相乘，由帧界控制[原时间积分](../../lean/SlabHeat3D/MeanTime.lean)。记其归一化 Hilbert–Schmidt 范数为
$$
\left|\int_{L_n}^{Bn} e^{i\eta s/n}\sum_i -c'_i(s)\,y_i(s)\otimes z_i(s)\,ds\right|_V .
$$
[已验证的强度](../../lean/SlabHeat3D/MeanStatement.lean)是固定 $\eta$ 时为 $o(\epsilon_n n)$，且对 $\eta$ 和 $L_n\ge0$ 一致为 $O(\epsilon_n n)$。未对测试列取外极限。

上式仅处理同点导数项。下文将两种有序余项放回，按原文分部。

## R17 同点项的生成元分部

对应 [R15 (130)](../rounds/ROUND15_SIXTH_WINDOW.md#L23-L28) 和 [R17 (149)–(154)](../rounds/ROUND17_RIGHT_SOURCE.md#L49-L120)。本段的 $K_{\rm same}$ 只包括四点块读取一条 $i$ 腿和三条同点 $q_l$ 腿的部分。以下用 $L$ 表示原文的下截点 $U$，用 $W=K_H^{1/2}$ 表示能量平方根。

**标签与符号。** [原有序和](../../lean/SlabHeat3D/Parts152Return.lean)先选四条行中的微分行，再从剩余三条中选入块的行。[交换标签](../../lean/SlabHeat3D/Parts152Orders.lean)将十二项合为[六个严格递增对](../../lean/SlabHeat3D/Parts152Labels.lean)。交换可能颠倒两个剩余标签，取对称部分后两种顺序相同。即使行数值相同，重数仍保留。[逐对收缩](../../lean/SlabHeat3D/Parts152Energy.lean)从真实 Gibbs 四点累积量得到 $-c_i'$ 和两个有序余项。

**分部。** 令 $D$ 为物理坐标下的谐漂移，$Y(s)=e^{i\xi s}\sum_i c_i(s)y_i(s)\otimes z_i(s)$，$Q_{vw}=\int_L^T Y(s)\,ds$。由[两行的导数](../../lean/SlabHeat3D/Parts152Rate.lean)及[生成元与积分换序](../../lean/SlabHeat3D/Parts152Drift.lean)，[原截段恒等式](../../lean/SlabHeat3D/Parts152Integral.lean)为
$$
\int_L^T e^{i\xi s}\sum_i -c_i'(s)y_i(s)\otimes z_i(s)\,ds
 = D^T Q_{vw}+Q_{vw}D+i\xi Q_{vw}+Y(L)-Y(T).
$$
把两个有序余项的积分加进右边的误差。求和并[取对称和镜像奇部](../../lean/SlabHeat3D/Parts152Odd.lean)，得到 $K_{\rm same}=(L_H+i\xi)Q+E_{\rm same}$。这里 $L_H$ 在物理二次系数上作用为 $D^T Q+QD$。[能量 Hessian](../../lean/SlabHeat3D/Parts152Chart.lean)用逆能量矩阵将 $X+X^T$ 换回两条能量腿，补偿 Wick 约定的 $1/2$，并核对生成元方向。

**范数。** [逐时及积分算子界](../../lean/SlabHeat3D/Parts152Pair.lean)先对两个剩余行使用帧界。[两个端点和两种有序误差](../../lean/SlabHeat3D/Parts152Bounds.lean)分别付 $O(\epsilon)$ 和 $O((T-L)\epsilon^4)$。由[镜像换中心](../../lean/SlabHeat3D/Parts152Center.lean)，真实与谐二次式相差的常数精确为零。再用已证的真实二次 Gram 界，得到[六对合计](../../lean/SlabHeat3D/Parts152Power.lean)
$$
\|\operatorname{mat}(Q)\|_{\rm op}\le C\epsilon(T-L),\qquad
|E_{\rm same}|_V+\|E_{\rm same}\|_*
 \le C(\epsilon+(T-L)\epsilon^4).
$$
常数只需钉扎参数和输入矩阵界。[从 (151) 回到生成元](../../lean/SlabHeat3D/Parts152Estimate.lean)时只需另付两端和频率项。令 $T=Bn,\ \xi=\eta/n$，[除以 $\epsilon n$ 后](../../lean/SlabHeat3D/Parts152Scale.lean)这部分至多 $C(2+B|\eta|)/n$。沿原尺寸序列用 [(151) 的极限](../../lean/SlabHeat3D/Parts152Limit.lean)和[有限和](../../lean/SlabHeat3D/Parts152Sum.lean)，得到[端面、波包和组合输入](../../lean/SlabHeat3D/Parts152Physical.lean)的 $|L_H Q|_V=o(\epsilon n)$。固定频率和测试列，允许非负下限随尺寸移动且最终不超过上限。

**真实源。** [逐频率等式](../../lean/SlabHeat3D/Parts152Source.lean)已把 $K_{\rm same}$ 的配对写成带末端相位的真实配对差、$-\epsilon BQ$ 的源配对和误差配对，保留原体积因子。这里 $B$ 在 $BQ$ 中表示扰动算子。尚须在原频率权下消去末端、使用端面秩界和处理扰动。

**截至上述分部步骤。** 当时尚须从 (148) 的完整截段识别这组有序项。下节完成该识别。

## R17 从完整截段识别同点项

[R17 (148)](../rounds/ROUND17_RIGHT_SOURCE.md#L30-L60) 的系数来自 [R15 (130)](../rounds/ROUND15_SIXTH_WINDOW.md#L23-L30)。记 $X$ 为保留原六槽次序、带相位在 $[L,T]$ 上积分的系数。原截段使用其对称平均。固定板上，对 $k=2,4$ 分别把所有大小为 $k$ 的保留标签集求和。每项取真实 Appell 多项式乘补集上的内部收缩。置换同时重标这两组标签，[整个和保持不变](../../lean/SlabHeat3D/Cut148Orbit.lean)。因此[求值和积分](../../lean/SlabHeat3D/Cut148Rows.lean)后可用 $X$，六槽平均的分母已抵消。单个保留集没有这个性质。

在原序中，前三槽是三个 $q_l$，后三槽是传播行。[二次项的补集有四腿](../../lean/SlabHeat3D/Cut148Split.lean)。记 $C_r$ 为其中真实四点块读到 $r$ 条传播行的多项式，$P$ 为两对协方差差的全部配对。于是
$$
\mathcal A_2(K_2)=C_1+C_2+C_3+P.
$$
[标签双射](../../lean/SlabHeat3D/Cut148Faces.lean)和[补集重标](../../lean/SlabHeat3D/Cut148Select.lean)表明，$C_1$ 中每个微分行 $v$ 恰有三个伙伴 $w$ 可选。三条同点腿全部进入四点块，余下两条行按原标签读取。[逐项展开](../../lean/SlabHeat3D/Cut148Layout.lean)并[求和](../../lean/SlabHeat3D/Cut148Order.lean)正好给 (149) 的同点块和 (150) 的有序系数。四个微分选择共给十二项，包括标签不同而行相同的情形。没有额外的 $3!$ 或 $2!$。

[坐标变换](../../lean/SlabHeat3D/Cut148Chart.lean)和[有限窗积分](../../lean/SlabHeat3D/Cut148Integral.lean)给每个有序物理矩阵。真实 Gibbs 反射不变性和四行符号乘积 $-1$ 给[逐项镜像奇性](../../lean/SlabHeat3D/Cut148Mirror.lean)。[换中心](../../lean/SlabHeat3D/Cut148Center.lean)时，两腿 Appell 对称，Hessian 的转置和恰消去二次式的 $1/2$。由此证明 $C_1$ 正是前节的同点多项式。

[原式回代](../../lean/SlabHeat3D/Cut148Source.lean)保留 $0<\nu,\ 0<\epsilon,\ 3\epsilon<\nu^4,\ n>0,\ 0\le L\le T$，输入对称且镜像奇。记 $\mathcal R$ 为原真实源读数，$F$ 为 (152) 中 $Q$ 所给的二次式，$E_s$ 只含同点分部误差，$D$ 是 Hartree 扰动，$r(t)$ 为 $F$ 与时刻 $t$ 的真实源在动量反演下的双线性配对，尚未除以体积 $V=(n+1)M^2$。逐频率有
$$
\begin{aligned}
\mathcal R(Z)={}&\mathcal R(\widehat Z)+\mathcal R(\mathcal A_4(K_4))
 +\frac{e^{i\xi T}r(T)-r(0)}{V}
 -\epsilon\mathcal R(DF)+\mathcal R(E_s)\\
 &+\mathcal R(C_2)+\mathcal R(C_3)+\mathcal R(P).
\end{aligned}
$$
上式给出精确分拆。下节从真实源中消去 $P$。$C_2,C_3$ 的估计、四次修正、(147) 配对和完整的 (152)–(154) 仍待证。

## R17 两对协方差差的收缩

[R17 §3](../rounds/ROUND17_RIGHT_SOURCE.md#L47-L54) 在 [R15 (133)](../rounds/ROUND15_SIXTH_WINDOW.md#L67-L71) 中为每条内部二点边保留一个 $O(\epsilon^2)$ 因子。这里的 $P$ 指上节 (148) 中两对 $\Delta$ 的真实二次 Appell 多项式，$K_P$ 是按 (130) 原次序收集的系数。保留原板体积 $V=(n+1)M^2$。

**配对和图。** [选腿](../../lean/SlabHeat3D/Double148Labels.lean)先固定两个保留标签。在余下四个标签中，含最小标签的那一对先读，另两腿组成第二对。这样三种配对各出现一次。将六个标签依次放到两条自由腿和两对内部腿，[坐标双射](../../lean/SlabHeat3D/Double148Contract.lean)允许不同标签取相同坐标。[收集等式](../../lean/SlabHeat3D/Double148Collect.lean)直接展开上一节的 `paired148`。对 (130) 的每个微分选择，[原行张量](../../lean/SlabHeat3D/Double148Tensor.lean)与[内部收缩](../../lean/SlabHeat3D/Double148Glue.lean)给两个顶点、一条动量边、两条内部边和两条自由腿。

**平方和体积。** [平方恒等式](../../lean/SlabHeat3D/Double148Square.lean)将自由腿接到共轭图。四个顶点分别是两份 $i,l$。每份有原动量边，另有跨份自由边，故合图连通。每个顶点在原图上有三腿和一条动量边。连接后仍为四度，自环计两次。[连通与偶度](../../lean/SlabHeat3D/Double148Graph.lean)对所有置换成立。由[真实协方差差的坐标变换](../../lean/SlabHeat3D/Double148Gap.lean)、[行算子界](../../lean/SlabHeat3D/Double148Rows.lean)及[行矩阵乘积](../../lean/SlabHeat3D/Double148Frame.lean)，每条内部边的算子范数至多 $C\epsilon^2$。对八条边用 [Euler 界](../../lean/SlabHeat3D/Double148Euler.lean)，得到每个有序项逐时的 HS 平方至多 $VC\epsilon^8$。这里 $C$ 只依赖钉扎参数和输入的算子界。

**原截段。** 对 $0\le L\le T$，[取范数再积分](../../lean/SlabHeat3D/Double148Integral.lean)。有限选腿求和后，[系数界与真实 Gibbs 界](../../lean/SlabHeat3D/Double148Bound.lean)给
$$
 V^{-1/2}\|K_P\|_{\rm HS}\le C(T-L)\epsilon^4,\qquad
 \left(V^{-1}\mathbb E_\mu |P|^2\right)^{1/2}
 \le \sqrt{2 C_{\rm Gram}}\,C(T-L)\epsilon^4 .
$$
第二个界使用已有的真实累积量 Gram 估计。没有对整个 Gibbs 密度作体积一致比较，也没有用不同次数正交。

**真实源及原极限。** [源配对](../../lean/SlabHeat3D/Double148Read.lean)只再乘 $\sqrt{T/(n+1)}$。在 $T=Bn$ 下，$n\epsilon^4=(n\epsilon^2)\epsilon^2\to0$。[可测性](../../lean/SlabHeat3D/Double148Frequency.lean)与[频率支配](../../lean/SlabHeat3D/Double148Limit.lean)允许按原权积分。[线性](../../lean/SlabHeat3D/Double148Linear.lean)来自 (130) 中恰有一条行依赖输入，所以[端面和波包](../../lean/SlabHeat3D/Double148Inputs.lean)可逐个带回原权。[组合输入定理](../../lean/SlabHeat3D/Double148Total.lean)保留 $n/(n+1)$。每个固定列表的双 $\Delta$ 读数最终可积且积分趋零，允许 $L=L_n$ 随板移动。再乘 (119) 的 $\epsilon^2(n+1)$ 仍趋零。

[逐板等式](../../lean/SlabHeat3D/Double148Remove.lean)在原零下限把剩余频率项明确写为四次项、同点项和另两类四点项。去掉双 $\Delta$ 只改变一个趋零的带号积分，因而[不改变固定列表的尺寸上极限](../../lean/SlabHeat3D/Double148Transfer.lean)。[中窗定理](../../lean/SlabHeat3D/Double148Middle.lean)随后才撤去测试列表。这里已消去 (154) 中的一个完整来源。完整 (152) 还需 $C_2,C_3$ 的界，(153) 的谐源配对和 (154) 的其余真实源配对仍待证。

## R17 两类混合四点收缩

[R17 §3](../rounds/ROUND17_RIGHT_SOURCE.md#L47-L54)按 (130) 中被四点累积量读取的 $i$ 腿数 $r$ 分类。这里处理 $r=2,3$。$r=1$ 另用 (149)–(152) 的同点分部。记 $V=(n+1)M^2$。保持 $n\le RM$、$0\le L\le T\le Bn$、输入算子范数至多 $D$。固定 $\nu>0,B,R,D$ 后，原位置衰减给统一的小耦合范围。下列常数与尺寸、截段和实频率无关。

**先固定相对位移。** [标签分拆](../../lean/SlabHeat3D/Four148Labels.lean)把保留的两条腿和收缩的四条腿分别按原序排列。[两类位置](../../lean/SlabHeat3D/Four148Shape.lean)均可用首条 $q_l$ 作中心。[四腿换回物理坐标](../../lean/SlabHeat3D/Four148Chart.lean)后，该腿给位置指标的精确选择。其余三腿保留各自的位置或动量分量。对每组分量 $b$，以 $W_b(d,l)$ 记相对位移 $d$ 的四点块。[谐端为零](../../lean/SlabHeat3D/Four148Weight.lean)，所以 R21 §2 已证的累积量差界给
$$
 \sum_d\sup_l |W_b(d,l)|\le \epsilon C_\nu .
$$
[位移展开](../../lean/SlabHeat3D/Four148Offsets.lean)在板外取零。坐标重合时仍按原标签求和。[原系数等式](../../lean/SlabHeat3D/Four148Collect.lean)和[固定偏移的矩阵](../../lean/SlabHeat3D/Four148Board.lean)将此展开接回未经平均的 (130)。撤去对称平均只在此前已证的完整多项式求值处使用。

**两类矩阵。** [物理位置列](../../lean/SlabHeat3D/Four148Decay.lean)由刚度乘位置协方差列恢复，使用真实边界行和界。普通传播行的两个分量都受 $C d(t)$ 控制，其中 $d(t)=(1+t)^{-14/13}$。[偏移保持算子界](../../lean/SlabHeat3D/Four148Shift.lean)。最后两条收缩腿都来自 $i$，标签不同，至多一条携带输入 Hessian。取其中一条普通行的最大元界，对其余两条边在两个方向各用平方和界。这给出原文三条边逐元积的算子界。

- $r=3$ 时三条边都是偏移后的传播行，与 $p(v)$ 读对角，余下两条 $q_l$。
- $r=2$ 时三条边包括 $p(v)$，另一条被读取的 $q_l$ 只给至多一的选择因子。按 $l$ 求行平方和后再接两条自由行。

[接回自由行](../../lean/SlabHeat3D/Four148Attach.lean)时只出现一次 $\sqrt V$，由[原 HS 归一化](../../lean/SlabHeat3D/Four148Norm.lean)消去。[固定偏移估计](../../lean/SlabHeat3D/Four148Estimate.lean)按[所有标签和偏移求和](../../lean/SlabHeat3D/Four148Sum.lean)后，逐时界为 $C\epsilon d(t)$。取范数后积分，$\int_0^\infty d(t)\,dt=13$。由[两类积分系数和真实 Gibbs 界](../../lean/SlabHeat3D/Four148Bound.lean)，对 $r=2,3$ 分别有
$$
 V^{-1/2}\|K_{2,r}\|_{\rm HS}\le C\epsilon,\qquad
 \left(V^{-1}\mathbb E_\mu|\mathcal A_2(K_{2,r})|^2\right)^{1/2}\le C'\epsilon .
$$

**代回 (119)。** [真实源配对](../../lean/SlabHeat3D/Four148Read.lean)至多再付 $\sqrt{T/(n+1)}$。对 $T=Bn$，[逐频率控制](../../lean/SlabHeat3D/Four148Limit.lean)与[原组合输入](../../lean/SlabHeat3D/Four148Total.lean)给出每个固定列表上两类积分各自趋零，允许频率无关的移动下限。乘原前因子 $\epsilon^2(n+1)$ 后仍趋零。[零下限的中窗定理](../../lean/SlabHeat3D/Four148Middle.lean)保留真实六阶时间积分，仅把低次频率积分缩到完整四次修正与同点二次项的带号和。先保持每个固定列表的尺寸上极限，再撤去列表。剩余两项仍须按 R17 §§2、4 处理。

## R17 四次修正中的两条同点腿

**原文位置。** [R17 (148) 与 §2](../rounds/ROUND17_RIGHT_SOURCE.md#L33-L45) 对真实源的第一种收缩，供 [(154)](../rounds/ROUND17_RIGHT_SOURCE.md#L105-L122) 和 R21 (190)。沿 [R15 (130)–(131)](../rounds/ROUND15_SIXTH_WINDOW.md#L23-L38) 先作第一次时间积分。

**按标签分类。** 固定 (130) 的微分腿，六条有序腿中前三条来自 $l$，后三条来自 $i$。[取补集](../../lean/SlabHeat3D/Quartic148Labels.lean)将保留的四条腿和内部一对一一对应。[原系数恒等式](../../lean/SlabHeat3D/Quartic148Classes.lean#L27)按内部一对中 $i$ 腿的条数 $r=0,1,2$ 求和。相同坐标的不同标签仍各计一次。记三项为 $K_{ll},K_{il},K_{ii}$。

**两条 $l$ 腿。** 在此情形，另外一条 $l$ 腿保留。把 $\mathbf1_{[L,T]}(s)e^{i\xi s}$ 作为模至多一的时间权，[首次积分](../../lean/SlabHeat3D/Quartic148Path.lean)由 (131) 的平稳路径平方积分给出 $C\sqrt T$。对每个微分位置，[精确等式](../../lean/SlabHeat3D/Quartic148Left.lean#L54)允许积分后再读取动量列 $l$，[乘对角差并换为位置行](../../lean/SlabHeat3D/Quartic148Slice.lean)只付 $C\epsilon^2$。全程使用未对称张量。由[统一累积量 Gram 矩阵](../../lean/SlabHeat3D/Quartic148Power.lean)限制到这些有序标签，保留阶乘归一化，[得到](../../lean/SlabHeat3D/Quartic148Bound.lean#L31)
$$
 V^{-1/2}\|K_{ll}\|_{\rm HS}\le C\epsilon^2\sqrt T,\qquad
 \left(V^{-1}\mathbb E_\mu|\mathcal A_4(K_{ll})|^2\right)^{1/2}
 \le C'\epsilon^2\sqrt T .
$$
这里常数对有统一算子界的输入、允许的板和实频率一致。取 $0<T\le Bn$，$L\ge0$。真实源再乘的因子至多 $\sqrt{T/(n+1)}$。

**代回 (119)。** 取 $T=Bn$，由 $(\epsilon^2\sqrt{Bn})^2=B(n\epsilon^2)\epsilon^2\to0$ 得[带权极限](../../lean/SlabHeat3D/Quartic148Limit.lean)。[组合输入](../../lean/SlabHeat3D/Quartic148Total.lean)保留端面权、波包权和 $n/(n+1)$。每个固定列表上，乘 $\epsilon^2(n+1)$ 后该真实源积分仍趋零。[逐板带号分拆](../../lean/SlabHeat3D/Quartic148Split.lean)和[中窗极限](../../lean/SlabHeat3D/Quartic148Middle.lean#L82)取 $L=0$，先取尺寸上极限，再撤去列表。六阶时间积分保留。低次频率积分缩到 $K_{il}$、$K_{ii}$ 的真实四次读数与同点二次读数之和。只用了剩余和的可积性。另两类各自的带权极限和同点二次项接 (154) 仍待证。

## R17 跨点四次收缩

**调用位置。** [R17 §2 第二种收缩](../rounds/ROUND17_RIGHT_SOURCE.md#L43)读取一条 $l$ 腿与一条 $i$ 腿，供真实右槽 [(154)](../rounds/ROUND17_RIGHT_SOURCE.md#L105-L122)。记其在 (148) 中的完整系数为 $K_{il}$。

**物理协方差。** [位置分部](../../lean/SlabHeat3D/Static44Ward.lean)给出 [R10 (84)](../rounds/ROUND10_LONG_STATIC.md#L44-L51) 的等式 $\Delta_{qq}=-\epsilon K_H^{-1}\mu(\chi q^T)$。谐三次项因自洽消失，动量和混合块差为零。[R7 (58)](../rounds/ROUND7_STATIC_GIBBS.md#L38-L49) 的[插值绝对和](../../lean/SlabHeat3D/ForceStaticRows.lean)给 $\mu(\chi q^T)$ 的行和 $O(\epsilon)$。用[逆刚度的指数加权行和](../../lean/SlabHeat3D/SlabWeightedGreen.lean)，再由协方差对称性，[得到](../../lean/SlabHeat3D/Cross148Gap.lean#L27)
$$
 \sum_b|\Delta_{q_l b}|,\quad \sum_b|\Delta_{b q_l}|
 \ \le C\epsilon^2 .
$$
此处 $b$ 是物理坐标。保留 $\epsilon^2$ 在右边也覆盖 $\epsilon=0$。

**两条边。** [换回物理坐标](../../lean/SlabHeat3D/Cross148Chart.lean)后，新增边是 $\Delta_{q_l,\cdot}$ 与传播行的配对。[原标签](../../lean/SlabHeat3D/Cross148Labels.lean)保证它与 $p_{il}(v)$ 所读的腿不同，至多一条带输入 Hessian。令 $d(t)=(1+t)^{-14/13}$。若 $p_{il}(v)$ 来自普通行，用它的最大元 $Cd(t)$ 和新增边的归一化 HS 界 $C\epsilon^2$。否则新增边来自普通行，由绝对行和得最大元 $C\epsilon^2d(t)$，再用 $p_{il}(v)$ 的归一化 HS 界。[逐元积](../../lean/SlabHeat3D/Cross148Edge.lean#L47)在两种情形均付 $C\epsilon^2d(t)$。

**时间积分与真实源。** [精确选腿](../../lean/SlabHeat3D/Cross148Point.lean#L21)保留所有重数。[两组行张量积](../../lean/SlabHeat3D/Cross148Attach.lean)按 $l,l,i,i$ 的次序接回。由[逐时估计和可积性](../../lean/SlabHeat3D/Cross148Time.lean)，再用已有的统一累积量 Gram 界，[得到](../../lean/SlabHeat3D/Cross148Bound.lean#L23)
$$
 V^{-1/2}\|K_{il}\|_{\rm HS}\le C\epsilon^2,\qquad
 \left(V^{-1}\mathbb E_\mu|\mathcal A_4(K_{il})|^2\right)^{1/2}
 \le C'\epsilon^2 .
$$
常数对允许的板、有统一算子界的输入、$0\le L\le T\le Bn$ 及实频率一致。取 $T=Bn$，[带权极限](../../lean/SlabHeat3D/Cross148Limit.lean)接到[原组合输入](../../lean/SlabHeat3D/Quartic148Total.lean)。每个固定列表上，乘 $\epsilon^2(n+1)$ 后真实源积分仍趋零。[中窗定理](../../lean/SlabHeat3D/Cross148Middle.lean#L89)取 $L=0$，保留六阶时间积分，先取尺寸上极限再撤去列表。低次频率积分还含 $K_{ii}$ 的真实四次读数和同点二次读数，保留其带号和。

## R17 两条 i 腿的四次收缩

**调用位置。** [R17 §2 第三种收缩](../rounds/ROUND17_RIGHT_SOURCE.md#L44-L45)服务于[真实右槽 (154)](../rounds/ROUND17_RIGHT_SOURCE.md#L105-L120)。本轮在 (119) 中消去这一项，保持原测试、源和极限次序。

**行矩阵。** [按原标签求和](../../lean/SlabHeat3D/Inner148Integral.lean#L32)把 (148) 中这部分系数精确写成
$$
 K_{ii}=\sum_l e_l^{\otimes3}\otimes Y_l .
$$
这里 $e_l$ 是能量坐标中的物理位置行。对每种选腿，[逐时矩阵](../../lean/SlabHeat3D/Inner148Point.lean)依次乘转置的动量边、两行与 $\Delta$ 配对所得的对角矩阵、余下的传播行。输入矩阵有统一算子界时，[逐时界](../../lean/SlabHeat3D/Inner148Frame.lean)为 $C\epsilon^2$，因此[积分界](../../lean/SlabHeat3D/Inner148Mirror.lean#L22)为 $C(T-L)\epsilon^2$。在 $0\le L\le T=Bn$ 和 $n\epsilon^2$ 有界时得到统一常数。原输入的镜像奇性与协方差差的镜像不变性给出[整行的镜像奇性](../../lean/SlabHeat3D/Inner148Mirror.lean#L52)。

**换回谐 Wick。** [分拆](../../lean/SlabHeat3D/Inner148Change.lean#L53)保留全内收缩产生的常数，配对真实源后该常数精确为零。余下是每种选腿各收缩一对 $\Delta$ 的真实二次项。[读取行矩阵](../../lean/SlabHeat3D/Inner148TraceSize.lean)控制归一化系数，再用已有的累积量 Gram 界和真实源估计，得到[配对误差](../../lean/SlabHeat3D/Inner148Error.lean#L30)至多 $C\epsilon^2$，对频率一致。

**原权与极限次序。** [谐四次式](../../lean/SlabHeat3D/Inner148Harmonic.lean#L12)有三条同点位置腿。对真实源用 (120) 作一致支配，用 (121) 得到[逐频率界](../../lean/SlabHeat3D/Inner148Bound.lean#L13)。在 $\xi=\eta/n$ 时先固定 $r\ge1$ 取尺寸极限，再令 $r\to\infty$。[带权积分](../../lean/SlabHeat3D/Inner148Limit.lean#L20)分别用于端面和波包，按线性接回[原组合输入](../../lean/SlabHeat3D/Inner148Total.lean#L90)。乘 $\epsilon^2(n+1)$ 后每个固定列表上的积分仍趋零。[中窗定理](../../lean/SlabHeat3D/Inner148Middle.lean#L86)取 $L=0$，先取尺寸上极限再撤去列表。三类四次修正至此全部消去。仍须按 (152) 处理同点二次项，保留六阶时间积分。

## R17 同点二次项的两个端点

**调用位置。** 对 [(152)](../rounds/ROUND17_RIGHT_SOURCE.md#L88-L94) 中的 $Q$ 用[真实详细平衡](../rounds/ROUND17_RIGHT_SOURCE.md#L108-L115)。令 $T=Bn$、$\xi=\eta/n$、$V=(n+1)M^2$，记 $r(t)$ 为包含动量反演、尚未除以体积的真实配对。由[逐板等式](../../lean/SlabHeat3D/End152Balance.lean#L28)，同点读数等于
$$
 \frac{e^{i\xi T}r(T)}{V}-\frac{r(0)}{V}
 +[E_2,S_\eta]-\epsilon[BQ,S_\eta].
$$
本轮处理前两项。这里 $BQ$ 中的 $B$ 表示原文的扰动算子。

**末端。** 在 (150) 的两条收缩腿和余下的两条腿中，恰有一条带输入 Hessian。[保留原标签](../../lean/SlabHeat3D/End152Rows.lean)后，[逐时系数](../../lean/SlabHeat3D/End152Kernel.lean#L27)对输入复线性。只在固定板上按矩阵元展开。原端面与波包输入已有 [(88) 与时间测试的支撑](../../lean/SlabHeat3D/CombinedLate.lean)。[构造 $Q$](../../lean/SlabHeat3D/End152Delay.lean#L20)只叠加 $s\in[0,T]$ 的时间，故末端相位把总时间移到支撑消失区，包含等号。连续系数在该紧区间可积，原输入逐元频率可积，[交换积分](../../lean/SlabHeat3D/LatePhaseZero.lean)保留绝对可积性。镜像投影、谐 Wick 和真实反演配对均复线性。[原组合输入的末端积分](../../lean/SlabHeat3D/End152Total.lean#L33)逐板精确为零。

**初端。** 动量反演保持真实 Gibbs 律及 $\sigma$。[初端公式](../../lean/SlabHeat3D/End152Rank.lean#L19)只读取能量 Hessian 的端面动量对角，带 $1/2$ 与原浴符号。若矩阵算子界为 $D$，则
$$
 |r(0)|/V\le (2M^2)D/(2V)=D/(n+1).
$$
由 (152) 的 $O(\epsilon T)$ 界，对算子范数一致有界的各输入得到[频率一致的 $O(\epsilon)$](../../lean/SlabHeat3D/End152Bound.lean#L17)。按[线性](../../lean/SlabHeat3D/End152Linear.lean#L41)接回端面密度、每项波包权与 $n/(n+1)$。每个固定列表有可积的频率支配乘 $\epsilon$。由此[初端积分趋零](../../lean/SlabHeat3D/End152Limit.lean#L30)，乘有界的原前因子后仍趋零。

**代回。** [中窗定理](../../lean/SlabHeat3D/End152Middle.lean#L84)保留原来的六阶时间积分、列表及极限次序。两个源端点已消去，仍须把 $E_2$ 的估计接到频率积分，并按 [(154) 前的四次与二次分拆](../rounds/ROUND17_RIGHT_SOURCE.md#L117-L120)处理扰动。现阶段对剩下的带号和已证可积，尚未证明该和的积分趋零。

## R17 误差和扰动的四次部分

**调用位置。** [R17 (152)](../rounds/ROUND17_RIGHT_SOURCE.md#L88-L94)与[真实右槽 (154)](../rounds/ROUND17_RIGHT_SOURCE.md#L108-L120)。两个源端点已处理。记 $T=Bn$，$\xi=\eta/n$。下式中作用在 $Q$ 上的 $B$ 是原文的扰动算子。按谐 Wick 次数分解后，[逐板等式](../../lean/SlabHeat3D/Force152Read.lean#L23)保留
$$
 -\epsilon[(BQ)_2,S_\eta]+[E_2,S_\eta]-\epsilon[(BQ)_4,S_\eta].
$$

**完整误差。** $E_2$ 中的分部端点和两种有序收缩都保留唯一带输入矩阵的标签。[逐时线性](../../lean/SlabHeat3D/Error152Point.lean)延伸至时间积分和镜像投影。先证时间与频率联合可测，再取端点切片和时间积分，得到[真实源读数可测](../../lean/SlabHeat3D/Error152Meas.lean)。固定算子界的输入满足[频率一致估计](../../lean/SlabHeat3D/Error152Read.lean#L55)
$$
 |[E_2,S_\eta]|\le C\sqrt{T/(n+1)}\,(\epsilon+\epsilon^4T).
$$
由 $n\epsilon^2\to\ell>0$，$\epsilon^4T=B(n\epsilon^2)\epsilon^2\to0$。[带权消去](../../lean/SlabHeat3D/Error152Limit.lean#L57)包括两个分部端点。

**扰动四次部分。** 使用原来的 [Hartree 力分拆](../../lean/SlabHeat3D/ReturnFirstProjection.lean)。设 $H$ 为 $Q$ 的能量 Hessian，$e_l$ 为物理位置行。[四次 Wick 张量](../../lean/SlabHeat3D/Force152Tensor.lean#L21)对应
$$
 \epsilon(BQ)_4=\mathcal W_{H,4}\!\left(\sum_l e_l^{\otimes3}\otimes Y_l\right),
 \qquad Y_l=-\epsilon H_{p_l,\cdot}.
$$
这里 Wick 中心取谐参考律，源配对仍取真实 Gibbs 律。由 (152)，[整块行矩阵](../../lean/SlabHeat3D/Force152Frame.lean#L31)有 $C\epsilon^2 T$ 的算子界，且满足镜像奇性。沿允许序列此界一致有界。复用三条同点位置腿的图估计 (120)–(121)，[固定频率趋零并有一致支配](../../lean/SlabHeat3D/Force152Limit.lean#L27)。

**回到原式。** [端面与波包合并](../../lean/SlabHeat3D/Error152Total.lean#L89)对两项分别给出可积性和趋零，保留 $n/(n+1)$。乘有界的 $\epsilon^2(n+1)$ 后仍趋零。[中窗定理](../../lean/SlabHeat3D/Force152Middle.lean#L88)先取尺寸上极限再撤去列表，保留六阶时间积分。剩余低次项为 $-\epsilon[(BQ)_2,S_\eta]$，其中谐二次式的同点系数为 $-3d_l$，[定义](../../lean/SlabHeat3D/ForceDiagonal.lean)是 $d_l=\mu_H(q_l\partial_{p_l}Q)$。仍须用谐动量分部和伴随恒等式把它接到 (151) 的生成元小量，再做原权积分。


## R17 真实源的带号修正消失

**原式与范围。** [R17 (154)](../rounds/ROUND17_RIGHT_SOURCE.md#L108-L120)在 [R21 (190)](../rounds/ROUND21_MACRO_DENSITY.md#L137-L146) 中先用于完整时间段 $[0,T]$，其中 $T=Bn$。固定规定列表，端面密度、波包系数和 $n/N$ 已含在输入中，$N=n+1$。以下估计保留原尺寸、原 Gibbs 源和 $\xi=\eta/n$。

**对角系数。** 谐动量分部把 $d_l=\mu_H(q_l\partial_{p_l}Q)$ 读成 $\mu_H(q_lp_l Q)$。在能量坐标中，[动量行收缩](../../lean/SlabHeat3D/ForceDiagonalRead.lean#L56)与[位置行的漂移符号](../../lean/SlabHeat3D/PositionDriftSign.lean#L47)给出同一恒等式。两条位置腿分别贡献 $-d_l$，即
$$
 \mu_H\bigl(:q_l^2:_H L_H Q\bigr)=-2d_l.
$$
[逐点等式](../../lean/SlabHeat3D/Low152Adjoint.lean#L21)在系数矩阵上实现这一配对。用物理板体积 $V$ 归一化，令 $X$ 为镜像奇部 $Q$ 的有序物理系数矩阵，$\mathcal L X$ 对应 $L_H Q$。取对角再用[两次坐标变换的算子界](../../lean/SlabHeat3D/Low152Size.lean#L35)，得到
$$
 \left(V^{-1}\sum_l |d_l|^2\right)^{1/2}
 \le (1+1/\nu)^4 V^{-1/2}\|\mathcal L X\|_{\rm HS}.
$$
对称化的因子二由伴随等式中的二抵消。

**真实源和原权。** 二次 Wick 部分的系数为 $-3d_l$。谐中心和真实中心的差是常数，对源的读数为零。[真实平方协方差的行列和界](../../lean/SlabHeat3D/Low152Power.lean#L23)让源估计保留上述均方根。由 [六个标签对合并后的 (151)](../../lean/SlabHeat3D/Parts152Physical.lean)，固定 $\eta$ 时
$$
 \epsilon V^{-1/2}\|\mathcal L X\|_{\rm HS}
 = (n\epsilon^2)\frac{V^{-1/2}\|\mathcal L X\|_{\rm HS}}{\epsilon n}\longrightarrow0 .
$$
[频率支配](../../lean/SlabHeat3D/Low152Bound.lean)另用 $\epsilon\|\operatorname{mat}Q\|_{\rm op}$，通过线性把[端面密度和每个波包的可积权](../../lean/SlabHeat3D/Low152Weights.lean#L65)保留下来。常数可以依赖固定列表。[支配收敛](../../lean/SlabHeat3D/Low152Limit.lean#L42)只用最终可积性。

**带号积分。** [合并 (148) 各项](../../lean/SlabHeat3D/Right154Split.lean#L45)后，[同点项](../../lean/SlabHeat3D/Right154Limit.lean#L23)按末端减初端、加 $E_2$、减 $\epsilon BQ$ 回代。由原时间频率换序可知整个修正最终可积，减去已处理的各项就得到剩余二次项的可积性。[中窗定理](../../lean/SlabHeat3D/Right154Middle.lean#L37)在同一个存在量词下给出规定列表所需的 (154)、六阶时间积分可积性及
$$
 \lim_{m\to\infty}\limsup_n
 \left|L_{\rm mid}-\langle\bar J_0-\bar J_1\rangle_{\rm win}
 -\epsilon^2N\int_0^T j_{m,n}(t)\,dt\right|=0.
$$
这里 $j_{m,n}$ 仍是微观时间上的真实六阶读数。下一步要按 (188) 换成宏观长段密度，控制短段误差。宏观带号积分本身趋零还需要 R22–24。


## R21 合并输入的宏观密度和中窗公式

**同一个输入。** [R21 (187)–(190)](../rounds/ROUND21_MACRO_DENSITY.md#L110-L146)使用 (119) 的端面密度加上 $n/N$ 倍的波包和，其中 $N=n+1$。记 $m$ 为固定的测试列表编号。令 $j_{m,n}$ 为 (154) 回代后留下的真实六阶时间密度。下列估计的常数可以依赖 $m$。

1. [核对权重](../../lean/SlabHeat3D/Macro190Clock.lean)。端面频率密度由 (88) 的可积衰减控制，波包使用规定的 Schwartz 权。两者的时间核在 $B$ 及以后均为零。原板满足 $\epsilon\sqrt n$ 最终有界。
2. [识别输入](../../lean/SlabHeat3D/Macro190Single.lean)。端面沿用半轴 Hessian，波包沿用归一化卷绕包络和给定符号。按 [两次升阶和真实源的线性](../../lean/SlabHeat3D/Macro190Slice.lean)将权重放回矩阵，得到与 (181) 相同的读数。各频率积分可积，[合并](../../lean/SlabHeat3D/Macro190Total.lean#L24)保留列表重数和 $n/N$。短段与长段估计都作用于完成频率积分后的时间函数。
3. [按 (188) 重标度](../../lean/SlabHeat3D/Macro190Density.lean#L42)。取 $u_n=n^{9/10}$，
$$
 g_{m,n}(x)=n j_{m,n}(nx)\mathbf1_{nx\ge u_n}.
$$
在 $[0,B]$ 上有 $\|g_{m,n}\|_2\le C_m$，且 $\|n j_{m,n}(n\,\cdot)-g_{m,n}\|_1\le e_m(n)\to0$。[复积分换元](../../lean/SlabHeat3D/Macro190Rescale.lean#L21)给出
$$
 \left|\int_0^{Bn}j_{m,n}(t)\,dt-\int_0^B g_{m,n}(x)\,dx\right|\le e_m(n).
$$
由于 $\epsilon^2N\to\ell$，乘回原前因子仍趋零。

**代回中窗。** [保留 (119) 内部的最终估计](../../lean/SlabHeat3D/Macro190Return.lean#L25)，结合 (128) 和 (154)，对每个固定列表与每个 $r>0$，充分大时 (190) 绝对值内的误差范数小于原测试逼近误差乘其固定常数再加 $r$。因此每个尺寸上极限有界。撤去列表得到 [Lean 定理](../../lean/SlabHeat3D/Macro190Middle.lean#L60)
$$
 \lim_{m\to\infty}\limsup_n
 \left|L_{\rm mid}-\langle\bar J_0-\bar J_1\rangle_{\rm win}
       -\epsilon^2N\int_0^B g_{m,n}(x)\,dx\right|=0.
$$

**供 R22–24 调用。** [逐板换序](../../lean/SlabHeat3D/Macro190Source.lean#L32)给出充分大时
$$
 \int_{\mathbb R}[\mathcal A_6 X_2,S_\eta]\,d\eta
 =\int_0^{Bn}j_{m,n}(t)\,dt .
$$
这里 $X_2$ 用原合并输入、完整首段和原相位，右槽是完整真实源。[与宏观积分的差](../../lean/SlabHeat3D/Macro190Source.lean#L64)对每个固定列表趋零。还须按 [R22 (200)](../rounds/ROUND22_LOCAL_CONTACTS.md#L138-L151)、[R23 (210)](../rounds/ROUND23_ONE_LEG.md#L126-L146) 和 [R24 (211)–(227)](../rounds/ROUND24_DRESSED.md)证明该带号积分趋零。平方可积界本身允许非零积分。

## R22 带号截断和固定层标签

### 从 (186) 到 (200) 的第一步

固定 (119) 中的列表 $m$，令 $P_{L,m,n}(\eta)$ 为[原等式的保留读数](../../lean/SlabHeat3D/Tail200Retained.lean#L22)。它含初始 $[\mathcal A_6 X_2-O_6 X_2,S_\eta]$，再加 $l=2,\ldots,L$ 各层乘 $\epsilon^{l-2}$ 的平均和真实生成元余项。令 $A_{m,n}(\eta)=[\mathcal A_6 X_2,S_\eta]$。已按 [R21 (186)](../rounds/ROUND21_MACRO_DENSITY.md#L103-L108) 证明

$$
\lim_{L\to\infty}\limsup_n
\left|\int (A_{m,n}-P_{L,m,n})\,d\eta\right|=0,\qquad
\lim_{L\to\infty}\limsup_n
\left|\int_0^B g_{m,n}(x)\,dx-\int P_{L,m,n}\,d\eta\right|=0.
$$

- [带号恒等式](../../lean/SlabHeat3D/Tail200Gap.lean)把差写为下一层真实输入减端点和，从而按初始系数作复线性合并。端点参与该等式，原 (186) 在共同频率积分后使用端点消失。[次数和时长预算](../../lean/SlabHeat3D/Tail200Schedule.lean)仍随尺寸增长。
- [端面与波包](../../lean/SlabHeat3D/Tail200Single.lean)各用自身时钟。在[原合并矩阵](../../lean/SlabHeat3D/Tail200Total.lean)中，每个波包仍乘 $n/(n+1)$。先固定列表，再分配误差，没有对列表长度的一致性要求。
- [两条极限](../../lean/SlabHeat3D/Tail200Limit.lean#L47)均另证充分大的 $L$ 下范数列对尺寸最终有界。相应的两个被积读数最终可积。第二条用上轮已证的 [宏观截点误差](../../lean/SlabHeat3D/Macro190Source.lean#L64)。这里与 (190) 一样，宏观积分本身不含外面的 $\epsilon^2N$。

### (191) 的重组和逐标签界

[R22 §1](../rounds/ROUND22_LOCAL_CONTACTS.md#L15-L24) 要在对称化前判断哪些腿同次产生。[标签序列](../../lean/SlabHeat3D/Layer191Labels.lean#L20)逐次记录被微分的腿，将它换到首位，读取同一点动量并带负号送出三条位置腿。三条新腿位于前三槽，其余旧腿依交换后的顺序保留。第一层从原二次 Hessian 的一半出发。所有选择求和后再对称化，[恰得](../../lean/SlabHeat3D/Layer191Normalize.lean#L29) $U_{j+1}=n^{-j/2}X_{j+1}$ 和 $V_{j+1}=n^{-(j+1)/2}Y_{j+1}$，其中 $j\ge0$。传播保留各层原时长、相位和三角权。

每一种选择分别用[三腿积分估计](../../lean/SlabHeat3D/Layer191Size.lean)与 [逐层归一化](../../lean/SlabHeat3D/Layer191Bound.lean)。对每个固定正层和固定列表，[原频率输入](../../lean/SlabHeat3D/Layer191Envelope.lean)给出[同一个可积函数](../../lean/SlabHeat3D/Layer191Physical.lean#L34)，在充分大尺寸下逐频率控制所有选择的 $|U|_V+|V|_V$。此处只控制整个张量的范数。

**余项。** [R22 (193)](../rounds/ROUND22_LOCAL_CONTACTS.md#L26-L45) 还需带偏移的两腿读取及额外时长衰减，继而区分两旧、一新一旧和两新。须保留 (194) 的二阶一体项、(197) 的同组三腿返回及 (198) 的初始四阶修正，才能把 $P_L$ 换成 [(199)](../rounds/ROUND22_LOCAL_CONTACTS.md#L126-L149) 的读数并完成 (200)。本轮没有证明宏观积分消失。

## R22 偏移读取和两条旧腿

[R22 §2](../rounds/ROUND22_LOCAL_CONTACTS.md#L26-L45) 在每条带标签的 (191) 上指定两腿和两个物理分量，保留共同格点。固定列表 $m$、层 $l=j+1$。设 $Z_l(h)$ 为这一次读取的体积归一化范数乘 $\sqrt n$。额外时长 $h\ge0$ 与已经使用的各层时长之和须在 $(B+1)n$ 内。

**偏移与开边界。** [物理读取](../../lean/SlabHeat3D/Read193Offset.lean#L17)按整数法向差和两个横向模差识别。估计时先将各行平移写成排列，这样单腿分析算子的范数不变。最后[限制到有效的法向配对](../../lean/SlabHeat3D/Read193Layout.lean)，越过开边界的行置零。零偏移恰为 R20 的同点读取。整个过程保留开板传播。

**(193) 的两项。** Lean 对每个标签选择分别证明[原估计所需的递推](../../lean/SlabHeat3D/Read193Step.lean#L21)，在限制有效行之前对排列后的读数作归纳。因此上一层的控制量也允许包含随后被删的无效行。直接对每种选择给界，省去显式取最大值。

- 至少一条新腿时，[读取一条新腿并保留一条自由新腿](../../lean/SlabHeat3D/Read193Fresh.lean)，用两时矩阵的逐元衰减。[积分](../../lean/SlabHeat3D/Read193FreshTime.lean)保留 $d(t+h)$。第一层只可能落在这一类。
- 两条旧腿时，三条新腿全部可用于 (167)。[平方积分](../../lean/SlabHeat3D/Read193OldTime.lean)中保留上一层在 $t+h$ 的对应读数，得到 $(n^{-1}\int_0^{R_l}Z_{l-1}(t+h)^2\,dt)^{1/2}$ 这一项。两项均带原证明允许的固定层系数。

**代入原矩阵。** [逐层归纳](../../lean/SlabHeat3D/Read193Induction.lean#L24)使用 (191) 的系数界和 $n^{-1/2}$ 时长归一化。在 [(119) 的同一输入](../../lean/SlabHeat3D/Read193Physical.lean#L34)上，存在可积的频率上界 $b_{m,l}(\eta)$，充分大尺寸下对所有标签、偏移和允许的 $h$ 有

$$
 Z_l(h)\le b_{m,l}(\eta)(1+h)^{-1/13}.
$$

两条旧腿在 $h=0$ 还可将最后因子换成
$(n^{-1}\int_0^n (1+t)^{-2/13}\,dt)^{1/2}$。
[该因子趋零](../../lean/SlabHeat3D/Read193Delay.lean#L49)，于是已证 [(192) 的两旧腿情形](../../lean/SlabHeat3D/Read192Old.lean#L25)。含新腿时将最后一次积分限制在 $t>D$，对应的 $Z_l(0)$ 至多为 $b_{m,l}(\eta)(1+D)^{-1/13}$。[截点可在固定层统一撤去](../../lean/SlabHeat3D/Read192Old.lean#L51)。两条新腿的完整读取仅需有界，已满足。

**仍缺的消去。** 一新一旧还要固定有限时间，按 [R22 §2](../rounds/ROUND22_LOCAL_CONTACTS.md#L42-L44) 对固定时间传播和刚度的矩阵函数作算子范数下的有限距离逼近，把旧腿与升阶所读动量配成前一层的一对偏移读取，撤去逼近并支配积分。还要在 $t=0$ 处理 $U_l$ 含旧腿的三腿读取。这些步骤用于 [(197)–(198)](../rounds/ROUND22_LOCAL_CONTACTS.md#L108-L124)。完整 (192)、(199) 的替换和 (200) 仍待证。

## R22 有限距离逼近和零时读取

[R22 (193) 后的原段](../rounds/ROUND22_LOCAL_CONTACTS.md#L44)先删除晚时，再固定时间处理 (192) 的一新一旧。这里验证其中静态矩阵的一致逼近及其在出生时的两个读数。沿用原板单位弹簧、$\nu>0$、$\epsilon\ge0$、$3\epsilon<\nu^4$，法向不封口。

1. [刚度谱](../../lean/SlabHeat3D/Read192Spectrum.lean#L15)落在 $[\nu^2,\mathrm{forwardCost}(\nu,1)^2]$。下端由 pinning 给出，上端用已证正平方根的欧氏界。刚度本身只走一步。[乘积的支撑半径相加](../../lean/SlabHeat3D/Read192Range.lean#L18)，故 $P(K_H)$ 只连接原板距离不超过 $\deg P$ 的格点。
2. 在这个共同区间分别逼近 $\sqrt x,1/\sqrt x,1/x$。[连续谱演算](../../lean/SlabHeat3D/Read192Roots.lean#L28)把标量误差平方的上界变成矩阵序界，再代回任意向量。由此得到[两个根](../../lean/SlabHeat3D/Read192Roots.lean#L71)和[逆](../../lean/SlabHeat3D/Read192Roots.lean#L92)的欧氏算子范数误差至多 $\delta$。多项式在选取 $n,M,\epsilon$ 之前确定。
3. [零时新腿系数](../../lean/SlabHeat3D/Read192Birth.lean#L20)在位置读取时为 $(K_H^{-1})_{ij}$，动量读取时为零。旧腿位置行取 $K_H^{-1/2}$，动量行保留单位阵。[两种读取的共同半径](../../lean/SlabHeat3D/Read192Birth.lean#L53)只依赖 $\nu,\delta$，误差对每个向量满足欧氏平方和界，无体积损失。

下一步把 $K_H^{1/2}$ 接入原端面摩擦下的传播。还须控制行张量积替换误差，对每个固定位移把旧腿与升阶前的动量在 $V_{l-1}$ 上配对，使用 (193) 的 $O_l(n^{-1/2})$ 界。固定时间先送回近似，再作有界时段的支配积分。零时两矩阵的逼近本身还没有证明 $U_l$ 上含旧腿的三腿同点读取为 $o(1)$。

## R22 固定时间传播和升阶读取的替换

[R22 (193) 后证明 (192) 的段落](../rounds/ROUND22_LOCAL_CONTACTS.md#L44)在删去晚时后固定 $t$。本轮沿矩阵指数级数推进到替换误差。保留单位弹簧、$\nu>0$、$0\le\epsilon$、$3\epsilon<\nu^4$ 和原开板。以下半径可以依赖 $\nu,t$ 及精度，均在 $n,M,\epsilon$ 之前选定。

**固定时间传播。** [系数流的矩阵](../../lean/SlabHeat3D/Read192Exponential.lean#L18)等于 $\exp(tC^\top)$，其中 $C$ 是能量坐标下的原生成元。[替换平方根](../../lean/SlabHeat3D/Read192Generator.lean#L49)时保留两端摩擦，端面重合也适用。由原生成元的欧氏界，标量指数级数的尾一致控制矩阵尾。[逐项控制有限和](../../lean/SlabHeat3D/Read192Series.lean#L49)只用乘积差，不要求两个生成元交换。[所得传播近似](../../lean/SlabHeat3D/Read192Flow.lean#L38)的支撑半径不超过截断长度乘生成元近似半径。

**新旧两行。** 新腿的[两点矩阵](../../lean/SlabHeat3D/Read192Timed.lean#L51)以出生点为首指标。旧腿若直接取能量坐标，位置分量还不能代入 (193)。为此先右乘正向坐标矩阵，逼近所得权重 $L$，再右乘精确的逆坐标矩阵。[展开式](../../lean/SlabHeat3D/Read192MixedRows.lean#L27)只读取附近格点的初时位置、动量。[两行替换](../../lean/SlabHeat3D/Read192MixedRows.lean#L71)给出共同半径和权重的算子界，逆平方根仍按真实矩阵作用。

**代回升阶。** 对上一层张量 $X$，记 $Y$ 为升阶、传播后的原两腿偏移读取，$Z_R$ 为用上述两行替换后、保留出生点求和的局部项。把未标记腿的传播移到读取之后用收缩控制。对两项乘积差分别应用[行算子界和动量切片平方和](../../lean/SlabHeat3D/Read192StackBound.lean#L60)。于是对任意 $\delta>0$ 存在 $R$，使[原式的替换界](../../lean/SlabHeat3D/Read192Replace.lean#L54)在 $t\ge0$ 固定时给出

$$
  \frac{\|Y\|_2}{\sqrt V}
  \le \frac{\|Z_R\|_2}{\sqrt V}+
      \delta\,\frac{\|X\|_2}{\sqrt V}.
$$

这里 $V=(n+1)M^2$，开板偏移可能再删掉无效行。在 (192) 中 $l\ge2$，$X$ 取 $V_{l-1}$ 的同一带标签项，先把被求导的腿换到首位。升阶的负号不改变范数。上式是在本层积分前使用的界，(192) 的 $\sqrt n$ 与本层系数 $1/\sqrt n$ 抵消。未引入额外体积费用。

**尚缺。** [局部项的平方和](../../lean/SlabHeat3D/Read192Stack.lean#L51)仍保留出生点和旧行。要对固定 $R$ 按位移拆分，证明上一层读数足以使该项趋零，再撤去近似。半径可随 $t$ 变化，原文在撤去近似后才对有界时段支配积分。晚时用已证截断。升阶处含旧腿的三腿读取也待接合。没有据此宣布 (192) 完成。

## R22 含旧腿的两腿读取

[R22 §2](../rounds/ROUND22_LOCAL_CONTACTS.md#L26-L44) 的 (192) 已接回 (119) 的实际输入和 (191) 的未对称路径。[r22_192](../../lean/SlabHeat3D/Read192Physical.lean#L51) 取 $l=j+1\ge2$，允许任意指定标签、位置或动量分量和固定相对位移。共同格点仍参与求和，法向越界的行置零。对固定频率和固定列表，只要至少一腿的标签在最新三腿之外，就有
$$
  \sqrt n\,\frac{\|\mathrm{read}(V_l)\|_2}{\sqrt{V}}\longrightarrow0.
$$
根矩阵只在 $3\epsilon_n<\nu^4$ 时取值，缩放条件保证最终满足。两旧腿沿用[已有结论](../../lean/SlabHeat3D/Read192Old.lean#L25)。两新腿沿用 [(193)](../../lean/SlabHeat3D/Read193Physical.lean#L34) 的一致界和晚时估计，保留可能非零的贡献。

1. 固定本层时间和精度 $\rho>0$。两行替换后用[有限位移覆盖](../../lean/SlabHeat3D/Read192Box.lean#L21)同时展开新腿的起点和旧腿的初时位置。横向可用最短代表。法向平移只用于放大非负平方和，物理读取仍按开板截取。
2. [逐位移恒等式](../../lean/SlabHeat3D/Read192Previous.lean#L27)把被微分腿的动量与旧腿配成上一层的两腿读取。其余标签单射重排，余下新腿用行范数控制。[有限位移归约](../../lean/SlabHeat3D/Read192Reduction.lean#L23)结合 (193) 的置换行界给出 $K(t,\rho)H+\rho |V_{l-1}|_V$，其中 $H=O_l(n^{-1/2})$。$K$ 对尺寸一致，无需对时间或精度一致。
3. [时间分割](../../lean/SlabHeat3D/Read192Cut.lean#L24)中先抵消本层 $1/\sqrt n$。对每个固定时间先令尺寸增长，再撤去近似。用未替换的[整块算子界](../../lean/SlabHeat3D/Read192Reduction.lean#L54)在 $[0,D]$ 支配积分，晚时用 (193) 随 $D$ 趋零的界。[两次极限](../../lean/SlabHeat3D/Read192Sequence.lean#L16)从带原权重的积分出发，短时支配只用权重模至多一。

[§4](../rounds/ROUND22_LOCAL_CONTACTS.md#L86-L94) 在 (196) 前排除含旧腿的对。[§5](../rounds/ROUND22_LOCAL_CONTACTS.md#L109-L123) 的 (197) 还要读第三腿并送回动量行，(198) 要在积分前的 $U_2$ 上取零时。全新三腿返回仍要保留。此处没有交换固定层极限与增长层求和，(200) 仍须在 (186) 的尾控制下接合。

## R22 三腿读取中含旧腿的项

[原文 §2 末句](../rounds/ROUND22_LOCAL_CONTACTS.md#L44)与 [§5](../rounds/ROUND22_LOCAL_CONTACTS.md#L109-L123)对两种返回使用不同的行。令 $l=j+1\ge2$，频率和 (119) 的测试列表固定。下列极限均为原板体积归一化的系数范数。

1. [指定三腿](../../lean/SlabHeat3D/Return197Read.lean#L20)保留共同格点和其余自由标签。若第三条是唯一旧腿，[交换第一和第三条](../../lean/SlabHeat3D/Return197Labels.lean#L37)保持同点收缩不变。于是可在前两条中选到旧腿。按 (192) 取零偏移，第三条位置读取和送回行的[合计代价](../../lean/SlabHeat3D/Return197Bound.lean#L53)至多为 $\mathrm{readingScale}(\nu)^2$。该界与板尺寸无关。
2. 对 $V_l$，[(197) 的带标签项](../../lean/SlabHeat3D/Return197Physical.lean#L25)送回动量，乘 $\sqrt n$ 后趋零。对 $U_l$，先在升阶后取零时。若选出一新一旧，直接用 (192) 证明中积分前的有限距离近似。若选出两旧，[让标记穿过三条新腿](../../lean/SlabHeat3D/Return198Old.lean#L41)，由上一层 (193) 控制，保留动量切片的自由指标。[升阶处极限](../../lean/SlabHeat3D/Return198Physical.lean#L69)送回位置，无额外 $\sqrt n$。
3. [按原平均拆分](../../lean/SlabHeat3D/Return197Average.lean#L53)所有输入置换，对输出对称化，并对 (191) 的全部微分位置路径求和。记 $T_b$ 为只留最新三腿后的和，仍用全部置换的分母 $j_l!$，$b$ 表示返回行。固定层的有限求和允许把上述极限代入。保留的每个项仍含升阶负号。
4. 记 $c_l=j_l(j_l-1)(j_l-2)$。[第一项结论](../../lean/SlabHeat3D/Return197Keep.lean#L28)为
$$
 \left| n^{-(l-1)/2}\mathsf D^\downarrow_{j_l}Y_l
       -c_l\sqrt n\,T_{\rm momentum}(V_l)\right|_V\to0.
$$
[第二项结论](../../lean/SlabHeat3D/Return197Keep.lean#L63)对 $X_2$ 取 (198) 中的一阶六到四系数。令 $R_q$ 表示读前三条位置腿、送回位置并对称化，则
$$
 \left| -120\epsilon R_q X_2
        -(-120\epsilon\sqrt n)\,T_{\rm position}(U_2)\right|_V\to0.
$$
这里 $-120=-6\binom63$，并使用 $\epsilon\sqrt n\to\sqrt\ell$。这一步只处理指定的一阶系数。仍需从真实跨块投影导出该项并控制其余误差，才可接到 (198) 的物理范数。

**最新三腿的比例和系数。** [保留置换的精确分解](../../lean/SlabHeat3D/Return197Blocks.lean#L47)给出独立的前三腿置换和其余腿置换。设 $k=j_l-3$，故保留数为 $3!k!$，比例为 $\binom{j_l}{3}^{-1}$。还须证明这些项的张量相同。[逐项恒等式](../../lean/SlabHeat3D/Return197Order.lean#L76)对前三腿求和换元，利用同点三个位置因子的对称性，把其余标签的重排吸收到输出对称化。故对任意一族路径张量 $Z_t$，
$$
 c_l T_b(Z)=6\sum_t R_b Z_t,
$$
其中 $R_b$ 固定读最新三腿并按 $b$ 送回，含输出对称化。[系数恒等式](../../lean/SlabHeat3D/Return197Factor.lean#L26)已代回[两条实际极限](../../lean/SlabHeat3D/Return197Six.lean#L28)。第一式的保留项变为 $6\sqrt n\sum_t R_{\rm momentum} V_{l,t}$，第二式的保留项变为 $-6\epsilon\sqrt n\sum_t R_q U_{2,t}$。两处张量内仍含升阶负号。

**与 (195) 的接合。** 本处按 (195) 右侧的正号、三次位置收缩和动量返回直接写出算子。已有[带阶乘的升阶伴随](../../lean/SlabHeat3D/FactorialReturn.lean#L24)含升阶的负号。在证明 (195) 的真实下降作用时，还须把该伴随的实虚部和[动量反演](../rounds/ROUND22_LOCAL_CONTACTS.md#L73-L82)接回本处的复张量，不能漏掉反演产生的符号。

下一步按原文展开升阶，识别 $K(t)$ 与 $K_q$。在 (197) 要保留未读取各腿的完整传播。尚未完成 (197)、(198) 或 (200)。

## R22 返回矩阵与固定层积分

[R22 §5](../rounds/ROUND22_LOCAL_CONTACTS.md#L97-L123) 的两项都从上节保留下来的三条最新腿出发。这里固定 (119) 的测试列表和频率 $\eta$，用原输入、递减窗和 $\xi=\eta/n$。Lean 的 $j$ 表示上一层的编号，原文当前层为 $l=j+1$。

**返回到动量。** [三腿读取](../../lean/SlabHeat3D/Matrix197Cube.lean#L14)把三次独立求和合成 $(a_p^TS(t)^Ta_i)^3$。在微分位置读取 $b_i$ 并送回 $b_p$，得到 [一体矩阵](../../lean/SlabHeat3D/Matrix197Kernel.lean#L20) $K(t)$。其余每条腿都乘同一个 $S(t)^T$。[逐位置作用](../../lean/SlabHeat3D/Matrix197Kernel.lean#L35)求和后与[对称化](../../lean/SlabHeat3D/Matrix197Perm.lean#L37)交换，所以可[合并之前的全部路径](../../lean/SlabHeat3D/Matrix197Paths.lean#L30)。最近升阶贡献负号。用有限维连续线性映射把读取移入[原权积分](../../lean/SlabHeat3D/Matrix197Integral.lean#L36)。上节的重数 $6$ 和层幂于是给出 [(197)](../../lean/SlabHeat3D/Matrix197Physical.lean#L27)，即
$$
\frac{\left|\mathsf D^\downarrow_{j_l}Y_l+
6\int_0^{R_l}w_l(t)\mathsf T_{j_l-2}(t)Y_{l-1}\,dt\right|_V}
{(\sqrt n)^{l-1}}\longrightarrow0.
$$
这里下降算子直接取 (195) 右侧定义的正号对称三腿读取乘 $j_l(j_l-1)(j_l-2)$。从真实生成元得到 (195) 左侧的近似仍待证。

**返回到位置。** 在升阶处取 $t=0$，其余传播均变为单位阵，送回 $a_p$ 给出 [$K_q$](../../lean/SlabHeat3D/Matrix197Kernel.lean#L26)。把这次对称读取记作 $C_q$。用[零时路径和](../../lean/SlabHeat3D/Matrix197Paths.lean#L44)，升阶负号抵消六到四跨块的负号，得到[系数极限](../../lean/SlabHeat3D/Matrix197Physical.lean#L54)
$$
\left|-6\epsilon\binom63 C_qX_2-6\epsilon\mathsf Q_4Y_1\right|_V\longrightarrow0.
$$
(198) 左侧是物理范数。下一步按 [R22 对 (147) 的应用](../rounds/ROUND22_LOCAL_CONTACTS.md#L123)，在[整块 Gram 展开](../../lean/SlabHeat3D/DegreeGramTaylor.lean#L40)的六到四分量识别[四点插入](../../lean/SlabHeat3D/EnergyVertexDerivative.lean)。两边余下的谐配对数须相等，故插入取三条输入腿和一条输出腿。需在真实跨块中验证选腿与配对给 $\binom63\cdot4\cdot3!/4!=\binom63$。还需控制低阶 Gram 和更低投影误差，并把系数误差经 $O_4$ 送入该范数。

**时间窗和下游。** [逐元立方的绝对行列和](../../lean/SlabHeat3D/Matrix197Norm.lean#L28)各用一个最大元界和两个平方和因子，再乘两端整块行矩阵的算子界。由此[得到](../../lean/SlabHeat3D/Matrix197Decay.lean#L23)与尺寸无关的 $C$，使充分大的板上 $\|K_q\|\le C$，且 $0\le t\le(B+1)n$ 时 $\|K(t)\|\le C(1+t)^{-7/6}$。右侧在正半轴可积，可用于 R23 (203) 的开板时间截断。频率变量另需支配。代入 [R22 (199)–(200)](../rounds/ROUND22_LOCAL_CONTACTS.md#L125-L151) 仍保留真实源，先取尺寸上极限再撤固定层截断。

## R22 真实六阶投影

[R22 (198)](../rounds/ROUND22_LOCAL_CONTACTS.md#L117-L123) 要处理真实 $\mathcal A_6X_2-O_6X_2$。本节把上一节的系数极限送回同一 Gibbs 板的正交观测量。下游只取 [R22 (199)](../rounds/ROUND22_LOCAL_CONTACTS.md#L125-L146) 首项所需的固定测试列表。

**三对一插入。** 沿 [R17 (147)](../rounds/ROUND17_RIGHT_SOURCE.md#L21-L30) 的跨槽分拆，使用已证的[四点插入](../../lean/SlabHeat3D/EnergyVertexDerivative.lean)。若输出次数为 $k<6$，标记块取输出 $s$ 腿、输入 $t$ 腿，则 $s,t\ge1$、$s+t=4$。删掉标记块后，剩余谐配对要求 $k-s=6-t$。[这迫使](../../lean/SlabHeat3D/Cross198Slope.lean#L28) $k=4,s=1,t=3$。输入对称，故任取三腿读到同一位置行，余下的[谐配对](../../lean/SlabHeat3D/Cross198Fill.lean#L35)给 $3!$。输出有四个位置。按两侧平方根阶乘归一后，在原系数中要除以 $4!$。于是[总系数](../../lean/SlabHeat3D/Cross198Factor.lean#L19)为
$$
 -6\epsilon\binom63\,4\,3!/4!=-120\epsilon .
$$
记 $R=-120\epsilon C_qK$，其中 $C_q$ 是上一节送回位置的对称读取。[全部低次的一阶项](../../lean/SlabHeat3D/Cross198Column.lean#L64)都集中在四次，值为 $\sqrt{4!}\,R$。证明保留 $\epsilon$，也适用于零耦合。

**真实投影。** 在 R21 第二节的[整块 Taylor 界](../../lean/SlabHeat3D/DegreeGramTaylor.lean#L40)中同时限制到六次输入和零至五次输出。谐端跨块为零。记真实右端为 $f$，低次正规方程为 $Gz=f$，把 $\sqrt{4!}\,R$ 填入四次所得向量记为 $e_4(R)$。有
$$
 \|f-e_4(R)\|\le C\epsilon^2\sqrt{6!}\|K\|,\quad
 \|z\|\le C\epsilon\sqrt{6!}\|K\|,\quad
 \|z-f\|\le C\epsilon\|z\|.
$$
第一项用[跨块余项](../../lean/SlabHeat3D/Cross198Projection.lean#L31)，后两项用同一低次 Gram 的逆界和偏离单位阵的界。[真实投影](../../lean/SlabHeat3D/Cross198Projection.lean#L53)恰是 $z$ 的低次 Appell 组合。上述成本在固定参数下与尺寸无关，只在原小耦合范围使用逆界。

**回到原范数。** 取 $K=X_2$、$H=6\epsilon\mathsf Q_4Y_1$。比较 $z$ 和 $e_4(H)$ 后，仍须从 $\mathcal A_4H$ 换到 $O_4H$。按 (173) 这一步花费 $C\epsilon|H|_V$。[用同一投影估计](../../lean/SlabHeat3D/Cross198Cost.lean#L27)控制它，得到[原范数界](../../lean/SlabHeat3D/Cross198Estimate.lean#L29)
$$
 \|\mathcal A_6K-O_6K-O_4H\|_*
 \le C\big(\epsilon^2|K|_V+|R-H|_V\big).
$$
由 (191) 和 $\epsilon\sqrt n=O(1)$，[第一项](../../lean/SlabHeat3D/Cross198Board.lean#L41)至多为 $\epsilon b(\eta)$，其中 $b$ 可积。第二项由上节的升阶负号和位置返回趋零。故对每个固定 $\eta$，[完整 (198)](../../lean/SlabHeat3D/Cross198Physical.lean#L40) 成立，范数平方用真实 Gibbs 积分除以原板体积。Lean 用分支条件 $3\epsilon_n<\nu^4$ 构造自洽能量根。由原尺寸标度，[该条件最终成立](../../lean/SlabHeat3D/FourthWeighted.lean#L27)，分支外填零不影响极限。

**频率支配。** [三重逆坐标矩阵限制到同点行](../../lean/SlabHeat3D/Cross198Uniform.lean#L39)给 $C_q$ 与体积无关的算子界。用零时路径恒等式写出 $H$，则 $R,H$ 都由 (191) 的同一[有限标签和](../../lean/SlabHeat3D/Cross198Frequency.lean#L17)控制。由此得到[可积上界](../../lean/SlabHeat3D/Cross198Dom.lean#L35)，对充分大尺寸和所有频率同时成立。尚需把该项和 (194)–(197) 一起代入真实源配对，并按原有次序处理截断。

## R22 真实下降

**原式和调用。** [R22 (195)](../rounds/ROUND22_LOCAL_CONTACTS.md#L73-L82) 用在 [(199)](../rounds/ROUND22_LOCAL_CONTACTS.md#L126-L148) 的下降项。取完整测试输入、原递减窗和 $w=1$。Lean 以 $l=j+1$ 编层，以 $k+3=2l+2$ 表示输入次数。固定测试列表、固定层后取尺寸极限。下述估计覆盖 (199) 所需的 $l\ge2$。

**真实投影和正号。** [下降的定义](../../lean/SlabHeat3D/Down195Board.lean#L30)要求从 $L O_{k+3}K$ 扣去真实升阶和由 Gibbs 内积确定的同阶正交投影，余下恰等于 $O_{k+1}Y$。[逐板证明](../../lean/SlabHeat3D/Down195Board.lean#L37)从 R21 的共同次数预算构造两级可逆 Gram，调用 R20 的 [真实伴随等式](../../lean/SlabHeat3D/TrueGradeReturn.lean#L52) 得到这样的 $Y$。共同小耦合条件在每个固定层最终成立。

带阶乘的升阶伴随给[负号](../../lean/SlabHeat3D/Down195Column.lean#L38)。反演保留三条位置腿的符号，送回的动量行变号，其余腿在两次反演中抵消。[两次反演后](../../lean/SlabHeat3D/Down195Sign.lean#L49)得到正号，乘数为 $(k+3)(k+2)(k+1)$，作用正是 [(197)](../../lean/SlabHeat3D/Matrix197Physical.lean#L27) 使用的对称三腿返回。记该作用为 $Z=\mathsf D^\downarrow_{k+3}K$。

**两侧 Gram。** 设 $E,F$ 分别为下、上级 Gram，$\Theta$ 是动量反演，$R^\dagger$ 含阶乘。先左乘 $E$，保留精确差式
$$
 E(Y-\epsilon Z)=\epsilon\{\Theta R^\dagger(F-I)\Theta K-(E-I)Z\}.
$$
上级一阶项[读取两条位置腿](../../lean/SlabHeat3D/Down195Pairs.lean#L21)，反演不改变该读数的范数。下级用 $|Z|_V\le C_l p_2(K;0)$。再用 $E^{-1}$ 的一致界，[合并](../../lean/SlabHeat3D/Down195Gram.lean#L51)得到
$$
 |Y-\epsilon Z|_V\le C_l\epsilon^2\big(p_2(K;0)+\epsilon |K|_V\big).
$$

**原输入和频率。** 取 [原归一化](../../lean/SlabHeat3D/Down195Layer.lean#L33) $K=V_l=n^{-l/2}Y_l$。在 (193) 取零偏移、零延迟时，[读取保留两端面](../../lean/SlabHeat3D/Down195Layer.lean#L18)。先逐标签估计，再求和、对称化。[由 (191) 和 (193)](../../lean/SlabHeat3D/Down195Frequency.lean#L25)，$|V_l|_V$ 和 $\sqrt n\,p_2(V_l;0)$ 共享可积频率上界。这里包括两条最新腿，无需对这一对使用 (192) 的旧腿小量。

因此[真实下降误差](../../lean/SlabHeat3D/Down195Physical.lean#L28)至多为 $\epsilon_n^2(n^{-1/2}+\epsilon_n)b_l(\eta)$，其中 $b_l\ge0$ 可积，括号趋零。乘回 (199) 的层权后，$\epsilon_n^{l-2}n^{l/2}\epsilon_n^2=(n\epsilon_n^2)^{l/2}$ 有界。这说明该精度足以支付下降替换。仍须在 Lean 中完成与 (197) 合用后的真实配对、其余频率支配和 (200) 的极限接合。只在固定层使用此小量，增长尾仍按 (186) 整体控制。

## R22 分离读取与跨槽分拆

**固定层的分离性。** [R22 (194)](../rounds/ROUND22_LOCAL_CONTACTS.md#L46-L72) 使用 (191) 的 $K=V_l$ 和 (199) 的完整输入。固定层和测试列表后，[从 (193) 重组](../../lean/SlabHeat3D/Sep194Seed.lean#L28)得到可积的 $b\ge0$。在充分大的板上，$|K|_V\le b(\eta)$，零延迟的两腿读取至多 $n^{-1/2}b(\eta)$。保留 (193) 在限制法向实际位移之前已有的两行置换。对称化仅改变指定腿的标号。共同格点与其余腿一起进入平方和，最后除以板体积的平方根。

**矩阵逼近。** [所用条件](../../lean/SlabHeat3D/Sep194Local.lean#L24)是算子范数一致有界、能按与板尺寸无关的距离逼近。由 R22 §2 已有的根矩阵多项式逼近，这对能量坐标变换、逆变换和含端面摩擦的 $C^T$ 均成立。[先转为物理行](../../lean/SlabHeat3D/Sep194Rows.lean#L23)，用[算子范数](../../lean/SlabHeat3D/Sep194Read.lean#L61)控制替换差。固定两个距离后，[依次限制两行](../../lean/SlabHeat3D/Sep194Box.lean#L41)，只剩有限个平移的原读取平方和。其常数可以依赖这两个距离。先给定误差，再固定距离，最后取尺寸极限。

单腿矩阵若落在指定腿上，直接乘到读取行上。若落在其余腿上，[逐共同格点作用](../../lean/SlabHeat3D/Sep194Leg.lean#L35)，把这条腿继续留在平方和中。这给出[分离性](../../lean/SlabHeat3D/Sep194Physical.lean#L32)。具体地，对每个 $t>0$，在充分大尺寸，原输入和施加单腿矩阵后的[物理偏移读取](../../lean/SlabHeat3D/Sep194Separated.lean#L44)均至多 $t b(\eta)$。法向只取真实有符号格距，横向沿用周期坐标。能量基读取取两个单位测试矩阵即可。

**代回同一真实 Gram。** 令 $E$ 为 (175) 的同阶 Gram，$Z=\sum_{r<h}\mathsf D_{rh}((C^T)_r+(C^T)_h)K$。由零偏移分离性和[两腿送回界](../../lean/SlabHeat3D/Sep194Offset.lean#L35)，$|Z|_V=o(1)$。将 (194) 的候选式左乘 $E$，其中 $3\epsilon Z$ 产生额外项 $3\epsilon(E-I)Z$。由 R21 的整块近单位估计，固定次数后 $| (E-I)Z |_V\le C_l\epsilon |Z|_V$。[真实投影与同一可逆 Gram](../../lean/SlabHeat3D/Sep194Gram.lean#L29) 满足
$$
 |Z|_V\le t b_l(\eta),\qquad
 |3\epsilon(E-I)Z|_V\le\epsilon^2 t b_l(\eta)
$$
对任意 $t>0$ 和充分大尺寸同时成立，$b_l$ 可积。这一步只消去乘积。(196) 中 $3\epsilon Z$ 本身同真实源的配对仍需单独处理。

**真实跨槽分拆。** 设输出次数 $k$ 不超过输入次数 $l'$。若每个跨槽块最多含一条输入腿，则每块恰含一条输入腿，共有 $l'$ 块。每块又至少需要一条输出腿，故 $k=l'$ 且全为二点块。这个[计数](../../lean/SlabHeat3D/Sep194Blocks.lean#L29)也覆盖所有低次。由此在[真实物理坐标的 Appell Gram](../../lean/SlabHeat3D/Sep194Split.lean#L23)中精确分出全二点配对之和。其余分拆各有一块可指定两条不同输入腿，每个分拆只计一次。

**尚缺的估计。** 全二点部分还要识别单个静态协方差差并控制多次替换。其余块扣除一阶后，要用 (58) 的四点两次变分和 (147) 控制按相对位移求和的二阶系数，才能把上述读取小量传到 Gram 算子。正交投影、求导腿及其余梯度配对仍待完成。最后应按原式抵消不同腿上的协方差作用，留下 $-\sum_h(D_* C^T)_h$。本轮没有证明完整 (194)。

## R22 全二点配对与求导腿

[R22 (194)](../rounds/ROUND22_LOCAL_CONTACTS.md#L46-L72) 将 (175) 的梯度配对减去同阶 Gram 作用于谐漂移的项。本节只计算这两处的全二点部分。记 $K=V_l$，$\Sigma$ 为真实 Gibbs 能量坐标二阶矩，$\Delta=\Sigma-I$。由符号对称性一阶矩为零。把 R10 (84) 的双线性界作用到整个向量，得到
$\|\Delta\|\le r=C_\nu\epsilon^2$。
[能量坐标的 $D_*$](../../lean/SlabHeat3D/Pair194Cov.lean#L55) 满足 $\Delta=\epsilon^2D_*$ 和 $\|D_*\|\le C_\nu$。在 $\epsilon=0$ 时取零，等式由同一界保证。

**跨槽分拆和归一化。** [真实 Appell Gram](../../lean/SlabHeat3D/Pair194Energy.lean#L33) 精确分为全二点项和含两条输入腿的块所对应的其余分拆。每个二点块连接两侧各一个标号。[按标号与置换一一对应](../../lean/SlabHeat3D/Pair194Bijection.lean#L55)，即便两个格点坐标相同也保留各自的标号。对称输入上换元，所有置换贡献相同。[除以 $j!$](../../lean/SlabHeat3D/Pair194Energy.lean#L78) 后全二点算子为 $P=\Sigma^{\otimes j}$。

对腿集 $T$，令 $P_T$ 只在 $T$ 上用 $\Sigma$，其余腿用单位阵。[增加一条腿](../../lean/SlabHeat3D/Pair194Product.lean#L50)给出 $P_{T\cup\{h\}}=(I+\Delta_h)P_T$。用单腿矩阵的算子界一起控制一次差和扣除全部单边替换后的差。[当 $r\le1$](../../lean/SlabHeat3D/Pair194Estimate.lean#L22)，两者作用于任意 $K$ 的范数分别至多 $3^{|T|}r\|K\|$ 和 $3^{|T|}r^2\|K\|$。因此同阶 Gram 的全二点部分给出 $K+\epsilon^2\sum_h(D_*)_hK$，余项为固定层四阶。

**求导腿和符号。** 记 $H_h=(C^T)_hK$，$P_{\hat h}$ 为略去第 $h$ 条腿的乘积。先固定这条腿，余下标号上的切片仍对称。[在余下的配对中除以 $(j-1)!$](../../lean/SlabHeat3D/Pair194Slice.lean#L40) 得到 $P_{\hat h}H_h$。于是
$$
\sum_h P_{\hat h}H_h-P\sum_h H_h
=-\sum_h\Delta_h P_{\hat h}H_h
=-\epsilon^2\sum_h(D_* C^T)_h K
 -\sum_h\Delta_h(P_{\hat h}-I)H_h.
$$
[同腿矩阵乘法](../../lean/SlabHeat3D/Pair194Single.lean#L30)保持顺序。[精确相减及误差界](../../lean/SlabHeat3D/Pair194Cancel.lean#L35)保留全部多边项。最后一项含至少两次替换。

**代回原层。** 对每个固定层及原测试列表，[两处余项](../../lean/SlabHeat3D/Pair194Physical.lean#L26)的 $|\cdot|_V$ 范数在充分大尺寸同时至多 $\epsilon^4 b_l(\eta)$，其中 $b_l\ge0$ 可积。这里沿用 (191) 与 (193) 的频率支配，$r\le1$ 沿原尺寸序列最终成立。该估计足以在 (199) 中处理这部分的二阶精度。

**尚缺的接合。** 其余跨槽分拆扣除一阶后仍需按 (58)、(147) 控制相对位移及尾部。还须估计低次正交投影与梯度交叉项，把归一化切片接回完整分部配对，再使用真实逆 Gram。只对全二点项的相减不能关闭 (194)。

## R22 多点块和纯 Appell Gram

**原式。** [R22 §3](../rounds/ROUND22_LOCAL_CONTACTS.md#L46-L72) 先估计纯 Appell 配对，再处理低次正交投影。记 $K=V_l$，$j=j_l$，$G^{\mathcal A}_{kj}$ 为真实能量坐标的 Appell 积分矩阵，暂不除阶乘。令 $D_*$ 为上节的静态协方差差除以 $\epsilon^2$。本轮在 [原层](../../lean/SlabHeat3D/Multi194Result.lean#L26) 上得到
$$
 (j!)^{-1}G^{\mathcal A}_{jj}K
 =K-3\epsilon\sum_{r<h}\mathsf D_{rh}K
   +\epsilon^2\sum_r(D_*)_rK+o_{|\cdot|_V}(\epsilon^2).
$$
对[每个 $k<j$](../../lean/SlabHeat3D/Multi194Result.lean#L60)，$G^{\mathcal A}_{kj}K$ 和 $G^{\mathcal A}_{kj}(C^T)_hK$ 均为 $o_{|\cdot|_V}(\epsilon)$。两式的含义均为固定层和测试列表后存在非负可积 $b(\eta)$，对每个 $t>0$，充分大尺寸时误差同时对所有频率至多 $t b(\eta)$ 乘相应的 $\epsilon$ 幂。包络可依赖输出次数。这里保留零耦合，未除以 $\epsilon$。

**在相对位移上保留衰减。** 取含两条输入腿 $i,j$ 的一个跨槽块，设两腿的板距离至少 $R$。按 [R7 (58)](../rounds/ROUND7_STATIC_GIBBS.md#L28-L49) 和 [R17 (147)](../rounds/ROUND17_RIGHT_SOURCE.md#L20-L32)，沿同一 Hartree 插值取原值、一次和二次变分。每次插入一个原四次扰动，先对[插入格点取绝对和](../../lean/SlabHeat3D/Multi194Insert.lean#L31)。两次插入也允许在同一块。此处同阶只需二阶余项，低次只需一阶差，故无需提取 (147) 在大次数差时的全部额外幂。

令 $N$ 为两槽总标号数，$a_N$ 为秩 $2(N+2)$ 的正衰减率。对块中任意固定锚点 $x$，三角不等式给出 $R\le 2\sum_{u\in b}d(x,u)$。已有插入后的衰减率至少为 $3a_N$。因此可[抽出](../../lean/SlabHeat3D/Multi194Tail.lean#L35) $e^{-a_NR}$，仍对每条腿保留可求和的格点指数。位置和动量各自计入。按行固定输出、按列固定输入，均可在每块选锚点。对其余坐标只计不同的块内赋值，得到[整分拆的界](../../lean/SlabHeat3D/Multi194Partition.lean#L36)。

**先截断距离。** 对同一族矩阵元在共同插值参数上取绝对行列和，使用[一阶差和扣除一阶后的 Taylor 界](../../lean/SlabHeat3D/Multi194Taylor.lean#L47)。[远距离矩阵](../../lean/SlabHeat3D/Multi194Schur.lean#L32)的算子范数至多 $C_q e^{-a_NR}\epsilon^m$，其中 $m=1$ 用于低次差，$m=2$ 用于同阶余项。[$R$ 内的输入](../../lean/SlabHeat3D/Multi194Near.lean#L32)由有限个平移和分量选择覆盖。法向原距离不绕回，覆盖时多算的像只增大非负平方和。将[两条指定腿的坐标变换留在读取中](../../lean/SlabHeat3D/Multi194Chart.lean#L40)，其余腿作整块张量估计。先令远端足够小，再固定近端所需精度，用分离读取令近端趋零。[全部多点分拆求和](../../lean/SlabHeat3D/Multi194Board.lean#L36)与[原层代入](../../lean/SlabHeat3D/Multi194Physical.lean#L30)不要求增长层有共同包络。

**接回真实矩阵。** 低次时每个分拆都读两条输入腿，换回能量坐标后谐端异阶为零，故获得[完整跨 Gram](../../lean/SlabHeat3D/Multi194Action.lean#L33)。同阶时，逐标号展开矩、累积量和块乘积，保证[多点部分的坐标变换](../../lean/SlabHeat3D/Multi194Change.lean#L65)只含原来那些分拆。其谐端为零。纯二点块在谐端的一次变分为零，因为自洽抵消后插入只保留四条外腿。因此[多点部分的一阶和](../../lean/SlabHeat3D/Multi194Harmonic.lean#L60)正是完整的一阶项。调用已证的两腿作用，按 $j!$ 归一化，[合回全二点贡献](../../lean/SlabHeat3D/Multi194Same.lean#L40)即得上式。

**仍待代回。** 低次列还须通过真实低次 Gram 方程转为正交投影，并控制投影的梯度。第三条的求导腿要保留在平方和中。还须将梯度主项及交叉项与正交 Gram 一起代入 (175)，才能得到 (194) 的生成元作用。

## R22 低次正交投影

[R22 (194) 第二条](../rounds/ROUND22_LOCAL_CONTACTS.md#L63-L72)用在 (175) 左侧的 Gram 方程。固定原层、窗口和测试列表，记阶为 $d=L+1$，体积为 $V$。以下同时取 $Y=V_l$ 和 $Y=\mathsf C_d V_l$。

1. [合并低次列](../../lean/SlabHeat3D/Proj194Column.lean#L22)。设 $A_{kd}$ 为纯 Appell 跨 Gram，$F$ 为归一化低次列。对 $c=1,\sqrt{d!}$，第 $k$ 行组恰为 $c A_{kd}Y/\sqrt{k!d!}$。将所有 $0\le k<d$ 的平方和相加，得到
   $$\|F(cY)\|/\sqrt V\le\sum_{k<d}|A_{kd}Y|_V.$$
   [同一可积包络](../../lean/SlabHeat3D/Proj194Sum.lean#L26)来自各低次和各谐漂移腿的有限和。每个 $t>0$ 下，充分大尺寸时右侧对全部频率 $\eta$ 至多为 $\epsilon t b(\eta)$。这里固定层，未将包络声称为对增长层一致。

2. [真实投影与梯度](../../lean/SlabHeat3D/Proj194Board.lean#L36)。由 R21 [整块低次逆](../../lean/SlabHeat3D/PrincipalGramInverse.lean#L96)得 $z=G_{<d}^{-1}F(\sqrt{d!}Y)$，$\|z\|\le2\|F(\sqrt{d!}Y)\|$。原纯张量与正交代表之差 $f$ 正是 $z$ 的低次多项式。用[低次平方界](../../lean/SlabHeat3D/ComplexAppellPair.lean#L57)和[梯度平方和](../../lean/SlabHeat3D/GradeGradientPower.lean#L22)，若上一步右侧至多为 $r$，则
   $$V^{-1}\int |f|^2\,d\mu\le8r^2,\qquad
     V^{-1}\sum_i\int|\partial_i f|^2\,d\mu\le8Lr^2.$$
   每个导数的次数至多为 $L-1$。可积支配用于开方后的范数，无需假设 $b^2$ 可积。

3. [正交 Gram](../../lean/SlabHeat3D/Proj194Board.lean#L58)。在归一化系数上扣去 $G_{d,<d}G_{<d}^{-1}F(Y)$。输出侧谐跨块为零，R21 整块差界给 $O(\epsilon)$。输入侧用上面的小量，得到 $o(\epsilon^2)$。[由真实配对识别](../../lean/SlabHeat3D/Proj194Identity.lean#L21)时，用两个对称输出之差作测试，消去同一个 $d!$，故结论适用于 (175) 所选的同一 $E$。一般输出仍用已有的[投影二次界](../../lean/SlabHeat3D/TopGramEstimates.lean#L64)和[梯度界](../../lean/SlabHeat3D/GradeGradientPower.lean#L51)。

4. [代回原方程](../../lean/SlabHeat3D/Proj194Result.lean#L30)。令 $Y=\mathsf C_d V_l$，$S_h$ 为保留求导腿的全二点项，$D_{\rm pair}$ 为原两腿作用之和。将前述修正与纯同阶多点余项、全二点消去相加，得到
   $$\left|\sum_h S_h-3\epsilon D_{\rm pair}Y-EY-\epsilon^2\mathsf M_d V_l\right|_V=o(\epsilon^2),
     \qquad \mathsf M_d=-\sum_h(D_* C^T)_h.$$
   同一 $E$ 还保留对选中漂移的一阶乘积小量。$S_h$ 只含二点块。第三条还须处理求导后其余腿的多点块、主梯度向低次的投影和双向交叉，之后才能使用逆界得到完整 (194)。

## R22 同阶生成元展开

[原式 (194)](../rounds/ROUND22_LOCAL_CONTACTS.md#L46-L71)已在[原固定层](../../lean/SlabHeat3D/Slice194Result.lean#L30)上验证。Lean 的层下标 $j$ 对应纸面 $l=j+1$，次数 $d=2l+2$。输入为 (191) 的 $K=V_l=n^{-l/2}Y_l$，范数为系数平方和开方后除以 $\sqrt V$。令 $C$ 为原能量漂移矩阵，$E$ 表示 (175) 的正交 Gram，$\mathsf M_d$ 表示 (194) 的二阶一体作用。

**保留求导腿。** 设 $K_i(y)=K(i,y)$。对剩余标签的任意两腿布局 $e$，将 $i$ 加为第一个自由坐标得到 $\widetilde e$。[读取恒等式和近距离估计](../../lean/SlabHeat3D/Slice194Near.lean#L21)把对 $i$ 的平方和还原为原张量按 $\widetilde e$ 的一次读取。仅对其余坐标换基。远距离部分仍用跨槽整块界，在求分拆和之前对 $i$ 取欧氏范数。[固定距离后再取尺寸极限](../../lean/SlabHeat3D/Slice194Physical.lean#L27)，得到同阶多点二阶余项的整组范数为 $o(\epsilon^2)$，到任一低次的整组范数为 $o(\epsilon)$。没有乘上求导坐标的个数。

**真实梯度交叉。** 记 $A_i(K)=\mathcal A_{d-1}K_i$，$P_i(K)=A_i(K)-O_{d-1}K_i$，$D_i(K)=\partial_i(\mathcal A_d K-O_dK)$。[低次方程](../../lean/SlabHeat3D/Slice194Lower.lean#L27)给出 $P(K)$ 的归一化 Gibbs 向量范数为 $o(\epsilon)$，上一条投影梯度界给出 $D(K)$ 的同一阶小量。对任意对称输出 $H$，两者均为 $O(\epsilon)|H|_V$。以下用 $B(u,v)=\sum_{r,i} C_{ri}\int\overline{u_i}v_r\,d\mu$。将 $\partial O_d=dA-D$ 代回分部式并对低次使用正交性，[精确误差](../../lean/SlabHeat3D/Slice194Entry.lean#L66)为
$$
 \langle O_d H,\mathsf L O_d K\rangle-d^2 B(A(H),A(K))
 =B(D(H),D(K))-dB(D(H),P(K))-dB(P(H),D(K)).
$$
按原漂移矩阵界控制整个向量配对。[左侧除以体积](../../lean/SlabHeat3D/Slice194CrossPhysical.lean#L28)后，绝对值至多为 $o(\epsilon^2)|H|_V$。

**代回 (175)。** [求导后只在其余腿作用 Gram](../../lean/SlabHeat3D/Slice194Pair.lean#L55)。恢复全部求导位置时，$d^2(d-1)!=d!\,d$，恰好对应 (173) 的 $d!$ 和 $d$ 个位置。保留全二点项及其余腿的一阶作用，再用上述多点余项界。由此得到 $E\mathsf L_{dd}K$ 的弱配对估计。将
$$
 Y=\mathsf C_d K+3\epsilon\,\mathrm{selectedDrift}(K)+\epsilon^2\mathsf M_d K,
 \qquad \mathsf M_d=-\sum_h(D_* C^T)_h
$$
代入同一方程。前一轮的谐漂移比较和选中腿乘积估计消去前两项的误差。对最后一项用 [一体作用有界](../../lean/SlabHeat3D/Slice194Mass.lean#L42)和 $E-I=O_d(\epsilon)$。以对称差本身作测试，[再用同一逆界](../../lean/SlabHeat3D/Slice194Inverse.lean#L34)，得到 (194)。

**量词与调用。** 固定层、正参数、窗口和有限测试列表后，有非负可积 $b(\eta)$，对每个 $t>0$，充分大尺寸时同一个真实正交表示对全部 $\eta$ 满足
$$
 |\mathsf L_{dd}K-Y|_V\le \epsilon^2 t\,b(\eta).
$$
纸面 $D_*$ 在能量坐标中为实际二点矩阵减单位阵再除以 $\epsilon^2$，零耦合处使用已证的乘回恒等式。这个包络可依赖固定层。增长层尾仍按 (186) 整体处理。移动正宽的局部控制属于②，尚待验证。[下一式 (196)](../rounds/ROUND22_LOCAL_CONTACTS.md#L84-L95)还须消去放大后的一阶项与真实温差源的配对。

## R22 固定偏移的真实源配对

[R22 §4 (196)](../rounds/ROUND22_LOCAL_CONTACTS.md#L84-L95) 要在 [R20 (178)](../rounds/ROUND20_TRUE_ENDPOINT.md#L102-L118) 的同阶项中消去一次作用。这里验证固定偏移之后所需的配对。两条送回腿正是同一基点 $i$ 的位置行 $q_i$。第三条物理行 $b_{y(i)}$ 可以是位置或动量。取任意固定余腿数 $k$，令
$$
 X_n=\operatorname{Sym}\sum_i q_i\otimes q_i\otimes b_{y(i)}\otimes w_i H_i,\qquad
 \sup_i|w_i|\le D,\qquad V^{-1}\sum_i\sum_v|H_i(v)|^2\le L.
$$
这里 $V$ 是板体积。权重可含端面掩码，余腿可随整个板变化。固定偏移在第三腿上只通过位点映射 $y$ 进入已有的混合三腿界。两条送回腿保持原文调用处的同点位置结构。

1. [三角权与同点读取](../../lean/SlabHeat3D/Avg196Window.lean#L35) 保持对称性，三角积分系数至多为 $R|X_n|_V$。在零时刻用两条行的算子界控制 (176) 的同点项。[一次生成元操作](../../lean/SlabHeat3D/Avg196Source.lean#L28) 直接代入 [带号 (178)](../../lean/SlabHeat3D/SignedSourceStep.lean#L29)。初端因次数正交为零，末端费用含 $(n+1)^{-1/2}$，升阶项含 $\epsilon$，余项含 $\epsilon$ 和 $\epsilon^2$。固定次数的统一 Gram 小量条件由 $\epsilon_n\to0$ 最终满足。
2. [原系数和谐平均](../../lean/SlabHeat3D/Avg196Triple.lean#L27) 先用一条位置行合成，其余两行按单行平方和控制，得到 $|X_n|_V\le C_\nu D\sqrt L$。把相位放入 [混合三腿积分](../../lean/SlabHeat3D/MixedTripleMean.lean#L47)，按 [R14 (121)](../rounds/ROUND14_FOURTH_RETURN.md#L42-L57) 与 [R19 (167)](../rounds/ROUND19_FIRST_FULL_RETURN.md#L41-L48) 所需的两时估计，积分平方范数只付 $R$。除以平均长度并对称化后得到 $|\overline X_n|_V\le C D\sqrt{L/R}$。
3. [真实源极限](../../lean/SlabHeat3D/Avg196Physical.lean#L36) 使用原板的衰减、正交范数与源界。对固定 $\eta$，记录长度 $Bn$，频率 $\eta/n$，沿 $n\epsilon_n^2\to\ell$、$n\le D' M$ 的板，固定 $R$ 先令尺寸增长，再令 $R$ 增大。[带权形式](../../lean/SlabHeat3D/Avg196Physical.lean#L95) 得到 $[O_{k+3}X_n,S_\eta]\to0$。定义在 Hartree 小量范围外的零值只影响有限前段，证明中从尺度推出最终进入该范围。

**未接入处。** 还要从 $\sqrt n\,\mathsf P_j V_l$ 在固定传播时间的两条读取和第三条传播行构造上述有限偏移和，证明误差一致可去，再撤去时间限制并保留可积频率支配。因此 (196) 整式、(199)–(200) 的真实配对仍待证。(194) 的二阶一体项继续保留。

## R22 同阶一阶项的真实响应

[R22 §4](../rounds/ROUND22_LOCAL_CONTACTS.md#L84-L95) 要在放大 $\sqrt n$ 后消去与真实 $S_\eta$ 的配对。这里层数 $l\ge2$ 固定，Lean 用 `j+1` 表示它。测试列表固定，输入已经含频率权。以下各步保留正交测试中的低次投影。

1. **固定传播时间。** [两种混合读取](../../lean/SlabHeat3D/Near196Pair.lean#L27)按原符号合并。撤销槽排列后，若读到旧腿，直接用 [(192)](../../lean/SlabHeat3D/Near196Old.lean#L24)。两条都是最新腿时，在共同返回点送回两条位置腿。记两条读取矩阵为 $F,G$，第三条传播行为 $D$。按共同出生点堆叠的余腿来自前层动量切片，其归一化平方和由 [(191) 与切片收缩](../../lean/SlabHeat3D/Near196Instant.lean#L46) 控制。
2. **固定偏移。** $F,G$ 的逐元积的绝对行列和均由 $\|F\|\|G\|$ 控制。[整块界](../../lean/SlabHeat3D/Near196Mass.lean#L64)再乘 $\|D\|$、送回位置行的费用和余腿堆叠范数。逼近 $F$ 即固定出生点相对返回点的有限偏移范围，$G$ 同一矩阵元作为有界复权保留。将[第三行](../../lean/SlabHeat3D/Near196Rows.lean#L34)在初始位置、动量坐标下作有限距离逼近。[两处误差](../../lean/SlabHeat3D/Near196Error.lean#L38)在展开前支付，常数不含偏移个数。[有限和](../../lean/SlabHeat3D/Near196Box.lean#L77)用唯一标签处理横向绕回和板面边界。逐项用[前次带权极限](../../lean/SlabHeat3D/Avg196Physical.lean#L95)，再[撤近似](../../lean/SlabHeat3D/Near196Limit.lean#L24)。
3. **恢复时间和全部槽。** [最后一层的积分](../../lean/SlabHeat3D/Near196Time.lean#L62)中 $\sqrt n$ 与该层归一化抵消。固定短区间用支配收敛，[晚时部分](../../lean/SlabHeat3D/Near196Latest.lean#L29)用 (193) 再放大时间截断。[重组](../../lean/SlabHeat3D/Near196Sum.lean#L37)所有路径、排列和腿对，恢复对称化因子和 $3\sqrt n$。[完整 (196)](../../lean/SlabHeat3D/Near196Physical.lean#L29)给每个固定频率的零极限和一个共同可积上界。
4. **代回 (199) 前的积分。** $Y_l=n^{l/2}V_l$，故原系数下的读取恰为 (196) 左端乘 $(\epsilon\sqrt n)^{l-1}$。[等式](../../lean/SlabHeat3D/Near196Scale.lean#L35)不除以耦合常数。这个因子对固定层有界。用 (119) 的时间匹配验证原频率函数可积，再用支配收敛得到[带号积分趋零](../../lean/SlabHeat3D/Near196Integral.lean#L27)。时间匹配只在这一步引入。

[式 (199)–(200)](../rounds/ROUND22_LOCAL_CONTACTS.md#L126-L148) 中同阶一阶贡献至此消去。仍需合并其他项，保留 $\epsilon^2\mathsf M_j$ 和有限层平均。增长层尾仍用 (186)，没有将固定层极限推广到增长层。

## R22 保留层与真实源的配对

[R22 §6](../rounds/ROUND22_LOCAL_CONTACTS.md#L126-L149) 从 [R20 (178)](../rounds/ROUND20_TRUE_ENDPOINT.md#L102-L118) 的有符号等式出发。固定 (119) 的测试列表，采用完整输入、首窗权一和递减时长。左端是 [Appell 六次读取](../../lean/SlabHeat3D/Macro190Source.lean#L23)。右端 [paper199](../../lean/SlabHeat3D/Join199Layer.lean#L27) 直接给 $[\mathcal V_{L_0},S_\eta]$。两端均含真实 Gibbs 测试、同一个真实源、体积归一化和频率权。

1. [起始差](../../lean/SlabHeat3D/Join199Initial.lean#L57)用 (198) 与 (102) 接回源配对。留下 $+6\epsilon O_4(\mathsf Q_4Y_1)$。此处零时刻送回位置行，下降积分送回动量行。
2. 对 $l=i+2$，[投影唯一性](../../lean/SlabHeat3D/Join199Split.lean#L24)把 (195) 中减掉的同阶作用识别为 (194) 的同一个输出。减去升阶和谐作用后，真实剩余项恰分为两个正交次数。按[逐层恒等式](../../lean/SlabHeat3D/Join199Layer.lean#L42)先相减。平均与 $\epsilon^2\mathsf M_{j_l}Y_l$ 留在同一测试中。(196) 给同阶一阶项的带号积分极限。
3. [二阶误差](../../lean/SlabHeat3D/Join199Second.lean#L36)先按 (194)、(195) 在 $V_l$ 上估计，再恢复 $\epsilon^{l-2}n^{l/2}$。乘 $\epsilon^2$ 后恰得 $(\epsilon\sqrt n)^l$。对任意 $t>0$，充分大尺寸下两项的配对误差之和按三角不等式至多 $t b_l(\eta)$，其中 $b_l$ 可积且与 $t,n$ 无关。全程无须除以 $\epsilon$。
4. [下降误差](../../lean/SlabHeat3D/Join199Down.lean#L24)用 (197) 的固定频率极限。将差写回含旧腿的排列，对每一项用 (193) 在零延迟的界和第三条腿的有界读取，得到[同一可积支配](../../lean/SlabHeat3D/Join199Dom.lean#L29)。保留项为负六倍的下降积分，其中其余腿仍传播。
5. [可积性](../../lean/SlabHeat3D/Join199Integrable.lean#L56)使用原时间匹配。下降积分由[带标签的时间积分](../../lean/SlabHeat3D/Join199Late.lean#L52)逐坐标还原，保留全部相位。先前 [(186) 的带号截断](../../lean/SlabHeat3D/Tail200Retained.lean#L33)已在频率积分后消去末端相位。固定层替换继续使用同一保留和。
6. 对充分大的固定 $L_0$，[保留和与 (199) 的积分差](../../lean/SlabHeat3D/Join199Fixed.lean#L41)随尺寸趋零。再以 (186) 控制截断外的带号尾，得到 [(200)](../../lean/SlabHeat3D/Join199Physical.lean#L28)，包括两端的最终可积性和尺寸上极限所需的有界性。没有要求固定层误差对增长层一致。

**下游。** [R23 (210)](../rounds/ROUND23_ONE_LEG.md#L127-L146) 取 $L_0=L+1$，使第 $L$ 层收到下一层的下降。仍需用 (201)–(207) 合并静态项和返回项，支付末层平均、静态项及频率支配。R24 还要消去保留配对，最后才撤测试列表。(200) 本身只控制两个读取的差。


## R23 张量与真实源的近似不变性

[R23 (201)](../rounds/ROUND23_ONE_LEG.md#L15-L26) 固定任意正层 $l$，代码中 $l=j+1$，张量次数为 $2l+2$。令 $\xi=\eta/n$，$d_n=n^{-1/2}+|\xi|$。下列常数可依赖层和固定测试。尺寸阈值与 $\eta$ 无关。

**张量端。** [首层整窗分部](../../lean/SlabHeat3D/Invar201Time.lean#L50) 给出末端带相位的传播减去初值。[其余层](../../lean/SlabHeat3D/Invar201Parts.lean#L21) 用 (178) 前的三角窗恒等式得到相位平均减去初值。收缩使两种差的体积范数都至多为 $2|X_l|_V$。乘回 $n^{-l/2}$ 后，[按 (191) 求和](../../lean/SlabHeat3D/Invar201Tensor.lean#L31)同时控制 $n^{-(l-1)/2}X_l$ 和 $V_l$。因此 $|V_l|_V\le C$，$|\mathsf C V_l|_V\le d_n C$。

**真实源端。** [对真实读取分部](../../lean/SlabHeat3D/Invar201Source.lean#L38)保留 (176) 的升阶和余项。初值配对由次数正交消失，末端以真实收缩和面动量估计支付 $1/\sqrt{n+1}$，没有乘上 $Bn$。由 $\epsilon\sqrt n$ 有界和最终 $\epsilon\le1$ 支付升阶、一次及二次余项。对称化与生成元对易，故[对偶估计](../../lean/SlabHeat3D/Invar201Dual.lean#L46)对有序 $H$ 成立，即 $|f(H)|\le L|H|_V$ 且 $|f(\mathsf C H)|\le d_n L|H|_V$。这保留了 [(207)](../rounds/ROUND23_ONE_LEG.md#L96-L103) 所需的 $H=Z_h V_l$。

**代回。** [分开的端面和体输入](../../lean/SlabHeat3D/Invar201Physical.lean#L26)尚未乘时钟权，可取同一个 $C$。纸面两项相加可取 $C+L$。[恢复 (111)](../../lean/SlabHeat3D/Invar201Physical.lean#L51) 后，用一个非负可积的 $b(\eta)$ 替代张量界中的 $C$，对偶常数仍为 $L$。[短时积分](../../lean/SlabHeat3D/Invar201Time.lean#L76)给 $|P(t)V_l-V_l|_V\le t|\mathsf C V_l|_V$。故[固定频率和固定有界时间区间](../../lean/SlabHeat3D/Invar201Board.lean#L34)上误差一致趋零。这里没有对全部频率宣称一致趋零。

(202) 的单腿伴随替换、(203) 的时间截尾、(207) 中开板与体内算子的比较及 (210) 的带号合并均待证。


## R23 单腿伴随与局部矩阵

[R23 (202)–(203)](../rounds/ROUND23_ONE_LEG.md#L27-L44) 在 [R22 (199)](../rounds/ROUND22_LOCAL_CONTACTS.md#L126-L149) 中的作用是合并相邻两层的两项。代码取 $l=j+1$，$j\ge0$。张量次数为 $2l+2$，频率为 $\xi=\eta/n$，$V_l=(\sqrt n)^{-l}Y_l$。

**指定一条腿。** [其余腿传播](../../lean/SlabHeat3D/Leg202Rest.lean#L20)保留原槽顺序，与指定腿上的矩阵对易，合起来[精确恢复 (197) 的核](../../lean/SlabHeat3D/Leg202Rest.lean#L77)。开板传播是收缩。在复系数上，[实矩阵的转置给出伴随](../../lean/SlabHeat3D/Leg202Adjoint.lean#L28)。[正算子的二次型比较](../../lean/SlabHeat3D/Leg202Loss.lean#L27)给出

$$
 |(I-U_h^*U_h)x|_V^2\le |x|_V^2-|U_hx|_V^2
 \le |x|_V^2-|P_jx|_V^2 .
$$

这里 $P_j$ 按纸面表示全部槽的传播。写 $e=|P_jx-x|_V$，右端至多 $2|x|_V e$。在 $P_jx$ 上作用 $U_h^*$，[替换误差](../../lean/SlabHeat3D/Leg202Loss.lean#L57)至多 $\sqrt{2|x|_V e}+e$。代入 (201) 即得 [(202) 对分开输入与合并输入的结论](../../lean/SlabHeat3D/Leg202Physical.lean#L26)。固定频率和有界时间区间后，阈值同时适用于所有时刻和所有指定腿。

**静态项。** 记 $Q$ 的各行为 $a_i^T$，$G=K_H^{-1}$，$G^{\circ3}$ 表示逐元立方。用 [R10 (84) 的分部](../rounds/ROUND10_LONG_STATIC.md#L41-L51)和 [R11 (95) 的整块估计](../../lean/SlabHeat3D/Static44Taylor.lean#L63)，在[原能量坐标](../../lean/SlabHeat3D/Local203Ward.lean#L52)得到
$D_*=6Q^T G^{\circ3}Q+O_{\rm op}(\epsilon)$。
[由 $Ca_i=-b_i$](../../lean/SlabHeat3D/Local203Chart.lean#L53) 得
$-D_*C^T=6K_q+O_{\rm op}(\epsilon)$。
[两项余量均在算子范数中验证](../../lean/SlabHeat3D/Local203Static.lean#L31)。除以 $\epsilon$ 时只用 $\epsilon>0$，原序列由 $n\epsilon^2\to\ell>0$ 保证最终成立。首层原初始四次项已经是 $6K_q$，无需该余量。

**下一层下降。** 用下一层的 $R_{l+1}$ 和三角相位，超出该窗后把权延为零。[逐时误差](../../lean/SlabHeat3D/Local203Point.lean#L45)由 (202) 的误差和权与一的差控制，也有两倍收缩界。固定时间时权趋于一。用 (197) 前的 $C(1+t)^{-7/6}$ [撤去尾部](../../lean/SlabHeat3D/Local203Tail.lean#L42)，得到[时间积分替换](../../lean/SlabHeat3D/Local203Integral.lean#L46)。在半轴上积分的只有标量上界。实际开板矩阵用原上限 $(B+1)n$，得到

$$
 B_n^{\rm loc}=6K_q-6\int_0^{(B+1)n}K(t)U(t)^*\,dt .
$$

伴随在 $K(t)$ 右侧，$K_q$ 与 $K(0)$ 的输出不同。主线使用这个上限，没有另证任选较短上限的推广。

**真实配对。** [恢复 (199) 的符号和次数](../../lean/SlabHeat3D/Local203Pair.lean#L20)。写 $M_1=6\mathsf Q_4$，$M_l=\mathsf M_{j_l}$（$l\ge2$），并令

$$
 H_l=M_lY_l-6\int_0^{R_{l+1}}w_{l+1}(t)\mathsf T_{j_l}(t)Y_l\,dt
          -\sum_h(B_n^{\rm loc})_hY_l .
$$

[归一化系数误差](../../lean/SlabHeat3D/Local203Sequence.lean#L31) 满足 $n^{-l/2}|H_l|_V\to0$，有可积频率支配。$\epsilon^l n^{l/2}$ 有界。[固定层结论](../../lean/SlabHeat3D/Local203Physical.lean#L29)为原合并测试上 $\epsilon^l[O_{j_l}(H_l),S_\eta]$ 最终可积且带号频率积分趋零。保留了 $Y_l$ 内的长时开板传播、整个真实源和 (199) 的平均项。下一步是 [(204) 的端面带质量](../rounds/ROUND23_ONE_LEG.md#L46-L62)，再接体内符号和 (207)。没有对增长的层数断言上述误差一致，(210) 的末层和撤限仍待证。


## R23 固定端面带

[R23 (204)](../rounds/ROUND23_ONE_LEG.md#L46-L62) 取固定 $l=j+1$、$\xi=\eta/n$ 和非负整数 $d$。保留 $V_l=(\sqrt n)^{-l}Y_l$ 和体积归一化。[逐点公式](../../lean/SlabHeat3D/Band204Physical.lean#L24)只检查第 $h$ 条腿的法向坐标 $i$ 是否满足 $\min(i,n-i)\le d$。该腿的位置能量和动量都保留，其余腿仍取全指标。结论为 $|(E_d)_h V_l|_V=o(1)$，对所选腿一致。

**耗散和差分。** 把全部系数放入带原归一化的复 Euclidean 空间，用实内积求范数平方的导数。$n>0$ 时两面分离，摩擦在动量端面上的值为一。由 $C+C^T$ 的块式得到[精确耗散](../../lean/SlabHeat3D/Band204Loss.lean#L40)
$$
2\int_0^1 |(\Gamma^{1/2}P_p U(t))_h V_l|_V^2\,dt
=|V_l|_V^2-|U(1)_h V_l|_V^2.
$$
右侧由 (202) 中的整张量损失比较和 (201) 的短时推论趋零。对任意固定阶 $r$，导数受 $\|C\|^r |V_l|_V$ 控制，所用上界与板尺寸无关。[前向差分](../../lean/SlabHeat3D/Band204Difference.lean#L55)先由 Lipschitz 界把积分小量变成短区间上的一致小量，再逐阶缩短区间。为给定误差先选步长，再取尺寸充分大，得到[零时各固定阶端面动量导数趋零](../../lean/SlabHeat3D/Band204Zero.lean#L20)。

**向内递推。** 令 $M_d$ 为格点带投影，$H=M_dK_H(1-M_d)$。从实际键的关联矩阵读出不同法向层之间的系数。仅同横坐标的最近邻贡献 $-1$。当 $n>2d+2$ 时，两侧各新增一层，故 [$H^T H=M_{d+1}-M_d$](../../lean/SlabHeat3D/Band204Strip.lean#L45)。这是固定 $d$ 后自动成立的尺寸条件。由 $p''=-K_Hp-\Gamma p'$ [解出新增一层](../../lean/SlabHeat3D/Band204Step.lean#L52)，带内块保留横向作用及 Hartree 对角项，算子范数一致有界。[归纳](../../lean/SlabHeat3D/Band204Inward.lean#L19)对每一深度同时保留任意固定导数阶，因而可调用前一深度的 $r+2$ 阶。

**位置项。** $p'=\sqrt{K_H}z-\Gamma p$ 给出 $M_d\sqrt{K_H}z$ 的小量。用次数 $m$ 的多项式 $Q$ 逼近逆平方根，$M_d Q(K_H)=M_d Q(K_H)M_{d+m}$。先选精度、固定加宽量，再取尺寸趋于无穷。[算子余项](../../lean/SlabHeat3D/Band204Local.lean#L55)仅付逼近误差乘以根算子界和原张量范数。[合并极限](../../lean/SlabHeat3D/Band204Limit.lean#L18)使用 (201) 的两条张量估计，随后代回 [(111) 的两项](../../lean/SlabHeat3D/Band204Physical.lean#L42)及[原时钟权合并项](../../lean/SlabHeat3D/Band204Physical.lean#L58)。

**下游。** [(205)](../rounds/ROUND23_ONE_LEG.md#L65-L84) 在有限距离逼近后要丢弃只支持于端面带的输入列。(204) 已给出所需小量。还须核对开板和体内符号的逼近、列匹配、尾界，以及先作用固定连续乘子后供 [(207)](../rounds/ROUND23_ONE_LEG.md#L85-L103) 使用的版本。未取随尺寸增长的带宽，未交换频率积分或层截断。


## R23 短时周期比较

[R23 (205)](../rounds/ROUND23_ONE_LEG.md#L65-L84) 中记 $B^{\rm per}_{n,T}$ 为裸周期板上积分只到 $T$ 的矩阵。本轮已在原输入上证明
$$
\forall r>0,\quad \text{对充分大的 }T,\quad \text{对充分大的 }n,\quad
\max_h |(B^{\rm loc}_n-B^{\rm per}_{n,T})_h V_l|_V<r.
$$
这里固定 $l=j+1$、$\eta$，仍取 $\xi=\eta/n$。尺寸阈值可以依赖 $T$。见 [(111) 两项](../../lean/SlabHeat3D/Bulk205Physical.lean#L26)和[带原时钟权的总输入](../../lean/SlabHeat3D/Bulk205Physical.lean#L43)。还需把 $B^{\rm per}_{n,T}$ 与原文采样的 $B_\infty$ 比较。

**两块板的共同逼近。** [原刚度减去 Hartree 偏移](../../lean/SlabHeat3D/Bulk205Boundary.lean#L46)的算子误差至多 $3\epsilon/\nu^2$。两块裸板的区别只在闭合弹簧和开板摩擦。由两者的共同谱区间选[相同的多项式](../../lean/SlabHeat3D/Bulk205Functional.lean#L32)逼近正负平方根。对 $0\le t\le T$，[矩阵指数](../../lean/SlabHeat3D/Bulk205Algebra.lean#L93)也用共同截断阶。[逐元积](../../lean/SlabHeat3D/Bulk205Product.lean#L14)按张量积限制到相同指标证明 $\|A\odot B\|\le\|A\|\|B\|$，从而逐元立方的逼近误差在有界集上一致。

**远离端面的列。** 开板与有限周期板已经使用相同格点。[比较两块矩阵时](../../lean/SlabHeat3D/Bulk205Match.lean#L15)只跟踪深度变化和离面后的逐项相等。若两个因子的带宽分别是 $r,s$，则乘积只需 $r+s$。周期首尾相邻的两层深度都为零。这个论证只支付两块有限板之间的差异，尚未用它识别无限晶格的周期化。[近面余项](../../lean/SlabHeat3D/Bulk205Cut.lean#L23)在两个逼近误差各不超过 $e$、原算子范数各不超过 $C$ 时至多为
$$
2e|V_l|_V+2(C+e)|(E_d)_h V_l|_V.
$$
先选 $e$，再固定所得带宽 $d$，[用 (204) 取尺寸极限](../../lean/SlabHeat3D/Bulk205Transfer.lean#L23)。这也给出[原张量上的漂移替换](../../lean/SlabHeat3D/Bulk205Board.lean#L20)。先在同一腿作用 $Z$ 的情形仍需证明。

**恢复原开板上限。** [短时返回核](../../lean/SlabHeat3D/Bulk205Compare.lean#L28)保留 (203) 乘积次序。令 $f(t)=C(1+t)^{-7/6}$ 为原开板上限内的支配，$|V_l|_V\le b$。若静态差及短时被积差作用后的范数均不超过 $e$，则[整个差](../../lean/SlabHeat3D/Bulk205Integral.lean#L49)至多为
$$
6\left(e+Te+b\int_T^\infty f(t)\,dt\right).
$$
只把标量支配函数积分到无穷远。原开板上限仍为 $(B+1)n$，裸周期传播只用到固定 $T$。

**有限网格与下一步。** [精确网格公式](../../lean/SlabHeat3D/Bulk205Symbol.lean#L42)中令 $V$ 表示板体积，$\chi_q$ 为原网格字符。由[位置行](../../lean/SlabHeat3D/Bulk205Grid.lean#L26)和[余弦等式](../../lean/SlabHeat3D/Bulk205Symbol.lean#L16)，有限网格上的标量是
$$
h_{n,t}(k)=\sum_z\chi_k(-z)
  \left(\frac1V\sum_q\chi_q(z)\frac{\cos(t\Omega(q))}{\Omega(q)^2}\right)^3 .
$$
位置输出含 $6h_{n,0}/\Omega$ 乘动量输入。动量输出含 $-6\int_0^T h_{n,t}$ 乘裸旋转的动量行，旋转在积分内。下一步在紧时间上比较 $h_{n,t}$ 与原文无限晶格 $h_t$，核对有限偏移周期化、归一 Haar 及符号方向。还要证明无限晶格一侧的一致可积尾界，再接 (206)–(207)。未假定有限周期传播在长时间衰减。

## R23 无限晶格替换

[R23 (205)](../rounds/ROUND23_ONE_LEG.md#L65-L83) 已在 [两个分离输入](../../lean/SlabHeat3D/Haar205Physical.lean#L41)和[原权合并输入](../../lean/SlabHeat3D/Haar205Physical.lean#L56)上验证。对固定层、固定 $\eta$ 和任意容差，充分大的板上每一腿都满足
$$
 |(B_n^{\rm loc}-B_\infty)_h V_l|_V < \text{容差}.
$$
原频率仍为 $\eta/n$，原开板返回积分上限仍为 $(B+1)n$。此前的[短时周期比较](#r23-短时周期比较)只用作中间步骤。

**符号和归一化。** [原 Haar 公式](../../lean/SlabHeat3D/Haar205Physical.lean#L25)把内部系数的位移重编号为 $-x$，恢复 $H_t(x)$ 的正号和外层负号。内层用概率 Haar 测度。先积分再立方，外层对全部整数位移求和。[绝对可和性](../../lean/SlabHeat3D/Haar205Mass.lean#L35)由平方和与单项界给出。[色散估计](../../lean/SlabHeat3D/Haar205Mass.lean#L71)只对一个因子用 (35)，其余两个因子的平方和由 Parseval 控制，得到 $\sup_k|h_t(k)|\le C(1+t)^{-7/6}$。[实偶性](../../lean/SlabHeat3D/Haar205Even.lean#L40)用反向波矢换元，[连续性](../../lean/SlabHeat3D/Haar205Continuous.lean#L35)同时覆盖时间和波矢。

**固定距离与采样。** 设两个位置符号的上界为 $K$、一致差为 $d$。[Haar 系数](../../lean/SlabHeat3D/Haar205Compare.lean#L40)和[有限网格系数](../../lean/SlabHeat3D/Haar205Compare.lean#L63)各自的平方和至多 $K^2$，逐项差至多 $d$。分解立方差后，两侧的立方和误差各至多 $4dK^2$，与尺寸无关。[固定有限支撑](../../lean/SlabHeat3D/Haar205Wrap.lean#L44)下，同一位移的系数先合并，互异位移在充分大的板上无重合，故周期化后立方符号在网格上精确相等。对紧时间窗取有限个这样的逼近，得到[全网格一致误差趋零](../../lean/SlabHeat3D/Haar205Sample.lean#L63)。

**撤去截断。** [连续符号](../../lean/SlabHeat3D/Haar205Symbol.lean#L21)的位置行保留 $6h_0/\Omega$，动量行保留 $-6$ 和 $e^{-tJ}$ 的动量行。用上面的衰减和有界旋转得到[一致可积尾界](../../lean/SlabHeat3D/Haar205Return.lean#L57)。反向共轭对称保证[实矩阵采样](../../lean/SlabHeat3D/Haar205Multiplier.lean#L23)在任意复输入上具有[原符号的 Fourier 作用](../../lean/SlabHeat3D/Haar205Symbol.lean#L57)。[Parseval](../../lean/SlabHeat3D/Haar205Norm.lean#L31)两侧的网格体积相消，给出[短时周期矩阵到采样矩阵的算子误差](../../lean/SlabHeat3D/Haar205Limit.lean#L66)。对给定容差，[同时选定两端尾界允许的固定截断](../../lean/SlabHeat3D/Haar205Board.lean#L21)，再让尺寸增大。只有开板比较使用 (204) 的输入面带小量。

**下游边界。** [紧接 (205) 的一段](../rounds/ROUND23_ONE_LEG.md#L85-L103)还需对先作用 $Z_h$ 的输入使用漂移替换。(207) 只要求不同极化块对真实源配对的贡献趋零。频率积分仍需 (201) 的支配。

## R23 极化分块与固定层回代

[R23 (206)–(207)](../rounds/ROUND23_ONE_LEG.md#L85-L103) 已验证。[两个分离输入](../../lean/SlabHeat3D/Polar207Physical.lean#L25)与[原权合并输入](../../lean/SlabHeat3D/Polar207Physical.lean#L41)均在每个固定层、固定 $\eta$ 和任一作用腿上给出 $f_j((B_\infty-D)_hV_l)=o(1)$。

**极化系数。** 采用原能量坐标，$e_s=(1,-is)/\sqrt2$，$\Pi_s=e_se_s^*$。由[两侧特征值与分块](../../lean/SlabHeat3D/Polar206Blocks.lean#L28)及 (205) 的绝对可积尾界，将动量行作用于 $e_s$ 后移入积分，得到
$$
 e_s^*B_\infty e_s=-3is\,h_0/\Omega-3\int_0^\infty h_t e^{-is\Omega t}\,dt.
$$
[系数及同极化块](../../lean/SlabHeat3D/Polar206Diagonal.lean#L48)恢复了两个 $1/2$ 因子。对另两个块分别除以左右特征值之差，得[原文的连续乘子 $Z$](../../lean/SlabHeat3D/Polar206Exchange.lean#L16)。正钉扎保证分母非零。反向波矢取共轭交换两个极化，故 $D,Z$ 都保持实场。[网格上的等式](../../lean/SlabHeat3D/Polar206Grid.lean#L52)为 $B_\infty-D=JZ-ZJ$，其中 $J$ 对应裸周期漂移的转置。

**先作用乘子的次序。** [三角多项式逼近](../../lean/SlabHeat3D/Polar206Approx.lean#L53)在网格上用 Parseval 控制算子误差。对实输入取实部保留同一误差界。即使周期平移跨面，[到最近端面的距离变化](../../lean/SlabHeat3D/Polar206Width.lean#L49)仍至多为法向位移的绝对值。于是先固定逼近精度，再把 (204) 的带宽加上多项式的支撑宽度。[比较两个乘积次序](../../lean/SlabHeat3D/Polar207Transfer.lean#L20)时，(201) 和 (204) 都只施加在原 $V_l$ 上。无需假定 $Z_hV_l$ 也满足 (201)。

**真实源配对。** [其他腿严格对易](../../lean/SlabHeat3D/Polar207Leg.lean#L35)。设 $E=[C^T,Z]-(B_\infty-D)$，由上一步 $|E_hV_l|_V=o(1)$。[原配对等式和上界](../../lean/SlabHeat3D/Polar207Pair.lean#L28)给出
$$
 f_j((B_\infty-D)_hV_l)=f_j(\mathsf C_j Z_hV_l)-f_j(Z_h\mathsf C_jV_l)-f_j(E_hV_l).
$$
若 (201) 的源和张量常数分别为 $L,b$，$\|Z\|\le C$，右侧绝对值至多
$2(n^{-1/2}+|\eta/n|)LCb+L|E_hV_l|_V$。这证明逐频率配对消失。未主张不同极化块作用后的张量范数消失。

**代回 (210)。** [恢复原系数](../../lean/SlabHeat3D/Polar207Layer.lean#L38)时 $l=j+1$，$\epsilon^l$ 与 $Y_l=n^{l/2}V_l$ 合成 $(\epsilon\sqrt n)^l$。对每个固定 $l$ 恢复全部腿。[开板局部矩阵和 $D$ 的统一界](../../lean/SlabHeat3D/Polar207Point.lean#L55)与 (201) 首界给出可积频率支配。结合 [MatchesTime 下的可积性与带号极限](../../lean/SlabHeat3D/Polar207Integral.lean#L28)、(203) 的真实配对等式，得到[第 $l$ 层的原差](../../lean/SlabHeat3D/Polar207Join.lean#L20)可积且[积分趋零](../../lean/SlabHeat3D/Polar207Retained.lean#L29)。$l=1$ 使用初始四阶项，每一层都保留从 $l+1$ 返回的下降。长时 $Y_l$ 和真实源均未改动。

**余项。** [(210)](../rounds/ROUND23_ONE_LEG.md#L127-L146) 仍需把 (200) 的截断取到 $L+1$，支付第 $L+1$ 层的平均与静态项，然后按原次序撤截断。接入 R24 还需 [(208)](../rounds/ROUND23_ONE_LEG.md#L105-L116)。


## R23 撤去层截断

[R23 §6](../rounds/ROUND23_ONE_LEG.md#L127-L146) 的 [`r23_210`](../../lean/SlabHeat3D/Top210Physical.lean#L48) 对每个固定的原合并测试给出
$$
\lim_{L\to\infty}\limsup_n
\left|\int\big([\mathcal A_6X_2,S_\eta]-[W_L,S_\eta]\big)\,d\eta\right|=0 .
$$
Lean 同时验证先后充分大的 $L,n$ 下两项可积，且内层取上极限的实数列最终有上界。开板时钟、真实 Gibbs 源和 (119) 的合并权都保留。

**边界层。** 在 [R22 (200)](../../lean/SlabHeat3D/Join199Physical.lean#L28) 取 $L_0=L+1$。记 $m_l,t_l$ 为带原系数的平均和静态读数，$t_1$ 为初始四阶项，$e_l$ 为本层静态项减去来自下一层的下降及单腿和读数。[逐层等式](../../lean/SlabHeat3D/Top210Terms.lean#L38)相加得到[逐频率恒等式](../../lean/SlabHeat3D/Top210Sum.lean#L24)
$$
 [\mathcal V_{L+1},S_\eta]-[W_L,S_\eta]
 =\sum_{l=1}^L e_l+m_{L+1}+t_{L+1}.
$$
$e_L$ 包含最后一次下降。用 (202)–(207) 的[已证固定层替换](../../lean/SlabHeat3D/Polar207Retained.lean#L29)，对每个固定 $L$，[有限和的带号积分](../../lean/SlabHeat3D/Top210Fixed.lean#L38)趋零。

**两项上界。** 平均直接用 (184) 的第一项。[静态项](../../lean/SlabHeat3D/Top210Static.lean#L21)先用 (183) 的整层界，再对 $j_l$ 条腿求和。矩阵范数由 (197) 在零时的界及 (203) 的静态误差一致控制。[次数和阶乘](../../lean/SlabHeat3D/Top210Cost.lean#L14)随 (173) 一起吸收进 $e^{C(l+1)^6}$。令 $i=L-1$，用 (185) 前的同一可求和序列，得到[与截断无关的常数](../../lean/SlabHeat3D/Top210Board.lean#L22)和 $u_i\to0$，使
$$
 |m_{L+1}+t_{L+1}|\le u_i |K|_V
 \le u_i\sqrt{2}\,b(\eta)/2 .
$$
这里 $K$ 是初始二槽输入，$b$ 是 (191) 的可积支配。每个 $i$ 的尺寸门槛可以不同。[积分界](../../lean/SlabHeat3D/Top210Integral.lean#L26)因此允许先取尺寸上极限，再撤去截断。

**下游。** [R24 (211)](../rounds/ROUND24_DRESSED.md#L15-L24) 仍须证明两类固定层读数消失。[R24 代回 (210)](../rounds/ROUND24_DRESSED.md#L250) 才能消去整个六阶积分。其中 (223) 要用损失边际 (208)。


## R23 损失边际

[R23 §5](../rounds/ROUND23_ONE_LEG.md#L105-L118) 在外腿 $k_0$ 上的[测度等式](../../lean/SlabHeat3D/Loss208Measure.lean#L18)为
$$
 \lambda(k_0)\,dk_0=(\operatorname{pr}_0)_*
 \left(\frac{9\pi}{8\Omega_1^2\Omega_2^2\Omega_3^2}\,d\rho_{\rm reg}\right),
 \qquad k_3=k_0+k_1-k_2.
$$
这里 $dk_0$ 是归一化 Haar 测度。[两种极化](../../lean/SlabHeat3D/Loss208Marginal.lean#L17)均给出 $\lambda=-\Re d_s$。由 (206) 的矩阵元和时间支配，得到[连续性及实部公式](../../lean/SlabHeat3D/Loss208Time.lean#L24)。静态项的实部为零。

**正宽。** 在任意连续外腿测试下，[三核卷积](../../lean/SlabHeat3D/Loss208Cube.lean#L22)由绝对可和的 Fourier 系数与四腿闭合恒等式给出。恢复三份 $\cos(t\Omega)/\Omega^2$。[展开三余弦](../../lean/SlabHeat3D/Loss208Signs.lean#L45)，固定外相位后有八种符号，各占 $1/8$。在 $u>0$ 时，[半轴变换](../../lean/SlabHeat3D/Loss208Damped.lean#L52)给 $u/(u^2+\Phi^2)=\pi\delta_u(\Phi)$。这里保持外腿不动，并用余弦的偶性统一相位的整体符号。

**撤宽。** 严格次可加性排除五种符号。其余三种在两个[保外腿的换元](../../lean/SlabHeat3D/Loss208Permute.lean#L35)下相等。[动量翻转](../../lean/SlabHeat3D/Loss208Regular.lean#L36)恢复原约束，再用 [R6 (53) 后](../rounds/ROUND6_FIRST_COLLISION.md#L127-L129)的正则测度极限处理连续权。因此[总系数](../../lean/SlabHeat3D/Loss208Limit.lean#L44)为 $3\cdot3\pi/8$，无临界集附加质量。另一方面，(206) 中的时间可积上界使[撤宽对外腿一致](../../lean/SlabHeat3D/Loss208Uniform.lean#L17)。这给出[任意连续测试等式](../../lean/SlabHeat3D/Loss208Marginal.lean#L23)。利用 Haar 满支撑，[连续下界比较](../../lean/SlabHeat3D/Loss208Density.lean#L50)先给出 $\lambda\ge0$，从而可直接比较两个有限正测度。

**预定算子。** 在 [R1 的 $q_3$](../rounds/ROUND1_CROSSING.md#L138-L146) 中，正宽时循环四腿并在撤宽后保留[四个平方项相等](../../lean/SlabHeat3D/Loss208Cycle.lean#L42)。每项抵消被选中那条腿的一份 $\Omega_i^2$。对任意两个连续测试，[对角项之和](../../lean/SlabHeat3D/Loss208Diagonal.lean#L28)的系数 $4\cdot9\pi/16$ 对应乘子 $2\lambda$。完整算子仍含交叉项。[R24 (223)](../rounds/ROUND24_DRESSED.md#L199-L214) 的单腿能量用 $\lambda$。

**范围。** 下节补上 R27 所需的 $\min\lambda>0$。上述等式没有给出完整碰撞算子的谱隙、逆矩或真实半群的衰减率。


## R23 单腿损失的正最小值

[R23 (208) 后](../rounds/ROUND23_ONE_LEG.md#L118)固定外腿 $a$。[选取另一腿](../../lean/SlabHeat3D/Pos208Exchange.lean#L59) $b$ 使第一速度分量不同。在 $(a,b,a,b)$ 相位为零，对第三腿第一角坐标的偏导是 $v_1(b)-v_1(a)$。这里已计入第四腿随第三腿的变化。[重排角坐标](../../lean/SlabHeat3D/Pos208Chart.lean#L37)保留外腿和体积，复用 R6 的隐函数图。

取中心为一的[光滑角坐标截断](../../lean/SlabHeat3D/Pos208Cut.lean#L16)。Lean 对延拓后的函数只需要连续性。乘以截在一以下的 (208) 正密度后，[图上的被积函数](../../lean/SlabHeat3D/Pos208Graph.lean#L34)在中心仍严格正。在小球内取常数下界，固定外腿后积掉五个自由坐标。[外腿角坐标](../../lean/SlabHeat3D/Pos208Outer.lean#L17)上的体积控制归一化 Haar 测度。故存在邻域 $U\ni a$ 和 $L>0$，对支在 $U$ 内且值在 $[0,1]$ 的连续测试 $g$，
$$
 L\int g\,dk_0 \le (2\pi)^9\int \lambda g\,dk_0.
$$
左侧来自[图上的乘积积分](../../lean/SlabHeat3D/Pos208Box.lean#L17)，右侧来自[正则余面积公式和 (208)](../../lean/SlabHeat3D/Pos208Compare.lean#L17)。若某点违反逐点不等式，连续性给出开集，在其中取该点为一的连续测试。[Haar 对非空开集赋正质量](../../lean/SlabHeat3D/Pos208Order.lean#L14)，产生矛盾。紧性给出[取到的正最小值](../../lean/SlabHeat3D/Pos208Minimum.lean#L34)。两个极化的 $-\Re d_s$ 共用它。

**实际调用。** [R27 (251)](../rounds/ROUND27_KINETIC_DC.md#L15-L24) 需要对角乘子 $2\lambda$ 的严格正下界。交叉项紧性、零空间识别和奇部逆矩仍待证。[R24 (214)](../rounds/ROUND24_DRESSED.md#L55-L74) 使用多项式传播和分层阻尼，[(223)–(224)](../rounds/ROUND24_DRESSED.md#L199-L224) 使用同一损失的精确系数和上下界 $0\le L_k\le\ell\|\lambda\|_\infty j(k)N_k^2$。所选证明没有调用 (209)。这里没有得到真实半群的衰减率。


## R24 固定层输入的多项式替换

[R24 §1](../rounds/ROUND24_DRESSED.md#L15-L27) 对 (111) 的端面与体内输入各固定一层和频率，暂时取下外部时钟权。Lean 已证明下面的替换。原配对趋零仍需 §2 以后的论证。

**原符号。** [逐坐标反射](../../lean/SlabHeat3D/Poly211Reflect.lean#L65)同时作用于 Haar 变量和整数 Fourier 指标，保留 (206) 里的三次系数。由 $\Omega^2$ 与两个横向余弦恢复纵向余弦，故实函数 $a=\Re d_+$ 与 $b=\Im d_+/\Omega$ 连续且[在每条纤维上相同](../../lean/SlabHeat3D/Poly211Data.lean#L37)。两个极化共轭，[能量坐标中的矩阵](../../lean/SlabHeat3D/Poly211Symbol.lean#L21)为 $aI+bJ$。这里 $J$ 取张量腿作用所需的转置方向。

**同一个固定多项式。** 在上述三变量的紧像上分别作[实多项式一致逼近](../../lean/SlabHeat3D/Poly211Algebra.lean#L58)。用 $P,Q$ 记两份实系数，令
$$
 P_0(A)=P(-A^2,T_y,T_z)+Q(-A^2,T_y,T_z)A .
$$
$T_y,T_z$ 是[两横向的正反平移平均](../../lean/SlabHeat3D/Poly211Shift.lean#L26)，小环上两项重合也保留。由离散 Fourier 作用和 Parseval，[在全部裸周期板](../../lean/SlabHeat3D/Poly211Grid.lean#L96)上有 $\|D-P_0(J)\|\le\delta$。同一构造也可按 (214) 的精度独立选另一个多项式。

**原开板。** 两横向平移保持到端面的深度。[固定多项式的乘积](../../lean/SlabHeat3D/Poly211Open.lean#L77)继承 (205) 所用的开板与周期板比较。先固定多项式和 (204) 的带宽，再增大尺寸，[每个标记腿](../../lean/SlabHeat3D/Poly211Transfer.lean#L23)上 $P_0(C^T)-P_0(J)$ 对 (201) 输入的误差趋零。保留 $C^T$ 的端面摩擦和 Hartree 根。没有假设开板多项式耗散，也没有在整个开板算子范数中断言这个差趋零。

**两种末段。** 保留原三角权，或只把最后一次积分换为纯相位。[后者的分部](../../lean/SlabHeat3D/Poly211Phase.lean#L93)保留两个有界端点。沿 (191) 的全部标记路径求和，得到同一个 (201) 预算。[两类 (111) 输入](../../lean/SlabHeat3D/Poly211Inputs.lean#L23)共享对频率一致的张量和真实源对偶界。

**代回强度。** [实际替换定理](../../lean/SlabHeat3D/Poly211Physical.lean#L36)对固定层和任意 $\delta>0$ 先选实系数，再对每个固定 $\eta$ 取充分大的尺寸。记 $Y=D_{[j_l]}V_l$、$Z=P_0(C^T)_{[j_l]}V_l$，方括号表示对所有腿相加。两种输入和两种末段权同时满足
$$
 |Y-Z|_V<\delta,\qquad
 |[O_{j_l}\operatorname{Sym}Y,S_\eta]-[O_{j_l}\operatorname{Sym}Z,S_\eta]|<\delta .
$$
恒等输入和固定多项式输入的体积归一范数有对 $\eta$ 一致的上界。常数允许依赖多项式和层。小误差的尺寸起点允许依赖 $\eta$。

**恢复 (210)。** [平均项](../../lean/SlabHeat3D/Poly211Weights.lean#L24)在 $l=i+2$ 乘 $(\epsilon\sqrt n)^i n/R_l$，其中 $n/R_l=\exp(\mathrm{windowExponent}(i))$。[单腿项](../../lean/SlabHeat3D/Poly211Weights.lean#L46)在 $l=j+1$ 乘 $(\epsilon\sqrt n)^{j+1}$。两系数[逐固定层有界](../../lean/SlabHeat3D/Poly211Weights.lean#L62)。未交换撤去逼近、尺寸极限与增长层截断的次序。

## R24 原相位的时间逼近

[R24 §2](../rounds/ROUND24_DRESSED.md#L29-L41) 在 (212) 后只对固定层、固定空间输入换权。写 $w(r)=e^{i\eta(B-r)}$，$V=(n+1)M^2$，$f=O_j\operatorname{Sym}H$。由[原时钟换元](../../lean/SlabHeat3D/Clock211Time.lean#L19)，$t=n(B-r)$，原配对是 $\int_0^B w(r)K_f(r)\,dr$，其中

$$
 K_f(r)=\frac nV\int (P_{n(B-r)}\sigma)(z)\, f(\Theta z)\,d\mu(z).
$$

$\Theta$ 是动量反演。这里是双线性配对。用 [(102)](WEIGHTED_SOURCE.md) 的时钟平方界和 Cauchy–Schwarz 得到[有限板误差](../../lean/SlabHeat3D/Clock211Time.lean#L44)

$$
 \left|[f,S_\eta]-\int_0^B g(r)K_f(r)\,dr\right|^2
 \le \|w-g\|_{L^2(0,B)}^2\frac{n}{n+1}\frac{1}{V}\int |f|^2\,d\mu .
$$

[截断](../../lean/SlabHeat3D/Clock211Cut.lean#L21)取光滑函数乘 $w$，支撑紧含于 $(0,B)$，只在两端长度各 $d$ 的区间付出至多 $2d$ 的平方误差。无需在端点逼近导数。[分阶代表](../../lean/SlabHeat3D/Clock211Grade.lean#L38)用实部、虚部的正交投影和唯一性识别 Gibbs 等价类。反演保持 Gibbs 测度，故[换权积分](../../lean/SlabHeat3D/Clock211Grade.lean#L70)恰是[分阶恒等式](../../lean/SlabHeat3D/SlotIdentity.lean#L50)使用的同一个时间读数。

[固定层界](../../lean/SlabHeat3D/Clock211Power.lean#L37)在原分阶小量条件下用 $2j! |H|_V^2$ 控制归一平方范数。沿给定序列该条件最终成立。[代回 (211)](../../lean/SlabHeat3D/Clock211Physical.lean#L24)时，先定精度与空间多项式，再逐固定 $\eta$ 选同一个 $g$，最后增大尺寸。两类 (111) 输入、两种末段权都满足

$$
 \left|[O_j\operatorname{Sym}X,S_\eta]-\mathcal F_j(gX)\right|<\delta,\qquad
 \left|[O_j\operatorname{Sym}D_{[j]}X,S_\eta]
       -\mathcal F_j(gP_0(C^T)_{[j]}X)\right|<\delta .
$$

第二式同时支付空间替换与时间换权。尺寸起点可依赖频率。右侧两个光滑测试读数已证趋零，撤去精度得到 (211)。[R24 (213) 第一式](GENERATOR_PARTS.md#r24-同阶漂移配对趋零)已证。[第二式](GENERATOR_PARTS.md#r24-三腿平均与空间截断)已覆盖 (218) 实际调用的三腿。[辅助传播](ENERGY_SLOT_TOWER.md#r24-辅助传播与有限层代入)已构造。[(215) 的局部矩阵和偏移求和](ENERGY_SLOT_TOWER.md#r24-局部矩阵与两腿偏移)已证。[(215) 第一式](ENERGY_SLOT_TOWER.md#r24-增长阶全范数)已对增长阶成立。[第二式与 (217)](ENERGY_SLOT_TOWER.md#r24-原历史与第零层极限)已接入原历史。[(218) 第一式和 (219)](ENERGY_SLOT_TOWER.md#r24-第零层下降与谐作用)已证。[(217) 后含旧腿读取](ENERGY_SLOT_TOWER.md#r24-含旧腿的两腿读取)已对有序积分和导数成立。[(218) 第二式](ENERGY_SLOT_TOWER.md#r24-完整返回算子)已在原阶乘时间范数中成立。[第三式](GENERATOR_PARTS.md#r24-两新腿的完整配对)已对所有固定层成立。[(220) 首式与相邻下降项](GENERATOR_PARTS.md#r24-真实下降配对)已接到实际投影。[(220) 第二式的开板配对](GENERATOR_PARTS.md#r24-同阶展开与开板配对)已证。体内替换和交换子配对已给出[(220) 完整第二式](../../lean/SlabHeat3D/Same220Second.lean#L21)。[(220) 逐时能量两式](GENERATOR_PARTS.md#r24-逐时能量与返回正号)也已对实际层及其导数验证。[(221) 增长末层与截断](ENERGY_SLOT_TOWER.md#r24-增长末层与截断)已证。这里再次使用 R21 第二节整块矩阵预算，最高次数包括末次升阶后的两条新腿。[(222) 共同子列与上极限](ENERGY_SLOT_TOWER.md#r24-共同子列与上极限)已证。[(223) 相邻层能量传递](ENERGY_SLOT_TOWER.md#r24-相邻层能量传递)已证。[(224)–(225) 加权能量与相邻层递推](ENERGY_SLOT_TOWER.md#r24-加权能量与相邻层递推)已证。[(226) 与原式的源配对 (211)](ENERGY_SLOT_TOWER.md#r24-撤去截层与恢复源配对)已证。下一步按 §8 作频率积分，代回 (210) 以证明 (227)。
