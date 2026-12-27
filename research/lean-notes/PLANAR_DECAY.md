# 秩一驻点消元后的完整二维积分

[第四轮第六节式 (35)](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)需要把一个横向平方和一个二维积分的衰减相乘。本次完成二维因子，覆盖所有移动参数和正时间的相对大小。

## 可直接调用的结论

固定正的完整质量平方 \(m_0\)、速度 \(v_0\) 和满足 Stationary、SmallRank 的实际角度 \(z\)。完整质量平方对应原文的 \(1+m\)。令 \(u=(m,v)\) 表示 Lean 中的移动参数，\(f_u(X)=\mathrm{planar}(z,u,X)\) 是[精确消元后的相位](CORNER_SPLITTING.md)。平面使用最大范数。

[uniform_planar_decay](../../lean/SlabHeat3D/PlanarDecay.lean) 给出 \(\delta,K>0\)，对任意 \(u,\ t>0,\ A\ge0\)，若复振幅 \(a\) 是紧支集 \(C^1\) 函数，且对支集内每个 \(X\) 有
\[
 d((u,X),((m_0,v_0),0))<\delta,\qquad
 |a(X)|,\ |\partial_1a(X)|,\ |\partial_2a(X)|\le A,
\]
则被积函数可积，且
\[
 \left|J\right|=
 \left|\int_{\mathbb R^2} e^{-it f_u(X)}a(X)\,dX\right|
 \le KA t^{-2/3}.
\]
振幅可以依赖参数和时间。若参数离开邻域，上述支集条件迫使振幅恒零。常数允许依赖参考驻点。两个[物理命题核对](../../lean/PhysicalStatementChecks.lean)分别展开原相位的复指数和原固定截断的面积因子。

## 统一带宽和法向梯度

沿用[外区证明](OUTER_INTEGRAL.md)的移动中心 \(C\)、\(s=\sqrt{m_0+6}/6\) 和 \(R=4|h|\)，其中 \(sD^2f_u(C)=hI\)。当 \(R\le t^{-1/3}\) 时已有完整结论。其余情形取
\[
 X=C+RY,\qquad F(Y)=R^{-3}f_u(C+RY),\qquad \tau=tR^3>1.
\]

[实际覆盖](../../lean/SlabHeat3D/LargePlanar.lean)对每个 \(\|o\|\le1\) 选择一个[已知导数类型的块](FIXED_BOX_TYPE.md)，其中心离 \(o\) 不到 \(\rho/2\)。取 \(L=\min(1,\rho/2)\)、\(d=L/1024\)。以 \(o\) 为中心的半宽 \(L\) 方块既在该块内，也在半宽 2 的大方块内。按该块的坐标顺序 \(e,n\)，写 \(Y=o+xe+qn\) 及 \(G(x,q)=sF_n(Y)\)。在整个方块上
\[
 1/8\le |G_q|\le3,\qquad |G_x|\le3.
\]
[坐标](../../lean/SlabHeat3D/AxisSquare.lean)、[一维中值估计](../../lean/SlabHeat3D/SquareRootLevel.lean)与[法向场](../../lean/SlabHeat3D/SquareField.lean)给出如下二分。

* 若 \(|G(0,0)|\ge L/64\)，则在半宽 \(d\) 的小方块上最多损失 \(6d\)，故 \(|F_n|\ge L/(128s)\)。可直接调用非驻点矩形估计。
* 若 \(|G(0,0)|<L/64\)，则对 \(|x|<2d\) 有 \(|G(x,0)|<L/32\)。法向导数连续且保持符号，到两端 \(\pm L/4\) 的变化量至少为 \(L/32\)。故存在唯一零点 \(q=g(x)\)，且 \(|g(x)|\le L/4\)。沿整条法向线段的唯一性使局部隐函数与所选根相等。[SquareGraph](../../lean/SlabHeat3D/SquareGraph.lean)由此在包含闭积分区间的开区间上得到光滑图。平移后半宽 \(L/2\) 的带包含原小方块内的全部支撑，又完全留在导数有效的区域。

[FrameIntegral](../../lean/SlabHeat3D/FrameIntegral.lean)先平移、交换坐标并用 Fubini，再逐纤维平移。两次限制积分区间都在被积函数为零处进行，无需在图的有效区间外延拓光滑性。[SquareDecay](../../lean/SlabHeat3D/SquareDecay.lean)验证可积性，再用[驻点带和非驻点矩形估计](STRIP_DECAY.md)。对支撑在小方块内、函数及两坐标导数受 \(Z\) 控制的振幅，整平面积不变，完整积分至多为
\(\mathrm{squareCost}(s,L) Z\tau^{-2/3}\)。这里直接保留最终需要的指数。原文提及的更强内球中间速率 \(\tau^{-3/4}\) 未在这些假设下主张。

## 有限覆盖、边缘和原时间

[FiniteProfile](../../lean/SlabHeat3D/FiniteProfile.lean)在闭单位方块上取半径 \(d/2\) 的有限子覆盖。初值 \(P=0\)。每加入一块，以内半径 \(d/2\)、外半径 \(d\) 的光滑截断 \(\chi_o\) 更新
\[
 P\longleftarrow P+(1-P)\chi_o.
\]
已经等于 1 的位置保持不变，且 \(|1-P|\le1\)。最后 \(P\) 在单位方块上等于 1，在半宽 2 外为零。各增量支撑在相应小方块内。[ProfileWeight](../../lean/SlabHeat3D/ProfileWeight.lean)用 \(R\le1\) 和乘积法则控制各增量乘 \(a(C+RY)\) 的一阶导数。[ProfileIntegral](../../lean/SlabHeat3D/ProfileIntegral.lean)同步累加可积性和常数，故没有重叠计数误差。

还须支付 \(1-P\) 对原积分的贡献。令 \(Q(X)=P((X-C)/R)\)。[ProfilePullback](../../lean/SlabHeat3D/ProfilePullback.lean)证明 \(1-Q\) 支撑在 \(\|X-C\|\ge R\)，以及
\[
 \|X-C\|\,|\partial_j Q(X)|\le B .
\]
链式法则中的 \(R^{-1}\) 由导数支撑上的 \(\|X-C\|\le2R\) 抵消。缩小联合邻域使原支集上 \(\|X-C\|\le1\)。[ProfileRest](../../lean/SlabHeat3D/ProfileRest.lean)将 \(a(1-Q)\) 的外区预算控制为 \((1+B)A\)，并证明精确差式
\[
 J-J_{\rm rest}
 =R^2\int e^{-i\tau F(Y)}a(C+RY)P(Y)\,dY .
\]
[large_planar](../../lean/SlabHeat3D/LargePlanar.lean)将外区定理用于剩余项，用 \(R^2\tau^{-2/3}=t^{-2/3}\) 还原内项。合并两种半径情形即得完整结论。

原来的 \(\mathrm{boxCut}\) 仍可原样使用。[whole_box_decay](../../lean/SlabHeat3D/PlanarDecay.lean)将完整 \(J\) 与已证的 \(J-R^2J_{\rm box}\) 比较，在同一中心、同一振幅和共同邻域中得到 \(|J_{\rm box}|\le KA\tau^{-2/3}\)。这一步只在 \(R>t^{-1/3}\) 时除以 \(R^2\)。

## 下一处接合

须在三角度原积分中带入实际换元、Jacobian 和局部截断，证明先积横向负平方后，所得平面振幅及其两个一阶导数有统一的 \(t^{-1/2}\) 预算，并核对支撑与积分次序。这样才可在秩一块上得到 \(t^{-7/6}\)。其余秩、全局参数覆盖及式 (35) 至 (26) 的传播估计仍需接合。这里没有推出非线性净热极限，⑥.7 的累计漂移仍开放。

[原三角度积分的后续证明](RANK_ONE_ANGLES.md)已完成实际 Jacobian、横向平方、混合导数和全部秩一邻域的有限覆盖。原标量色散前提现已等价归约到一个在这些驻点附近恒为零的光滑振幅所对应的核。剩余估计仍开放。
