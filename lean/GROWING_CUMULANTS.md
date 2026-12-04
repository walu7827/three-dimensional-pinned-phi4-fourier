# ① 穿越时间所需的增长阶估计

按 [R21 第二节](../ROUND21_MACRO_DENSITY.md#L32-L49) 及其引用核对。纸面目标是在
$\epsilon\exp(C(J+1)^4)\le 1/10$ 时，对最高次数 $J$ 统一证明
[R20 (173)–(176)](../ROUND20_TRUE_ENDPOINT.md) 的预算 $\exp(C(J+1)^4)$。
[R21 第四节](../ROUND21_MACRO_DENSITY.md#L82) 最后代入 $J=2k+4=O(\log\log n)$。
这保留了次数与尺寸的关系。任意有限标签数的恒等式本身不能推出这个预算。

## 第 1 步仍缺插值上的一致估计

[R7 第二节](../ROUND7_STATIC_GIBBS.md#L29-L49) 固定自洽的 $c$，令
$W_i=q_i^4/4-3c_i q_i^2/2$，势能为 $U_H+h\epsilon\sum_i W_i$。
[插值密度](SlabHeat3D/StaticInterpolation.lean)、[归一化](SlabHeat3D/StaticNormalization.lean)
和[谐端](SlabHeat3D/StaticHarmonic.lean)已验证。$h=0$ 是相同能量根的参考律，
$h=1$ 是原相空间 Gibbs 律。自洽构造沿用 $\nu>0,g\ge0,\epsilon\ge0,3\epsilon<\nu^4$。
裸谐权支配用于各有限板上的可积性，并未给出归一化后随板一致的比较。

[原板单点偶矩](SlabHeat3D/SitePositionMoments.lean#L83) 已按最大偶矩格点作分部，覆盖 $h=1$。
下一步将同一递推接到整个插值区间，保留额外非负对角项 $3(1-h)\epsilon c_i$ 和四次系数 $h\epsilon$，再结合动量正态矩和 Hölder，控制任意子集乘积及其导数。
还需 R7 辅助梯度流的平稳性、收缩、导数逐元比较和协方差积分，接入带权逆刚度行和。
这里的辅助流只用于静态估计。两组协方差的空间指数率必须与次数无关。

## 第 2 步已验证分组消去和两次插值微分，尚缺空间求和

- [矩分拆](SlabHeat3D/MomentPartitions.lean)按出现位置给标签。不同标签可取同一观测量。
  分拆数至多 $r^r$，系数为 $(-1)^{b-1}(b-1)!$，其中 $b$ 是块数。
  [逐块相减](SlabHeat3D/CumulantDifference.lean)用各块大小之和 $r$ 计误差。
- [两组独立替换](SlabHeat3D/IndependentCumulant.lean)将每个子集矩换为两侧限制矩之积，
  证明混合累积量严格为零。其代数依据是[带标记块的分拆](SlabHeat3D/MarkedPartition.lean)、
  [子集乘积](SlabHeat3D/SubsetProduct.lean)和[逆元恒等式](SlabHeat3D/MomentReciprocal.lean)。
- [按距离分组](SlabHeat3D/DiameterSplit.lean)和[累积量界](SlabHeat3D/CumulantClustering.lean)
  适用于任意两个不同标签 $x,y$，可选直径端点，允许直径为零。
  若每个子集矩至多 $B^{|t|}$，相距至少 $L$ 的两组子集乘积协方差至多
  $D e^{-aL}B^{|u|+|v|}$，则
  $$|\kappa_h|\le r^r r!\,r\,D B^r\exp(-a d(x,y)/r).$$
  [static_cumulant_cluster](SlabHeat3D/StaticCumulant.lean) 已将此步应用到真实插值矩，明确保留上述两个假设。
- [闭区间积分微分](SlabHeat3D/ClosedIntervalIntegral.lean)控制差商，
  [未归一化积分](SlabHeat3D/StaticDerivative.lean)和[商的导数](SlabHeat3D/StaticMomentDerivative.lean)
  给出真实协方差。再按[标记插入](SlabHeat3D/CumulantInsertion.lean)和[矩分拆微分](SlabHeat3D/MomentDifferentiation.lean)得到 R7 (58) 的导数式。
  [重标记](SlabHeat3D/CumulantLabels.lean)和 [hartree_cumulant_variations](SlabHeat3D/HartreeVariations.lean)
  在同一路径上证明，对任意非空有限组不随 $h$ 变化的缓增光滑测试 $P$，
  $$\partial_h\kappa_h(P)=-\epsilon\sum_i\kappa_h(P,W_i),\qquad
    \partial_h^2\kappa_h(P)=\epsilon^2\sum_{i,j}\kappa_h(P,W_i,W_j).$$
  Lean 对原函数和显式一阶导数分别给出闭区间内导数，端点为单侧。两个新增标签来自不同副本，$i=j$ 的项完整保留。

还须用第 1 步给出 $B,D,a$ 的真实预算，固定一点后按直径分配指数，
对其余坐标及至多两个新增点求和，把分拆、分量和三维格点费用合并到 $(Cr)^{Cr}$。

## 第 3、4 步仍待形式化

按 [R15 第三节](../ROUND15_SIXTH_WINDOW.md#L57) 消去两个纯槽项，只留每块均跨槽的分拆。
依 [R17 (147)](../ROUND17_RIGHT_SOURCE.md#L28) 和 R20 核对实际使用的谐端配对、消失阶及一阶系数。
对块作绝对行列和估计，换到能量坐标并保留阶乘归一，目标是整块 Gram、一阶系数及除过
$\epsilon^2$ 的余项的算子范数至多 $\exp(C(J+1)^2)$。谐端为单位阵，再以小量条件
对所有低阶一次求块逆，接回投影、生成元分部和两腿求和，最后代入增长阶序列。
这些步骤未完成，①的穿越极限仍待证明。旧的一次位置结果单独保留。
