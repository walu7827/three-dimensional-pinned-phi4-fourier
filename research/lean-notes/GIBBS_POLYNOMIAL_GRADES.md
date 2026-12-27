# 真实 Gibbs 多项式的分次与第一次四次耦合

本文对照[论文附录的二次有效矩阵与增长次数试探](../../papers/three_dimensional_fourier/sections/technical.tex)、[S42 的有效二次矩阵](../rounds/ROUND42_SLOW_RESPONSE.md)及 [S56 式 (1036)–(1037)](../rounds/ROUND56_CROSS.md)。前两节的函数配对和正交投影使用同一块板的相互作用 Gibbs 测度 \(\mu\)。记 \(D=M^2\)，\(\Theta(q,p)=(q,-p)\)，\(K=-nL_0\)，其中 \(L_0\) 的下标指零温差，非线性参数仍是 \(\varepsilon\)。

## 伴随和最高可达次数

[平衡反演与真实生成元](../../lean/SlabHeat3D/PolynomialAdjoint.lean)给出，对真实微观时间 \(t\ge0\)，
\[
  \mathbb E_\mu[a(X_0)f(X_t)]
    =\mathbb E_\mu[(f\circ\Theta)(X_0)(a\circ\Theta)(X_t)].
\]
对光滑温和增长试探，在零时刻取已证右导数，再用 Gibbs 测度的动量反演不变性，得到
\[
  \langle a,Kf\rangle_\mu=\langle (K(a\circ\Theta))\circ\Theta,f\rangle_\mu.
\]
这给出多项式配对需要的伴随作用。未据此断言无界算子的整个闭定义域相等。

令 \(P_d\) 为次数不超过 \(d\)、奇偶性与 \(d\) 相同的多项式空间。例如 \(P_4\) 允许零次、二次和四次项。[次数规则](../../lean/SlabHeat3D/PolynomialLayers.lean)从常数及线性函数的逐因子相乘得到普通坐标多项式。方向导数使上界降低一阶，零次测试的导数为零。[原格点上的计算](../../lean/SlabHeat3D/LatticePolynomial.lean)包含全部自由端与横向周期弹簧。原能量属于 \(P_4\)，位置力属于 \(P_3\)，热浴摩擦和扩散保持原次数上界。原生成元送 \(P_d\) 到 \(P_{d+2}\)；去掉四次势后保持 \(P_d\)。

[有限维性](../../lean/SlabHeat3D/FinitePolynomialSpace.lean)在有限维相空间上证明。取这些函数在真实 \(L^2(\mu)\) 内的像，得到有限维闭子空间，并由此构造[正交投影](../../lean/SlabHeat3D/GibbsPolynomialProjection.lean)。用 \(C_d\) 表示到 \(P_d\) 的投影，\(\Pi_{d+2}\) 表示到 \(P_{d+2}\cap P_d^\perp\) 的投影。在 \(P_{d+2}\) 内有 \(\Pi_{d+2}f=f-C_df\)。[整体变号](../../lean/SlabHeat3D/GibbsDegreeParity.lean)对原 Gibbs 测度保测，因此不同奇偶性的多项式正交。对于精确偶阶 \(2k\)，[真实配对](../../lean/SlabHeat3D/GibbsGradeBand.lean)只能在 \(2k-2,2k,2k+2\) 三阶之间非零（忽略负次数）。降低一侧使用上述伴随。

这直接约束[上轮有限板热记录定理](FINITE_SLAB_RECORD.md)中的**完整**残差。对 \(p\in P_{2k}\)、\(B=\sqrt{n/D}\,\sigma\)，有
\[
  C_{2k+2}(B-Kp)=B-Kp\quad\text{于 } L^2(\mu).
\]
所以在 S56 的有限最小化中，从 \(d_*-2\) 阶出发，最高需要读取 \(d_*\) 阶。若只测试到 \(d_*-2\)，这里没有理由删去余下的可达阶。这个恒等式本身不给出残差范数的跨尺寸小量。

## 第一次上升和返回

将简记 \(S f=\sum_i q_i^3\,\partial_{p_i} f\) 放回原动力学，得到逐相点恒等式 \(Kf=K_{\rm harm}f+n\varepsilon S f\)。\(K_{\rm harm}\) 保留同一弹簧和端面浴，取零非线性仅用于分离微分表达式；\(Kf,K_{\rm harm}f,Sf\) 的投影全部在 \(\mu\) 中计算。由于谐项不提高次数，[第四阶投影](../../lean/SlabHeat3D/QuarticGradeAscent.lean)对每个 \(f\in P_2\) 满足
\[
 \Pi_4 K f=n\varepsilon\,\Pi_4 S f .
\]
若 \(u\) 属于真实 Gibbs 精确第四阶，则[两种方向的配对](../../lean/SlabHeat3D/QuarticGradeReturn.lean)为
\[
 \langle u,K f\rangle_\mu= n\varepsilon\langle u,S f\rangle_\mu,\qquad
 \langle f,K u\rangle_\mu=-n\varepsilon\langle u,S f\rangle_\mu.
\]
负号来自反演对动量导数的作用。与论文 \(\Pi_4 K O_2=-n\varepsilon O_4 R_2\) 对照，在 \(n\varepsilon>0\) 时需将 \(O_4R_2\) 匹配到 \(-\Pi_4 S O_2\)。论文中返回矩阵使用的张量内积和张量伴随，还需给出与真实 Gibbs 配对的定量对应。

[将上升作用于原热源](../../lean/SlabHeat3D/QuarticBoundarySource.lean)后，实际要投影的四次多项式是
\[
 S B=\sqrt{n/D}\left(\sum_{i\in F_L}p_iq_i^3-\sum_{i\in F_R}p_iq_i^3\right).
\]
此式保留未正交化的多项式；第四阶成分是 \(\Pi_4 S B\)。对 \(n>0\)，原热源还满足[精确范数恒等式](../../lean/SlabHeat3D/GibbsBoundaryNorm.lean) \(\|B\|_2^2=n\)。证明将端面导数 \(X_iB=2n h_i\) 代入 \(\langle B,B\rangle=\langle h,XB\rangle\)，再用已证 \(\|h\|^2=1/2\)。因此即使 \(\|K_e^{-1}\|\) 得到尺寸一致的上界，要证明 \(\|K_e^{-1}B\|\) 一致有界，仍须利用热源结构。

## 已形式化的 Hartree 能量坐标与系数

下列固定点、二次升阶实现以及系数范数界已有 [Lean 证明及对应声明](HARTREE_TENSOR_RETURN.md)。按 [S20 的最高齐次项与阶乘内积约定](../rounds/ROUND20_TRUE_ENDPOINT.md)，设 \(H_0=\nu^2 I+g\Delta_{\rm slab}\)，其中 \(\Delta_{\rm slab}\) 是由原弹簧平方和给出的非负矩阵。以下算子范数取格点上的欧氏范数。在 \([0,\nu^{-2}]^{|\Lambda|}\) 上令 \(H(v)=H_0+3\varepsilon\,\mathrm{diag}(v)\)，\(T(v)_i=(H(v)^{-1})_{ii}\)。固定 \(g,\varepsilon\ge0,\nu>0\)，有 \(H(v)\ge\nu^2I\)，因此 \(T\) 保持此立方体。由两个逆矩阵的差公式，
\[
 \|T(v)-T(w)\|_\infty
 \le 3\varepsilon\nu^{-4}\|v-w\|_\infty .
\]
当 \(3\varepsilon<\nu^4\) 时压缩映射定理给出唯一固定点及实际正定矩阵 \(H_*=H(v_*)\)。这一小参数条件用来构造坐标。前述真实 Gibbs 分次对所有 \(\varepsilon\ge0\) 成立。

写 \(y=(H_*^{1/2}q,p)\)、\(a_i=(H_*^{-1/2}e_i,0)\)、\(b_i=(0,e_i)\)。给定对称二次张量 \(C\)，其正交化 \(O_2 C\) 仅从 \(C[y,y]\) 减去常数。于是 \(S O_2C=2\sum_i(a_i\cdot y)^3 C(y,b_i)\)。用归一化的置换平均 \(\mathrm{Sym}\) 和标准实欧氏配对，得
\[
 R_2 C=-2\,\mathrm{Sym}\!\sum_i a_i^{\otimes3}\otimes C(\,\cdot\,,b_i),\qquad
 O_4 R_2 C=-\Pi_4 S O_2 C.
\]
第二式中的 \(O_4\) 是将最高齐次项投影到真实 Gibbs 精确四阶；两个齐次张量的多项式在对角线上取值时，置换平均不改变其值。这里的负号与上文已验证的正 \(n\varepsilon\) 相配。

这个公式还给出尺寸一致的固定阶**系数范数**界。令 \(A e_i=a_i\)，则 \(\|A\|\le\nu^{-1}\)。映射 \(e_i\mapsto e_i^{\otimes3}\) 是等距的，接上 \(A^{\otimes3}\) 后 \(e_i\mapsto a_i^{\otimes3}\) 的范数不超过 \(\nu^{-3}\)。由于 \(b_i\) 正交归一，\(\sum_i\|C(\cdot,b_i)\|^2\le\|C\|_{\rm HS}^2\)。再用置换平均为正交投影，得到 \(\|R_2 C\|_{\rm HS}\le2\nu^{-3}\|C\|_{\rm HS}\)。采用 \(j!\) 加权内积时从二阶到四阶的常数乘上 \(\sqrt{4!/2!}=\sqrt{12}\)。此处未把该系数界提升为真实 Gibbs 范数的一致比较。

[S42 式 (557)](../rounds/ROUND42_SLOW_RESPONSE.md)在乘 \(n\) 的二次块上使用精确逆协方差 \(H=(\mathbb E_\mu qq^\top)^{-1}\)。附录的 \(H_*\) 用于能量坐标和四阶传播。本推导保留二者的区别。无条件互换会把坐标误差乘上 \(n\)。

## 向任意偶高阶的延伸

[真实分阶与有限层恒等式](GRADED_TOWER.md)复用上述投影，证明原生成元的完整三块分解、真实内积下相邻块的反伴随关系和投影后逐腿升阶公式，并构造 R24 (221) 的有限层物理曲线。[能量张量与真实分阶](ENERGY_SLOT_TOWER.md)给出任意阶升阶在阶乘系数范数中的尺寸一致界，并将下降配对差精确写成两阶真实 Gram 偏差。下文的真实范数估计仍有独立义务。

## 尚须验证

[有限板四阶返回](HARTREE_TENSOR_RETURN.md)已按论文定义构造出 \(D_n\)，并给出返回配对在有限时间的显式界。直接对时间积分的界随 \(n\) 线性增长。[后续证明](POSITION_COVARIANCE_RETURN.md)已将完整带号配对控制为一个位置协方差最大元的时间积分，并导出在给定 S4 衰减时的尾部常数。固定次数的真实 Gibbs Gram 比较 (173)、用于识别碰撞的尺寸一致和大时散射估计、有效二次矩阵的逆稳定性、S56 式 (1036) 的弱估计及静态极限仍待形式化。⑥.7 的累计漂移保持开放。
