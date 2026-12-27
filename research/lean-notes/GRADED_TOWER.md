# 真实分阶、逐腿升阶与有限层恒等式

[solved_tower_identity](../../lean/SlabHeat3D/TowerIdentity.lean) 给出 [R24 (221)](../rounds/ROUND24_DRESSED.md) 在真实 Gibbs 多项式空间的有限层形式。对任意截断，三角系统有显式积分解，首尾时间配对精确为零，所有层间上升只剩最末一项。第一层向下返回仍在等式中。这里还没有控制截断随尺寸增长时的尾项。

固定 \(n,M>0,\ \nu>0,\ g,\epsilon\ge0\)，两端平衡浴温为 1。全文 \(L\) 是零温差的真实微分生成元。前文某些结果使用 \(K=-nL\)，在下面的分块中取回 \(L\)。记 \(V=(n+1)M^2\)，\(\Theta(q,p)=(q,-p)\)。对复值曲线用[真实时间配对](GENERATOR_PARTS.md)
\[
 \mathcal F(Y)=\frac nV\int_0^B\int
 P_{n(B-r)}\sigma(x)\,Y(r)(\Theta x)\,d\mu(x)\,dr .
\]
这里没有复共轭。全部投影和范数使用同一块板的相互作用 Gibbs 律 \(\mu\)。

## 从实际投影到三个相邻分量

在实 \(L^2(\mu)\) 中，记 \(P_j\) 为次数 \(j,j-2,\ldots\) 的多项式空间，\(C_j\) 为其正交投影。本文 \(C_j\) 只在这一节指投影。论文的谐生成元写作 \(\mathsf C_j\)。对 \(j\ge2\)，精确分阶为 \(Q_j=P_j\cap P_{j-2}^{\perp}\)。Lean 的 gibbsNextGrade 和 gibbsGradeProjection 以 **下一级次数** \(j-2\) 为参数。下面用 \(\Pi_j\) 表示投到 \(Q_j\)。

- [grade_difference](../../lean/SlabHeat3D/GradeCutoffs.lean) 在整个实空间证明 \(\Pi_j=C_j-C_{j-2}\)。[real_trial_orthogonal](../../lean/SlabHeat3D/GradeVectors.lean) 将空间正交与原积分互换。
- 若 \(p\in Q_j,\ j\ge4\)，普通次数只给出 \(Lp\in P_{j+2}\)。对 \(b\in P_{j-4}\)，真实反演伴随给 \(\Theta L\Theta b\in P_{j-2}\)，所以 \(\langle b,Lp\rangle=0\)。[generator_no_deep_return](../../lean/SlabHeat3D/GradeAdjoint.lean) 和 [generator_three_blocks](../../lean/SlabHeat3D/GeneratorBands.lean) 因而得到完整向量等式
  \[
  Lp=\Pi_{j-2}Lp+\Pi_jLp+\Pi_{j+2}Lp.
  \]
  只用有限多项式的正交分解。[real_generator_congr](../../lean/SlabHeat3D/GradeMatrix.lean) 还验证了具有相同真实 \(L^2\) 类的光滑缓增代表给出相同的生成元向量。
- 设 \(Sp=\sum_u q_u^3\partial_{p_u}p\)，其中 \(p_u\) 是动量坐标。谐微分表达式保持次数上界，故最高块为 \(-\epsilon\Pi_{j+2}Sp\)。反演使 \(S\) 变号。对低两次的 \(b\in P_{j-2}\)，[generator_descent_pair](../../lean/SlabHeat3D/GradeAdjoint.lean) 给出 \(\langle b,Lp\rangle=\epsilon\langle Sb,p\rangle\)。若 \(b\in Q_{j-2}\)，[adjacent_blocks_skew](../../lean/SlabHeat3D/GradeMatrix.lean) 得
  \[
    \langle b,\Pi_{j-2}Lp\rangle=-\langle p,\Pi_jLb\rangle.
  \]
  这是实际 Gibbs 内积下的关系。换到非正交系数基还须带上度量矩阵。

## R20 的逐腿操作

[raw_ascent_projection](../../lean/SlabHeat3D/ProjectedAscent.lean) 证明原多项式与其最高真实投影给出相同的上升块。差在 \(P_{j-2}\) 中，经过 \(L\) 后至多在 \(P_j\) 中。证明在真实等价类上用伴随传递差值，允许低次投影包含全部收缩。

对任意实线性泛函 \(\ell_i\) 和有标签的 \(j\) 个槽，令 \(p(x)=\prod_i\ell_i(x)\)。[cubic_insertion_formula](../../lean/SlabHeat3D/CubicInsertion.lean) 直接微分此乘积。[projected_leg_realization](../../lean/SlabHeat3D/ProjectedLegs.lean) 给出真实投影的多项式代表及
\[
 \Pi_{j+2}L\Pi_j p
 =-\epsilon\,\Pi_{j+2}
   \left(\sum_i\sum_u q_u^3\,\ell_i(0,e_u)
                   \prod_{r\ne i}\ell_r(x)\right),\qquad j\ge2 .
\]
槽允许携带相同的线性泛函，每个标签仍贡献一次。右侧是在同一个相点求值的多项式。这落实了 [R20 §2](../rounds/ROUND20_TRUE_ENDPOINT.md) 逐腿升阶的符号和重数。[能量张量证明](ENERGY_SLOT_TOWER.md)已补上对称系数实现、阶乘归一和尺寸一致的升阶系数界。真实 Gram 比较仍开放。

## 时间端点与三角系统的构造

取 \(B\ge0\)，从 \(j_0=2k+4\) 开始，每层增二。用 \(Z_i\) 表示已经放入真实空间的曲线。以 \(L^-Z_i,L^0Z_i,L^+Z_i\) 分别表示下降、同阶、上升。有限复系数组合按复线性延拓。

1. [grade_terminal](../../lean/SlabHeat3D/GradeTerminal.lean) 通过反演与零时刻正向配对，把末端积分还原为真实内积。原源 \(\sigma\) 本身在 \(P_2\) 内，高阶与之精确正交。[layer_terminal](../../lean/SlabHeat3D/GradeCurve.lean) 将零值传给复曲线。另一端由各系数初值为零消去。[layer_balance](../../lean/SlabHeat3D/LayerBalance.lean) 应用含两端整体 \(n\) 的 (212)，得到
   \[
   \mathcal F(Z_i')=n\big(\mathcal F(L^-Z_i)+\mathcal F(L^0Z_i)+\mathcal F(L^+Z_i)\big).
   \]
2. [grade_frame_exists](../../lean/SlabHeat3D/GradeFrame.lean) 从有限维真实分阶选取完整实基，并为每个基向量取实际多项式代表。记复系数到真实空间的合成为 \(J_i\)。[frame_ascent_exact](../../lean/SlabHeat3D/FrameAscent.lean) 将每个基向量的真实上升块在下一基中展开，得到系数矩阵 \(U_i\)，满足 \(J_{i+1}U_i=L^+J_i\)。基和坐标由存在性及选择给出，未承诺数值计算的条件数。
3. 给定各层有限维实线性算子 \(D_i\)（可作用在复坐标上）及连续的首层系数驱动 \(f:\mathbb R\to E_0\)。[triangular_derivative](../../lean/SlabHeat3D/TriangularDrive.lean) 和 [tower_step](../../lean/SlabHeat3D/GradeTower.lean) 使用矩阵指数积分逐层构造
   \[
   h_0=f,\quad h_{i+1}=nU_i c_i,\qquad
   c_i(r)=\int_0^r e^{(r-t)D_i}h_i(t)\,dt,\qquad Z_i=J_i c_i .
   \]
   已证明各层初值为零，导数为 \(D_i c_i+h_i\)。算第 \(m\) 层只用有限个前驱。无需预先提供方程解、生成元分块等式或端点消失假设。

## 代回 (221)

记 \(a_i=J_iD_i c_i\)，\(R Z_i=-\Pi_{j_i+2}S Z_i\)，故 \(L^+Z_i=\epsilon R Z_i\)，包括 \(\epsilon=0\)。[SlabRead](../../lean/SlabHeat3D/SlabRead.lean) 处理积分线性，[LayerSum](../../lean/SlabHeat3D/LayerSum.lean) 处理相邻抵消。[finite_layer_identity](../../lean/SlabHeat3D/FiniteLayerIdentity.lean) 也允许直接使用仅在开区间满足方程的可微曲线。对上面构造的解，任意 \(m\ge0\) 均有
\[
\begin{aligned}
 0={}&\mathcal F(J_0 f)-n\mathcal F(L^-Z_0)\\
 &+\sum_{i<m}\mathcal F(a_i-nL^0 Z_i-nL^- Z_{i+1})\\
 &+\mathcal F(a_m-nL^0 Z_m)-n\epsilon\,\mathcal F(R Z_m).
\end{aligned}
\]
末层独立列出，故 \(m=0\) 时没有内部和，也保留两个外向分量。[独立命题核对](../../lean/PhysicalStatementChecks.lean) 在最终式中展开体积、真实转移、动量反演和时钟。

[实际输入与传播](ENERGY_SLOT_TOWER.md)已接入 [(221) 有限层恒等式](../../lean/SlabHeat3D/Tower214Physical.lean#L24)。[(220) 首式与相邻下降项](GENERATOR_PARTS.md#r24-真实下降配对)已在这里的真实下降投影上得到。[(220) 第二式的开板配对](GENERATOR_PARTS.md#r24-同阶展开与开板配对)也已接入真实同阶投影。由此已证[(220) 完整第二式](../../lean/SlabHeat3D/Same220Second.lean#L21)。[(220) 逐时能量两式](GENERATOR_PARTS.md#r24-逐时能量与返回正号)也已对实际层及其导数验证。[(221) 增长末层与截断](ENERGY_SLOT_TOWER.md#r24-增长末层与截断)已证。[(222) 共同子列与上极限](ENERGY_SLOT_TOWER.md#r24-共同子列与上极限)已证。[(223) 相邻层能量传递](ENERGY_SLOT_TOWER.md#r24-相邻层能量传递)已证。[(224)–(225) 加权能量与相邻层递推](ENERGY_SLOT_TOWER.md#r24-加权能量与相邻层递推)已证。[(226) 与原式的源配对 (211)](ENERGY_SLOT_TOWER.md#r24-撤去截层与恢复源配对)已证。下一步按 §8 作频率积分，代回 (210) 以证明 (227)。⑥.7 累计漂移保持开放。
