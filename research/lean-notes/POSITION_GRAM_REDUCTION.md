# 真实 Gram 估计等价于原位置律下的最小平方误差界

对应 [R20 (173)–(176)](../rounds/ROUND20_TRUE_ENDPOINT.md) 和 [R24 (221)](../rounds/ROUND24_DRESSED.md) 的下降项。沿用[真实分阶坐标](SLOT_GRAM_RETURN.md)。本页的等价定理、计数和核估计已经在 Lean 中证明。[一次位置界](LINEAR_POSITION_GRAM.md)已经证明。本页记录历史归约。当前按 [R21 第二节](GROWING_CUMULANTS.md) 直接处理整块 Gram。

## 在原模型上只剩哪两个静态不等式

记 \(V=(n+1)M^2\)，\(y=(Uq,p)\)，\(A=U^{-1}\)。用 \(\mu_q\) 表示[原板的位置边缘律](../../lean/SlabHeat3D/GibbsProduct.lean)，密度正比于真实的 \(e^{-\mathrm{potential}(q)}\)，包含全部耦合、钉扎和四次势。对次数 \(j\ge1\) 的实对称有序数组，设
\[
 m_j(a,b)=\frac{j!}{V}\sum_t a_t b_t,\qquad s_j(a)^2=m_j(a,a).
\]
\(O_j\) 为真实 Gibbs 分阶，\(O_1\) 直接取线性多项式。下面两条等价定理同时覆盖从一次到任意固定最高次 \(J\)，Lean 索引 \(k=j-1\)。旧的 slotObservable 和 SlotGramBound 仍用 \(j-2\)。

令 \(D_j\) 为对所有无序腿对求和的同点位置算子，一次时取零。对 \(\kappa=0\) 或 \(3\epsilon\)，给定 \(\eta\ge0\)。以下两项等价，使用**同一个** \(\eta\)。

1. 对各阶任意实对称 \(a,b\)，包括混合位置和动量，
   \[
   \left|\langle O_ja,O_jb\rangle_\mu/V-m_j(a,b)+\kappa m_j(a,D_jb)\right|
      \le \eta\,s_j(a)s_j(b).
   \]
2. 对各阶仅含位置标签的实对称 \(a\)，令
   \(P_a(q)=a:(Uq,0)^{\otimes j}\)，
   \(T=s_j(a)^2-\kappa m_j(a,D_ja)\)。
   令 \(r=P_a-\ell\)，其中 \(\ell\) 遍历次数 \(j-2,j-4,\ldots\) 的全部位置多项式之和，一次时只允许 \(\ell=0\)。需要
   \[
   \begin{aligned}
   &\text{每个 }r\text{ 都满足}\quad
      V^{-1}\int r^2\,d\mu_q\ge T-\eta s_j(a)^2,\\
   &\text{至少有一个 }r\text{ 满足}\quad
      V^{-1}\int r^2\,d\mu_q\le T+\eta s_j(a)^2 .
   \end{aligned}
   \]

第一种取值见 [full_gram_iff_trials](../../lean/SlabHeat3D/TrialGramResidual.lean)，对应 (173) 的投影 Gram 部分，目标 \(\eta=C_J\epsilon\)。第二种取值见 [full_expansion_iff_trials](../../lean/SlabHeat3D/PositionTrialBounds.lean)，对应 (174)，目标 \(\eta=C_J\epsilon^2\)。一次也在验收范围内，因为二阶的一个动量切片正好留下线性二点矩。只要求单独最高阶时，本页给出的整组位置条件仍然充分。定理没有把 (173) 中生成式与投影多项式之差一并证明。

## 为什么位置试探足够

[位置限制](../../lean/SlabHeat3D/PositionRestriction.lean)沿 \((q,tp)\) 求导。[真实位置代表](../../lean/SlabHeat3D/PositionNormal.lean)利用动量精确降阶证明纯位置输入投影后的所有动量导数为零。二阶的低次修正为常数，单独处理。于是投影代表只依赖 \(q\)，在 \(p=0\) 限制后仍保留指定最高项。

[位置律配对](../../lean/SlabHeat3D/PositionLawGram.lean)证明同奇偶低次正交方程有唯一解 \(f\)，并把投影内积逐字换成原位置积分。对任意试探，
\[
 \int r^2\,d\mu_q=\int f^2\,d\mu_q+\int(r-f)^2\,d\mu_q .
\]
[最小值定理](../../lean/SlabHeat3D/PositionMinimum.lean)给出实际达到的最小值。两条试探不等式恰好控制该最小值。[实极化](../../lean/SlabHeat3D/SlotPolarization.lean)用 \(s_j(b)a\pm s_j(a)b\) 恢复任意两个纯位置输入的配对，单独处理零数组。[对角等价](../../lean/SlabHeat3D/PositionDiagonal.lean)与[位置律等价](../../lean/SlabHeat3D/PositionLawExpansion.lean)保留体积、阶乘和修正符号。

## 为什么混合腿没有额外常数

[系数列](../../lean/SlabHeat3D/GramColumns.lean)使用
\[
 (F_j b)_t=\frac{\langle O_j e_t,O_jb\rangle_\mu}{j!}-b_t .
\]
单列 \(e_t\) 可不对称。[取值展开](../../lean/SlabHeat3D/GradeValue.lean)保证 \(m_j(a,F_jb)\) 等于真实归一误差，\(F_j\) 在对称输入上保持对称且自伴。记 \(B_i\) 为固定首腿为动量 \(p_i\) 的切片。[动量分部](../../lean/SlabHeat3D/GramSlices.lean)给出 \(B_iF_j=F_{j-1}B_i\)，一次输出在动量标签上为零。二降一时直接保留真实线性二点矩。

令 \(P\) 截取纯位置列。以上性质推出 \(PF_j=F_jP\)，因为纯位置输入所有动量切片为零，再用自伴交换两侧。[分块证明](../../lean/SlabHeat3D/MomentumBlocks.lean)也适用于 \(F_j+3\epsilon D_j\)。[原 Gram 推论](../../lean/SlabHeat3D/PositionGram.lean)包括纯位置与其补空间之间真实配对为零。

对列 \(t\)，记 \(m(t)\) 为其中动量腿的数量。任取非负权 \(w\)，令 \(S_w(a)=\sum_t w(m(t))a_t^2\)。[逐腿计数](../../lean/SlabHeat3D/CountedSquares.lean)证明
\[
 S_w(a)=w(0)\|Pa\|_{\rm HS}^2+j\sum_i S_{\tilde w}(B_i a),
 \qquad \tilde w(m)=\frac{w(m+1)}{m+1}.
\]
分母恰好消去同一列可选的动量腿数，重复格点仍逐腿计数。[加权归纳](../../lean/SlabHeat3D/SectorBound.lean)在左右两侧用同一恒等式，得到 \(S_w(F_ja)\le\eta^2 S_w(a)\)。权可以是单个动量腿数的指示函数。取 \(w=1\)，再用[阶乘度量比较](../../lean/SlabHeat3D/SectorMetric.lean)即可恢复整阶配对。没有额外的次数、格点数或板面积因子。

## 一阶修正的系数和实际大小

[两腿核](../../lean/SlabHeat3D/PairLegKernel.lean)在指定两腿上用同一格点 \(i\) 的位置行 \(a_i=(A_{i,\cdot},0)\) 作秩一算子，其他标签逐一相等。对有序不同腿求和再除以二。若首腿是动量，所有触及它的项为零，余项保留首标签。[切片恒等式](../../lean/SlabHeat3D/PairLegSlice.lean)和[算子作用](../../lean/SlabHeat3D/PairAction.lean)由此证明 \(D_j\) 也满足上述递推。故[修正后的误差](../../lean/SlabHeat3D/CorrectedGram.lean)可以完全沿用同一归约。

令 \(R_i(a;t)=\sum_{u,v}a_i(u)a_i(v)a_{uvt}\)，其中最后的 \(a_{uvt}\) 是输入数组。由[置换计数](../../lean/SlabHeat3D/PairLegOrbit.lean)、[固定两腿核](../../lean/SlabHeat3D/HeadPairKernel.lean)和[矩阵元](../../lean/SlabHeat3D/PairActionForm.lean)，
\[
 m_j(a,D_jb)=\frac{j!}{V}\binom j2\sum_{t,i}R_i(a;t)R_i(b;t).
\]
因此修正的预测符号为负，误差式左边加 \(3\epsilon D_j\)。这里验证了给定一阶项的算子形式、重数与符号约定。真实静态展开中系数 \(-3\) 和二阶余量仍需由原位置律证明。

在 Hartree 条件 \(3\epsilon<\nu^4\) 下，[读取平方界](../../lean/SlabHeat3D/PairReadBound.lean)与[配对界](../../lean/SlabHeat3D/PairMetricBound.lean)给出
\[
 0\le m_j(a,D_ja),\qquad
 |m_j(a,D_jb)|\le \binom j2\nu^{-4}s_j(a)s_j(b).
\]
\(j\ge3\) 时读取平方和恰为原 sameSiteSq。所有余腿和格点都参与求和。

## 代回生成元

[真实展开估计](../../lean/SlabHeat3D/PhysicalGramExpansion.lean)给出从 (174) 的误差 \(\eta\) 到 (173) 投影 Gram 误差 \(\eta+3\epsilon\binom j2\nu^{-4}\) 的精确预算。[下降与残差](../../lean/SlabHeat3D/PositionResidual.lean)和[位置试探版本](../../lean/SlabHeat3D/TrialGramResidual.lean)将两种输入分别代入 (176)。取低阶 \(j\ge2\)，上阶 \(j+2\)，位置试探须覆盖一次至 \(j+2\) 次。只估计下降时，零修正的 \(C\epsilon\) 界和 \(C\epsilon\le1/2\) 已足够。若给定一阶修正和 \(C\epsilon^2\) 误差，则低阶的小量条件改用上面的实际预算。

原文仍须在指定尺寸序列上证明整块比较，并处理同阶误差 \(\Pi_{j+2}LO_{j+2}b-O_{j+2}c\)。未据此完成 (175)、完整 (176)、复系数接合、增长阶尾或穿越极限。⑥.7 保持开放。

## 已消去的一次位置前提

[原板一次位置界](LINEAR_POSITION_GRAM.md)已用真实分部和自洽吸收给出二阶误差。任意总次数中，输入至多含一个位置标签的两条 Gram 界也已直接证明。此特例不改变 R21 对所有阶统一求界的任务。
