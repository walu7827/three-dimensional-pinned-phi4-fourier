# 真实 Gram 估计等价于原位置律下的最小平方误差界

对应 [R20 (173)–(176)](../ROUND20_TRUE_ENDPOINT.md) 和 [R24 (221)](../ROUND24_DRESSED.md) 的下降项。沿用[真实分阶坐标](SLOT_GRAM_RETURN.md)。本页的等价定理、计数和核估计已经在 Lean 中证明。等价式两端所要求的尺寸一致小误差仍待证明。

## 在原模型上只剩哪两个静态不等式

记 \(V=(n+1)M^2\)，\(y=(Uq,p)\)，\(A=U^{-1}\)。用 \(\mu_q\) 表示[原板的位置边缘律](SlabHeat3D/GibbsProduct.lean)，密度正比于真实的 \(e^{-\mathrm{potential}(q)}\)，包含全部耦合、钉扎和四次势。对次数 \(j\ge1\) 的实对称有序数组，设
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

第一种取值见 [full_gram_iff_trials](SlabHeat3D/TrialGramResidual.lean)，对应 (173) 的投影 Gram 部分，目标 \(\eta=C_J\epsilon\)。第二种取值见 [full_expansion_iff_trials](SlabHeat3D/PositionTrialBounds.lean)，对应 (174)，目标 \(\eta=C_J\epsilon^2\)。一次也在验收范围内，因为二阶的一个动量切片正好留下线性二点矩。只要求单独最高阶时，本页给出的整组位置条件仍然充分。定理没有把 (173) 中生成式与投影多项式之差一并证明。

## 为什么位置试探足够

[位置限制](SlabHeat3D/PositionRestriction.lean)沿 \((q,tp)\) 求导。[真实位置代表](SlabHeat3D/PositionNormal.lean)利用动量精确降阶证明纯位置输入投影后的所有动量导数为零。二阶的低次修正为常数，单独处理。于是投影代表只依赖 \(q\)，在 \(p=0\) 限制后仍保留指定最高项。

[位置律配对](SlabHeat3D/PositionLawGram.lean)证明同奇偶低次正交方程有唯一解 \(f\)，并把投影内积逐字换成原位置积分。对任意试探，
\[
 \int r^2\,d\mu_q=\int f^2\,d\mu_q+\int(r-f)^2\,d\mu_q .
\]
[最小值定理](SlabHeat3D/PositionMinimum.lean)给出实际达到的最小值。两条试探不等式恰好控制该最小值。[实极化](SlabHeat3D/SlotPolarization.lean)用 \(s_j(b)a\pm s_j(a)b\) 恢复任意两个纯位置输入的配对，单独处理零数组。[对角等价](SlabHeat3D/PositionDiagonal.lean)与[位置律等价](SlabHeat3D/PositionLawExpansion.lean)保留体积、阶乘和修正符号。

## 为什么混合腿没有额外常数

[系数列](SlabHeat3D/GramColumns.lean)使用
\[
 (F_j b)_t=\frac{\langle O_j e_t,O_jb\rangle_\mu}{j!}-b_t .
\]
单列 \(e_t\) 可不对称。[取值展开](SlabHeat3D/GradeValue.lean)保证 \(m_j(a,F_jb)\) 等于真实归一误差，\(F_j\) 在对称输入上保持对称且自伴。记 \(B_i\) 为固定首腿为动量 \(p_i\) 的切片。[动量分部](SlabHeat3D/GramSlices.lean)给出 \(B_iF_j=F_{j-1}B_i\)，一次输出在动量标签上为零。二降一时直接保留真实线性二点矩。

令 \(P\) 截取纯位置列。以上性质推出 \(PF_j=F_jP\)，因为纯位置输入所有动量切片为零，再用自伴交换两侧。[分块证明](SlabHeat3D/MomentumBlocks.lean)也适用于 \(F_j+3\epsilon D_j\)。[原 Gram 推论](SlabHeat3D/PositionGram.lean)包括纯位置与其补空间之间真实配对为零。

对列 \(t\)，记 \(m(t)\) 为其中动量腿的数量。任取非负权 \(w\)，令 \(S_w(a)=\sum_t w(m(t))a_t^2\)。[逐腿计数](SlabHeat3D/CountedSquares.lean)证明
\[
 S_w(a)=w(0)\|Pa\|_{\rm HS}^2+j\sum_i S_{\tilde w}(B_i a),
 \qquad \tilde w(m)=\frac{w(m+1)}{m+1}.
\]
分母恰好消去同一列可选的动量腿数，重复格点仍逐腿计数。[加权归纳](SlabHeat3D/SectorBound.lean)在左右两侧用同一恒等式，得到 \(S_w(F_ja)\le\eta^2 S_w(a)\)。权可以是单个动量腿数的指示函数。取 \(w=1\)，再用[阶乘度量比较](SlabHeat3D/SectorMetric.lean)即可恢复整阶配对。没有额外的次数、格点数或板面积因子。

## 一阶修正的系数和实际大小

[两腿核](SlabHeat3D/PairLegKernel.lean)在指定两腿上用同一格点 \(i\) 的位置行 \(a_i=(A_{i,\cdot},0)\) 作秩一算子，其他标签逐一相等。对有序不同腿求和再除以二。若首腿是动量，所有触及它的项为零，余项保留首标签。[切片恒等式](SlabHeat3D/PairLegSlice.lean)和[算子作用](SlabHeat3D/PairAction.lean)由此证明 \(D_j\) 也满足上述递推。故[修正后的误差](SlabHeat3D/CorrectedGram.lean)可以完全沿用同一归约。

令 \(R_i(a;t)=\sum_{u,v}a_i(u)a_i(v)a_{uvt}\)，其中最后的 \(a_{uvt}\) 是输入数组。由[置换计数](SlabHeat3D/PairLegOrbit.lean)、[固定两腿核](SlabHeat3D/HeadPairKernel.lean)和[矩阵元](SlabHeat3D/PairActionForm.lean)，
\[
 m_j(a,D_jb)=\frac{j!}{V}\binom j2\sum_{t,i}R_i(a;t)R_i(b;t).
\]
因此修正的预测符号为负，误差式左边加 \(3\epsilon D_j\)。这里验证了给定一阶项的算子形式、重数与符号约定。真实静态展开中系数 \(-3\) 和二阶余量仍需由原位置律证明。

在 Hartree 条件 \(3\epsilon<\nu^4\) 下，[读取平方界](SlabHeat3D/PairReadBound.lean)与[配对界](SlabHeat3D/PairMetricBound.lean)给出
\[
 0\le m_j(a,D_ja),\qquad
 |m_j(a,D_jb)|\le \binom j2\nu^{-4}s_j(a)s_j(b).
\]
\(j\ge3\) 时读取平方和恰为原 sameSiteSq。所有余腿和格点都参与求和。

## 代回生成元

[真实展开估计](SlabHeat3D/PhysicalGramExpansion.lean)给出从 (174) 的误差 \(\eta\) 到 (173) 投影 Gram 误差 \(\eta+3\epsilon\binom j2\nu^{-4}\) 的精确预算。[下降与残差](SlabHeat3D/PositionResidual.lean)和[位置试探版本](SlabHeat3D/TrialGramResidual.lean)将两种输入分别代入 (176)。取低阶 \(j\ge2\)，上阶 \(j+2\)，位置试探须覆盖一次至 \(j+2\) 次。只估计下降时，零修正的 \(C\epsilon\) 界和 \(C\epsilon\le1/2\) 已足够。若给定一阶修正和 \(C\epsilon^2\) 误差，则低阶的小量条件改用上面的实际预算。

仍须在指定尺寸序列上证明位置试探的上下界，并处理同阶误差 \(\Pi_{j+2}LO_{j+2}b-O_{j+2}c\)。未据此完成 (175)、完整 (176)、复系数接合、增长阶尾或穿越极限。⑥.7 保持开放。

## 下一步的一次位置界推导草稿，尚未在 Lean 验证

一次没有低次修正，也没有两腿项。这里给出一个直接针对原位置律的候选证明，供下一轮逐式核查。以下 \(K=\nu^2 I+g\nabla^*\nabla\) 用原板的全部边，\(H=K+3\epsilon\,\mathrm{diag}(c)\)，\(U=H^{1/2}\)，\(C=\mathbb E qq^T\)。[Hartree 自洽](SlabHeat3D/HartreeFixedPoint.lean)给出 \(c_i=(H^{-1})_{ii}\le\nu^{-2}\)。

**奇次矩的行列和。** 在[原边图的符号和](SlabHeat3D/ReplicaSlab.lean)中取中点零及参数 \((\nu/\sqrt2,g/2,\epsilon/2)\)，所得势恰好是原位置势。固定各点绝对值，符号和给出两点符号乘积的非负加权和。因此任意非负、只依赖绝对值的因子乘 \(q_iq_j\) 后积分仍非负，只用到可积多项式。[原有积分换元](SlabHeat3D/ReplicaIntegration.lean)可用于实现这一步。特别地，
\[
 0\le 2\mathbb E q_i^3q_j^3\le
 \mathbb E q_i^5q_j+\mathbb E q_i q_j^5 .
\]
右边减左边的被积函数为 \(q_i q_j(q_i^2-q_j^2)^2\)。不可直接对带号的逐点值使用这个不等式。

对 \(m=1,3,5\)，记 \(B_{ij}=\mathbb E q_i^m q_j\)。用[真实分部](SlabHeat3D/GibbsGreen.lean)沿位置 \(j\) 得
\[
 (BK)_{ij}+\epsilon\mathbb E q_i^m q_j^3
 =m\,\mathbf1_{i=j}\mathbb E q_i^{m-1}.
\]
非线性项非负。对 \(j\) 求和，用 \(K\mathbf1=\nu^2\mathbf1\) 得行和上界。对 \(i\) 求和，在列和向量的最大点用离散最大原理，得相同列和上界。由[单点偶矩](SlabHeat3D/SitePositionMoments.lean)，三组上界依次为 \(\nu^{-2},3\nu^{-4},15\nu^{-6}\)。因此 \(w_i=q_i^3-3c_i q_i\) 的矩阵 \(W=\mathbb E ww^T\) 的绝对行和至多 \((15+18+9)\nu^{-6}\)。对称性给出同样的算子范数界。

**消去一阶项。** 势梯度 \(s=Hq+\epsilon w\) 满足
\(\mathbb E sq^T=I\) 及
\(\mathbb E ss^T=H+3\epsilon\,\mathrm{diag}(C_{ii}-c_i)\)，两式均由真实分部得到。展开第二式并用第一式消去混合项，
\[
 HCH-H=3\epsilon\,\mathrm{diag}(c_i-C_{ii})+\epsilon^2 W .
\]
令 \(b=\max_i|C_{ii}-c_i|\)。两侧乘 \(H^{-1}\) 并取对角，得
\(b\le\nu^{-4}(3\epsilon b+42\epsilon^2\nu^{-6})\)。
在 \(3\epsilon/\nu^4<1\) 下吸收，并改为两侧乘 \(U^{-1}\)，得到候选界
\[
 \|UCU-I\|_{\rm op}\le
 \frac{42\,\epsilon^2}{\nu^8(1-3\epsilon/\nu^4)} .
\]
例如 \(3\epsilon/\nu^4\le1/2\) 时可取 \(84/\nu^8\) 作为一次位置误差的二阶常数。这个简化只用于展示小耦合量级。需把符号平均、行列求和、矩阵消去和一次数组归一化逐项接入 Lean。本段没有计入已验证声明，也没有给出更高次的位置界。
