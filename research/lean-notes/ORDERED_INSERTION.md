# 从真实切向方程到净热中窗中的交叉项

[首轮式 (5)–(7)](../rounds/ROUND1_CROSSING.md) 与[第四轮式 (27)](../rounds/ROUND4_REFLECTED_PROPAGATION.md) 现在接到同一个物理读数。记
\[
 V_T=\frac{\partial_\Delta\mathbb E_\Delta Q_T|_0}{M^2T},
 \qquad W_T k=\int_0^T(1-s/T)k(s)\,ds .
\]
在下面明列的余项 \(K\) 下，原响应满足
\[
 V_T-(1/2-W_T K)=-W_T G_{(7)} .
\]
因此对正中窗作 \(y e^{-y}\) 加权平均，\(T=y/z\)，右边恰是已估计交叉图的负值。这个符号来自净热响应中的减号。其余项仍需合起来与预定动力学读数比较。

## 一条真实轨道上的迭代

固定有限板，\(M>0,\ \nu>0,\ g,\epsilon\ge0,\ 3\epsilon<\nu^4\)。采用自洽 \(c_i=(K_H^{-1})_{ii}\)。净热等式取 \(n>0\)。固定初态和两端噪声，写 \(Y=(Y^q,Y^p)\) 为对初始动量 \(p_b(0)\) 的导数，\(J_{db}=Y^p_d\)。端口下标在格点读数中取对应端面格点。记
\[
 a_i(r)=-3\epsilon(q_i(r)^2-c_i),\qquad
 (\mathcal L_L f)_d(s)=\sum_i\int_0^s L_{di}(s-r)a_i(r) f_i(r)\,dr .
\]
取 \(P=\mathcal L_{R^{pp}},\ Q=\mathcal L_{R^{qp}},\ v_i(r)=R^{qp}_{ib}(r)\)。这里 \(Q\) 只表示传播积分，净热始终带时长下标。

[切向力](../../lean/SlabHeat3D/TangentForce.lean)直接对原四次漂移求导。初态求导固定加性浴驱动，[变分传播](../../lean/SlabHeat3D/TangentDuhamel.lean)在能量坐标解带源线性方程，位置输入满足 \(Y^q=v+QY^q\)。[积分迭代](../../lean/SlabHeat3D/LegIteration.lean)与 [momentum_iteration](../../lean/SlabHeat3D/TangentIteration.lean) 给出
\[
 J_{db}=R^{pp}_{db}+(Pv)_d+\underbrace{(PQv)_d}_{D_{db}}+(PQQY^q)_d.
\]
最后一项含真实 \(Y^q\)，逐样本恒等，不要求级数收敛。

[时间域](../../lean/SlabHeat3D/InsertionDomain.lean)把嵌套积分写成开放单形，端点和对角线零测，两套时间独立积分。[ordered_insertion](../../lean/SlabHeat3D/InsertionChain.lean) 得到
\[
 D_{db}(s)=(3\epsilon)^2\sum_{i,j}\int_{0<r<t<s}
 R^{pp}_{dj}(s-t)R^{qp}_{ji}(t-r)R^{qp}_{ib}(r)
 (q_i(r)^2-c_i)(q_j(t)^2-c_j)\,dr\,dt .
\]
[square_graph](../../lean/SlabHeat3D/InsertionSquare.lean)把 \(D^2\) 代回两端带号和，系数为 \((3\epsilon)^4/(2M^2)\)。两条链共用同一对端口、同一个样本。此处四个中心平方的联合矩保留真实律，中心取 Hartree 的 \(c_i\)。

## 期望、初态和保留项

[能量界](../../lean/SlabHeat3D/ActualFourBound.lean)用有限窗上 \(\sqrt H\) 的可积指数控制四因子乘积。[联合可测性和连续性](../../lean/SlabHeat3D/ActualFourLaw.lean)及[乘积可积性](../../lean/SlabHeat3D/ActualGraph.lean)允许在固定终点把真实期望移入两条单形。没有用跨体积的指数常数。

令 \(A\) 为该平方图的真实期望，\(R\) 为[同浴参考图](REFERENCE_RECORD.md)的期望，\(F_X,F_H\) 是在共同初态坐标和同一噪声上分别求值的两个图。参考律上的初态权重 \(\rho=d\mu/d\mu_H\) 含完整配分函数比。[graph_preparation_split](../../lean/SlabHeat3D/GraphPreparation.lean) 证明两项分别可积，且
\[
 A-R=\mathbb E_H[\rho(F_X-F_H)]+\mathbb E_H[(\rho-1)F_H].
\]
这里用到固定板上 \(\rho\) 的上界。没有令初态差为零，也没有得到随体积一致的小量。

写 \(L=R^{pp}+Pv+PQQY^q\)，\(Z_{db}=\partial_{p_b(0)}^2p_d(s)\)，\(\eta\) 为两端符号。[full_path_split 和 other_path_integral](../../lean/SlabHeat3D/FullIteration.lean) 保留
\[
 O(s)=\frac1{2M^2}\sum_{b,d}\eta_b\eta_d
   [L_{db}^2+2L_{db}D_{db}+p_d(s)Z_{db}].
\]
证明了这个组合可积，方法是从[式 (5)](MOMENTUM_RESPONSE.md)的可积样本读数减去已证可积的平方图。此步没有逐单项交换深层积分。

[高斯配对](GAUSSIAN_CROSS.md)给出 \(R=G_5+G_{(7)}\)，其中 \(G_5\) 保留另外两种双泡及三个四点环。[physical_graph_split](../../lean/SlabHeat3D/GraphPreparation.lean) 和 [heat_cross_record](../../lean/SlabHeat3D/RetainedWindow.lean) 使用
\[
 K=\mathbb E_\mu O+(A-R)+G_5,\qquad
 \frac{\langle\sigma,P_s\sigma\rangle_\mu}{M^2}=K(s)+G_{(7)}(s).
\]
Lean 为积分方便把 \(K\) 偶延拓，原读数只取非负时间。连续性由真实相关和参考图之差给出。没有将真实律作高斯分解，也没有把 (7) 再加进首轮 (2)。

## 原中窗中的结论

[heat_middle_split、heat_middle_cross 和 heat_cross_vanishes](../../lean/SlabHeat3D/CrossExtraction.lean) 分别验证两侧外窗可积、精确差和误差趋零。后者取 \(g=1,\ n\to\infty,\ n\le AM\) 最终成立，\(\epsilon\ge0\) 最终成立，\(\epsilon^2n\to\ell>0\)。这里的 \(A\) 是固定尺寸常数。取固定 \(\alpha>0,\ 0<\delta\le B,\ z=\alpha\epsilon^2,\ a=z\delta n,\ b=zBn\)。则
\[
 \int_a^b ye^{-y}V_{y/z}\,dy-
 \int_a^b ye^{-y}(1/2-W_{y/z}K)\,dy
 =-\int_a^b ye^{-y}W_{y/z}G_{(7)}\,dy\ \longrightarrow\ 0 .
\]
[物理命题核对](../../lean/PhysicalStatementChecks.lean)展开原热记录、导数、端口、传播顺序、面积和窗权。消失只调用[有序交叉图估计](ORDERED_CROSS.md)。尚未识别 \(K\) 的带号中窗极限。首轮 (12)、固定板直流及至⑥.6 的其余依赖还要分别验证。⑥.7 累计漂移保持开放。
