# 四个中心平方如何产生首轮交叉图

[首轮式 (6)–(7)](../rounds/ROUND1_CROSSING.md) 中，两条二次插入传播链共用一对浴端口。令 \(F\) 为将四个中心平方的联合高斯期望乘进两链、再按原时间域和端口符号积分所得的量。令 \(R\) 保留两种其他双泡及三个四点环。对下述实际有限板协方差构造的共同高斯律，Lean 已证明
\[
 F(u)-R(u)=G_{(7)}(u),\qquad
 {\cal W}F-{\cal W}R={\cal W}G_{(7)} .
\]
[FieldGraph](../../lean/SlabHeat3D/FieldGraph.lean) 中的 field_graph_difference 和 field_middle_difference 给出这两个等式。由[原有序积分界](ORDERED_CROSS.md)可知，在该界的动力学缩放下可以删去这一项。其余五项仍全部留在 \(R\) 中。下文说明这里使用的高斯律、系数来源和与真实轨道之间的待证等式。名称均在 SlabHeat3D 下。

## 有限开板给出一个共同高斯律

取 \(\nu>0,\ g,\epsilon\ge0,\ 3\epsilon<\nu^4\)，浴摩擦为一。令 \(U=K_H^{1/2}\)，\(a_i\) 是实际位置在能量坐标中的读数行，\(P(t)\) 是带两端阻尼的系数传播。对任意有限个 \((t_j,i_j)\) 定义
\[
 K_{jk}=H_{i_j i_k}(t_j-t_k),\qquad
 v_S(u)=\sum_{j\in S} x_jP(t_j-u)a_{i_j}.
\]
[lag_positive](../../lean/SlabHeat3D/LagPositive.lean) 证明此矩阵半正定。具体地，若 \(u\le\min_{j\in S}t_j\)，则
\[
 \sum_{j,k\in S}x_jK_{jk}x_k\ge\|v_S(u)\|_2^2 .
\]
在最早时刻加入对应读数时，左边新增的对角和两个交叉项恰好等于右边的增量，见 [lag_insert](../../lean/SlabHeat3D/LagQuadratic.lean)。再把共同原点向更早处移动，[LagFrame](../../lean/SlabHeat3D/LagFrame.lean) 的半群和耗散界使右边只减不增。这个归纳不要求时刻互异。零时差对角元等于自洽剖面 \(c_i=(K_H^{-1})_{ii}\)。

[LagProcess](../../lean/SlabHeat3D/LagProcess.lean) 以该矩阵构造各有限集合上的中心多元正态分布。限制到子集恰好取协方差子矩阵，因此可以用锁定依赖中的 Kolmogorov 延拓定理构造 lagFieldLaw。该概率律在所有实时间和所有格点的坐标乘积空间上定义。[FieldMoments](../../lean/SlabHeat3D/FieldMoments.lean) 对同一概率律验证均值、二点函数和四个中心平方的可积性与期望。四个标签可以重复。

[DualBalance](../../lean/SlabHeat3D/DualBalance.lean) 对两条系数传播极化耗散等式。[field_bath_covariance](../../lean/SlabHeat3D/BathLagBalance.lean) 对 \(s,t\ge0\) 进一步验证
\[
 \mathbb E[q_i(s)q_j(t)]
 =P(s)a_i\cdot P(t)a_j+
  2\int_0^{\min(s,t)}\sum_{o\in\mathrm{ports}}
       E^{qp}_{i,o}(s-r)E^{qp}_{j,o}(t-r)\,dr .
\]
这里保留全部端口和共同时间。右边给出用原布朗驱动实现该律时必须匹配的初态项和噪声项。

## 重数来自方向导数

[GaussianReadings](../../lean/SlabHeat3D/GaussianReadings.lean) 考虑线性读数 \(X_v\)，每个方向均为中心高斯，允许零方差。记 \(K(a,b)=\mathbb E X_aX_b\)，
\(Z(v)=\exp(K(v,v)/2)\)，\(S_a=X_a^2-K(a,a)\)。由一维高斯矩母函数得到 \(\mathbb E e^{X_v}=Z(v)\)。

[TiltDerivative](../../lean/SlabHeat3D/TiltDerivative.lean) 证明在 \(v+ta\) 上对 \(\mathbb E[f e^{X_{v+ta}}]\) 求导会插入一个 \(X_a\)。对任意固定 \(t\)，邻域内的导数由两端 \(t\pm1\) 的绝对加权量之和控制。高斯指数二阶矩和多项式各阶矩保证可积。对插入后的乘积再用同一论证即可求二阶导数。[SecondDirection](../../lean/SlabHeat3D/SecondDirection.lean) 记录所需的导数和乘积规则。

若 \(P(t)Z(v+ta)=\mathbb E[f e^{X_{v+ta}}]\)，[TiltSquare](../../lean/SlabHeat3D/TiltSquare.lean) 给出
\[
 \mathbb E[S_a f e^{X_v}]
 =Z(v)\left(P''(0)+2K(a,v)P'(0)+K(a,v)^2P(0)\right).
\]
其中 \(K(a,a)\) 项由中心化精确抵消。依次加入四个平方并在零方向取值，[GaussianReadings.four_squares](../../lean/SlabHeat3D/FourSquares.lean) 得到下表。写 \(ab=K(a,b)\)，标签依次为
\(a=(r_1,i),b=(r_2,j),c=(r'_1,i'),d=(r'_2,j')\)。

| 项 | 对四个中心平方期望的贡献 |
|---|---|
| 同轨双泡 | \(4(ab)^2(cd)^2\) |
| 同次序双泡 | \(4(ac)^2(bd)^2\) |
| 交叉双泡 | \(4(ad)^2(bc)^2\) |
| 三个环 | \(16[(ab)(ac)(bd)(cd)+(ab)(bc)(ad)(cd)+(ac)(bc)(ad)(bd)]\) |

当四个读数完全相同时，总和为 \(60c_i^4\)。[物理命题核对](../../lean/PhysicalStatementChecks.lean) 同时检查这个奇异情形、六项的时差方向、端面协方差和中窗差。

## 代回原时间域

[WickTracks](../../lean/SlabHeat3D/WickTracks.lean) 将上表与两条原传播链和左右符号相乘。每条链带 \((3\epsilon)^2\)，面积只除一次，因而交叉项的系数为
\[
 \frac{((3\epsilon)^2)^2}{2M^2}\,4
 =\frac{162\epsilon^4}{M^2}.
\]
[MovingTracks](../../lean/SlabHeat3D/MovingTracks.lean) 在有界时间盒上控制积分，排除两个移动端点各自的零测截面，证明随总时间变化的连续性。[GraphAverage](../../lean/SlabHeat3D/GraphAverage.lean) 用两个原函数表示记录权积分，证明正记录时长上的连续性和中窗可积性。因此在内部时间积分、格点求和及外窗平均后都可合法相减。

[FieldCrossDecay](../../lean/SlabHeat3D/FieldCrossDecay.lean) 取 \(g=1,\ n\le AM,\ n\to\infty,\ \epsilon^2n\to\ell>0\)，最终 \(\epsilon\ge0\)，\(z=\alpha\epsilon^2,\ \alpha>0,\ 0<\delta\le B\)。对 \([z\delta n,zBn]\) 的中窗，任给正误差，最终完整高斯项与保留五项的差小于该误差。此结论没有要求其余五项各自具有极限。按首轮式 (7) 后的说明，这一项已经包含在式 (2) 的路径返回中。代回式 (2) 时不能再加一次。

## 接回原链的进度

本页的证明只用固定时刻期望。随后完成的[指定布朗端口构造](BROWNIAN_FIELD.md)在原 bathLaw 和独立的高斯能量初态上给出了连续位置场，证明其非负时间联合律与这里相同，并将期望移到两个原时间单形的积分之外。

[同浴参考解](REFERENCE_RECORD.md)已核对完整相空间方程和物理初态，并保留真实回返与初态权重。[真实初始动量变分和分部](MOMENTUM_RESPONSE.md)已证明首轮 (5)。[两次插入 (6)](ORDERED_INSERTION.md)已把交叉图接回原中窗。仍需控制真实期望与谐参考之差、其他配对及更深返回。⑥.7 累计漂移保持开放。
