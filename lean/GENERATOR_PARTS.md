# 穿越时钟上的真实生成元与两个端点

[R24 (212)](../ROUND24_DRESSED.md) 的分部公式已对下面的可微测试证明，采用 [R101 §5](../ROUND101_SLOW_DRIFT.md) 订正的整体因子 \(n\)。这给出 (213) 第一式所需的真实生成元消失。把 \(L\) 换成分阶算子 \(\mathsf C_j\) 还有独立费用。

固定 \(n,M>0,\ \nu>0,\ g,\epsilon\ge0\)。用原三维板、温度均为 1 的两个端面浴、平衡 Gibbs 律 \(\mu\) 和真实非线性转移 \(P_t\)。记 \(V=(n+1)M^2,\ \Theta(q,p)=(q,-p)\)，\(H=L^2(\mu;\mathbb C)\)。配对对两项均线性，
\[
 [f,h]=V^{-1}\int h(x)f(\Theta x)\,d\mu(x),\qquad
 \mathcal F(f)=n\int_0^B[f(r),P_{n(B-r)}\sigma]\,dr .
\]

## 反演、微分与端点

1. [reverse_endpoints 和 reversed_real_pair](SlabHeat3D/ReversedEndpoints.lean) 将真实路径反演限制到首尾两点。零时刻直接用 Gibbs 动量反演。源 \(\sigma\) 对反演为偶，故对可测实平方可积测试有
   \[
   V[f,P_t\sigma]=\mathbb E_\mu[\sigma(X_0)f(X_t)]\qquad(t\ge0).
   \]
2. [generator_pair_derivative](SlabHeat3D/GeneratorPair.lean) 对右侧用固定测试的 [Dynkin 公式](SlabHeat3D/TrialDynkin.lean)，再对时间积分求导，得到 \(t>0\) 时 \(\partial_t[f,P_t\sigma]=[Lf,P_t\sigma]\)。这里 OnGenerator 指存在两个实光滑、各阶导数至多多项式增长的代表 \(a,b\)，使输入及输出在真实测度下分别几乎处处等于 \(a+ib,La+iLb\)。\(L\) 是零温差的原微分表达式。
3. 取 \(B\ge0\)。设 \(Z,D,W:[0,B]\to H\) 连续，内部逐点有 \(Z'=D\) 以及上述 \(W=LZ\) 的代表。[moving_slope](SlabHeat3D/MovingSlope.lean) 将差商拆成作用在输入差商上的泛函和固定输入的时间差商。前者只用联合连续性。内点 \(n(B-r)>0\)，链式法则贡献 \(-nW\)，端点只需连续。[clock_parts_expanded](SlabHeat3D/ClockParts.lean) 因而给出
   \[
   \mathcal F(D-nW)=n\big([Z(B),\sigma]-[Z(0),P_{nB}\sigma]\big).
   \]
   等号涵盖 \(B=0\)。[先前的第一式](WEIGHTED_SOURCE.md) 只需平方可积时间导数和逐段积分关系。此处第二式的可微条件更强。

[trial_sum_generator](SlabHeat3D/TrialCombination.lean) 对有限实线性组合直接算漂移和两端动量二阶导数。[trial_on_generator](SlabHeat3D/TrialVectors.lean) 在 Gibbs 空间逐项核对代表，再拆开复系数。[finite_trial_data](SlabHeat3D/MovingTrials.lean) 因此为
\[
 Z(r)=\sum_i c_i(r)a_i,\qquad D(r)=\sum_i c'_i(r)a_i,\qquad
 W(r)=\sum_i c_i(r)La_i
\]
提供分部公式所需的全部测试条件。每块板的和有限，要求各实轮廓有上述增长性质、系数和导数连续至端点、导数在内部成立。取具体分阶基时还须识别这些轮廓和相应的一致范数。

## 为什么除以 \(n\) 后两个端点都消失

[零时刻动量变分](SlabHeat3D/SourceAtZero.lean) 为 Kronecker 符号。由于 \(n>0\)，两个端面的标签不重合。将其代入真实源与变分的恒等式，得到 [gibbs_source_power 和 propagated_power_le](SlabHeat3D/SourcePower.lean)
\[
 \int \sigma^2\,d\mu=M^2,\quad \int(P_t\sigma)^2\,d\mu\le M^2,\quad
 |[f,P_t\sigma]|^2\le\frac{\|f\|_H^2/V}{n+1}.
\]
传播源平方界所用的收缩来自对浴噪声取条件期望及平稳性。上式中的配对界另用反演保测度。

设 \(Q(f)=V^{-1}\int_0^B\|f(r)\|_H^2\,dr\)。[generator_read](SlabHeat3D/GeneratorRead.lean) 先把分部式除以 \(n\)，所以
\[
 \mathcal F(W)=\int_0^B[D(r),P_{n(B-r)}\sigma]\,dr
                   -[Z(B),\sigma]+[Z(0),P_{nB}\sigma].
\]
[端点迹界](SlabHeat3D/EndpointCost.lean) 用在给定时刻达到范数的对偶泛函，归约到标量迹界。对 \(B>0\)，任意端点满足 \(\|Z(t)\|_H^2/V\le(2Q(Z)+2B^2Q(D))/B\)。由 [generator_h1_bound](SlabHeat3D/GeneratorCost.lean) 和 [有限组合版本](SlabHeat3D/MovingTrials.lean)，
\[
 |\mathcal F(W)|^2\le\frac{3}{n+1}
 \left(BQ(D)+2\,\frac{2Q(Z)+2B^2Q(D)}{B}\right).
\]
[generator_read_vanishes](SlabHeat3D/GeneratorLimit.lean) 对固定 \(B>0,\nu,g\) 和任意趋于无穷的 \(n\) 给出复读数趋零。\(M\) 可任意取正整数，\(\epsilon\) 可变且最终非负，须最终满足上述测试条件及两项 \(Q\) 一致有界。没有用 \(Z''\) 或零端点假设。

## 到分阶结论还差哪一步

[clock_replacement 和 replacement_vanishes](SlabHeat3D/ReadReplacement.lean) 对连续的 \(W\) 和差 \(E=Y-W\) 使用 (212) 第一式。若 \(E\) 有平方可积导数 \(E'\) 并满足逐段积分关系，则
\[
 |\mathcal F(Y)-\mathcal F(W)|^2\le 2Q(E)+2B^2 Q(E').
\]
两项趋零即可传递上面的极限。对 (213)，取 \(Z=O_j\operatorname{Sym}K,\ W=LZ,\ Y=O_j\operatorname{Sym}\mathsf C_j K\)。[R20 (176)](../ROUND20_TRUE_ENDPOINT.md) 估计的是扣除升阶后的差。[能量张量证明](ENERGY_SLOT_TOWER.md)已识别升阶并给出其系数界。[真实分阶的 (176) 误差界](SlabHeat3D/FullGradeComparison.lean)已经验证，并已用于 [R20 (178) 及 R21 (184)](GROWING_CUMULANTS.md)。对这里的 (213)，仍要控制其指定测试的同点读取和时间导数，并把系数范数转到 \(Q\)。一般 \(H^1\) 系数还需延拓或直接的弱分部。(213) 的三条指定腿平均另需衰减。

(221) 所需的两个精确零端点已在[真实分阶与有限层恒等式](GRADED_TOWER.md)中证明。该推导保留首层下降和末层上升。随阶增长的尾项、完整穿越结论及后续阶段仍须沿[证明图](PROOF_MAP.md)核对。⑥.7 累计漂移保持开放。
