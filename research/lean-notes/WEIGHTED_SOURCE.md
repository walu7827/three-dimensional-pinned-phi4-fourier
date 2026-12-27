# 真实加权热源与穿越时间测试

[R12 (102)](../rounds/ROUND12_TRUE_QUADRATIC.md) 和 [R24 (212) 第一式](../rounds/ROUND24_DRESSED.md) 已在同一真实 Gibbs 律上证明。固定 \(n,M>0,\ \nu>0,\ g,\epsilon\ge0\)，两端平衡浴温为 1。令 \(D=M^2,\ V=(n+1)D\)，\(P_t\) 为原非线性微观转移，\(\sigma\) 为原两端带号源。下文全部使用同一对热浴。没有小耦合限制。

## 任意时间权

对 \(0\le a\le b\)，\(I=(a,b]\)，实或复权 \(w\in L^2(I)\)，有
\[
 H_w(x)=\int_I w(t)P_t\sigma(x)\,dt,\qquad
 \|H_w\|_{L^2(\mu)}\le M\|w\|_{L^2(I)} .
\]
[weighted_source_norm](../../lean/SlabHeat3D/WeightedSource.lean) 给出实权范数式。[complex_weighted_source](../../lean/SlabHeat3D/ComplexWindow.lean) 给出复权平方形式，实部和虚部分开结算后仍只有一份 \(D\)。单点端点对 Lebesgue 积分无影响。这里核对的是论文要求的常数，未主张对每个固定板最优。

**子区间。** 令 \(Q_t\) 为原净热，\(S_t=\int_0^t\sigma(X_u)\,du\)。[真实重启](../../lean/SlabHeat3D/BalanceRestart.lean)对每个确定起点把任一子区间的热记录与积分源都写成从当时相点、未来浴增量重新开始的记录。证明对每个端口分别处理动量平方的端点差和力积分。平稳性与未来噪声的独立性使重启样本服从原准备律。

**阶梯权。** [balance_distance](../../lean/SlabHeat3D/BalanceDistance.lean) 结合原反演和固定终点等距式，对 \(F_+=Q+S,\ F_-=S-Q\) 都有
\[
 \|F_\pm(t)-F_\pm(s)\|_{L^2}^2=D(t-s).
\]
[四个端点的极化](../../lean/SlabHeat3D/IncrementEnergy.lean)表明，同一符号下不交增量正交。于是加权增量和的平方范数等于 \(D\sum_i w_i^2\Delta t_i\)。没有假定增量独立，也没有使用两个符号之间的正交性。

**从阶梯权到任意权。** 对准备样本上的任意实 \(L^2\) 测试 \(f\)，写 \(c_f(t)=\mathbb E[\sigma(X_t)f]\)。[source_grid_dual](../../lean/SlabHeat3D/SourceGrid.lean) 对两个符号分别配方，再用 \(2S=F_++F_-\)，得到
\[
 \sum_i\left(2 w_i\int_{t_i}^{t_{i+1}}c_f(t)\,dt-w_i^2\Delta t_i\right)
 \le D\mathbb E f^2.
\]
[有限窗能量矩](../../lean/SlabHeat3D/SourceTrace.lean)保证 \(c_f\) 连续并识别其原函数。取左端点值 \(w_i=c_f(t_i)\)，与 \(\int c_f^2\) 的差恰为逐格平方误差之和。[网格估计](../../lean/SlabHeat3D/GridTesting.lean)用一致连续性消掉该差。因此
\[
 \int_0^T |c_f(t)|^2\,dt\le D\mathbb E f^2.
\]
只依赖初态的测试给出[真实转移配对](../../lean/SlabHeat3D/GibbsTrace.lean)的同一界。[积分交换](../../lean/SlabHeat3D/WindowPairing.lean)和[对偶估计](../../lean/SlabHeat3D/WeightedDual.lean)先证明 \(H_w\) 平方可积，再取 \(f=H_w(X_0)\) 得到 (102)。仅在证明可积性时使用固定板、固定窗的支配函数。实权还得到条件期望之前的路径估计 weighted_path_source。

## 反演、体积和时间换元

令 \(\Theta(q,p)=(q,-p)\)，使用双线性配对
\[
 [f,h]=V^{-1}\int f(\Theta x)h(x)\,d\mu(x),\qquad
 k_f(r)=n[f,P_{n(B-r)}\sigma],\qquad
 \|f\|_*^2=V^{-1}\int |f|^2d\mu .
\]
[reversed_trace](../../lean/SlabHeat3D/ReversedTrace.lean)使用真实 Gibbs 的动量反演不变性。测试不取复共轭。[clock_pair_square](../../lean/SlabHeat3D/ClockPair.lean)先换 \(r\mapsto B-r\)，再换 \(t=nr\)。一个 \(n\) 来自时间雅可比的分母，故
\[
 \int_0^B |k_f(r)|^2dr
 \le \frac{nD}{V^2}\int |f|^2d\mu
 =\frac n{n+1}\|f\|_*^2 .
\]
这也给出 [clock_weight_error](../../lean/SlabHeat3D/ClockWeights.lean)。对同一个 \(f\)，将 \(e^{i\eta(B-r)}\) 或任意 \(L^2\) 权 \(u\) 换成 \(v\)，积分误差至多 \(\|u-v\|_2\|f\|_*\)。在固定层使用时还要核对该层真实测试的归一范数。

## 随时间变化的测试

设 \(B\ge0\)，\(Z\) 取复 Gibbs \(L^2\) 中的值。采用 \(H^1\) 的连续代表，显式给出平方可积速度 \(Z'\)，在每个子区间有 \(Z(v)-Z(u)=\int_u^v Z'(r)\,dr\)。[clock_test_bound](../../lean/SlabHeat3D/ClockTesting.lean) 证明
\[
 \left|\mathcal F(Z)\right|^2
 =\left|\int_0^B k_{Z(r)}(r)\,dr\right|^2
 \le 2\int_0^B\|Z(r)\|_*^2\,dr+
      2B^2\int_0^B\|Z'(r)\|_*^2\,dr .
\]
因此第一式的 \(C_B\) 可取 \(\sqrt 2\max(1,B)\)。smooth_clock_test 还可直接接受具有连续导数的测试。

证明把测试时间 \(r\) 和传播时间参数 \(t\) 分开。[sourceFunctional](../../lean/SlabHeat3D/SourceFunctional.lean) 将真实反演配对表示成连续线性泛函，并证明测试与时间共同变化时配对连续。[时间点估计](../../lean/SlabHeat3D/TimeTraceBound.lean)用子区间积分和 Cauchy–Schwarz 控制对角值。[diagonal_square](../../lean/SlabHeat3D/DiagonalTesting.lean)先证两个时间变量上的可积性，再交换积分，对固定 \(Z(r)\) 和 \(Z'(r)\) 分别应用前述换元界。这一步没有对 \(P_t\sigma\) 求导。

[物理命题核对](../../lean/PhysicalStatementChecks.lean)展开实际浴期望、动量反演、时钟和体积分母。[生成元分部与端点](GENERATOR_PARTS.md)接着证明 (212) 对可微真实测试的第二式，并用本页的第一式控制替换误差。(213) 所需的分阶适配仍待证明。⑥.7 累计漂移保持开放。
