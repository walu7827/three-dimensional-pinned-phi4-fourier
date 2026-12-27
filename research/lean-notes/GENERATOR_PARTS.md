# 穿越时钟上的真实生成元与两个端点

[R24 (212)](../rounds/ROUND24_DRESSED.md) 的分部公式已对下面的可微测试证明，采用 [R101 §5](../rounds/ROUND101_SLOW_DRIFT.md) 订正的整体因子 \(n\)。这给出 (213) 第一式所需的真实生成元消失。对 (213) 所需的一般 \(H^1\) 分阶测试，文末给出分部和换回 \(\mathsf C_j\) 的完整费用。

固定 \(n,M>0,\ \nu>0,\ g,\epsilon\ge0\)。用原三维板、温度均为 1 的两个端面浴、平衡 Gibbs 律 \(\mu\) 和真实非线性转移 \(P_t\)。记 \(V=(n+1)M^2,\ \Theta(q,p)=(q,-p)\)，\(H=L^2(\mu;\mathbb C)\)。配对对两项均线性，
\[
 [f,h]=V^{-1}\int h(x)f(\Theta x)\,d\mu(x),\qquad
 \mathcal F(f)=n\int_0^B[f(r),P_{n(B-r)}\sigma]\,dr .
\]

## 反演、微分与端点

1. [reverse_endpoints 和 reversed_real_pair](../../lean/SlabHeat3D/ReversedEndpoints.lean) 将真实路径反演限制到首尾两点。零时刻直接用 Gibbs 动量反演。源 \(\sigma\) 对反演为偶，故对可测实平方可积测试有
   \[
   V[f,P_t\sigma]=\mathbb E_\mu[\sigma(X_0)f(X_t)]\qquad(t\ge0).
   \]
2. [generator_pair_derivative](../../lean/SlabHeat3D/GeneratorPair.lean) 对右侧用固定测试的 [Dynkin 公式](../../lean/SlabHeat3D/TrialDynkin.lean)，再对时间积分求导，得到 \(t>0\) 时 \(\partial_t[f,P_t\sigma]=[Lf,P_t\sigma]\)。这里 OnGenerator 指存在两个实光滑、各阶导数至多多项式增长的代表 \(a,b\)，使输入及输出在真实测度下分别几乎处处等于 \(a+ib,La+iLb\)。\(L\) 是零温差的原微分表达式。
3. 取 \(B\ge0\)。设 \(Z,D,W:[0,B]\to H\) 连续，内部逐点有 \(Z'=D\) 以及上述 \(W=LZ\) 的代表。[moving_slope](../../lean/SlabHeat3D/MovingSlope.lean) 将差商拆成作用在输入差商上的泛函和固定输入的时间差商。前者只用联合连续性。内点 \(n(B-r)>0\)，链式法则贡献 \(-nW\)，端点只需连续。[clock_parts_expanded](../../lean/SlabHeat3D/ClockParts.lean) 因而给出
   \[
   \mathcal F(D-nW)=n\big([Z(B),\sigma]-[Z(0),P_{nB}\sigma]\big).
   \]
   等号涵盖 \(B=0\)。[先前的第一式](WEIGHTED_SOURCE.md) 只需平方可积时间导数和逐段积分关系。此处第二式的可微条件更强。

[trial_sum_generator](../../lean/SlabHeat3D/TrialCombination.lean) 对有限实线性组合直接算漂移和两端动量二阶导数。[trial_on_generator](../../lean/SlabHeat3D/TrialVectors.lean) 在 Gibbs 空间逐项核对代表，再拆开复系数。[finite_trial_data](../../lean/SlabHeat3D/MovingTrials.lean) 因此为
\[
 Z(r)=\sum_i c_i(r)a_i,\qquad D(r)=\sum_i c'_i(r)a_i,\qquad
 W(r)=\sum_i c_i(r)La_i
\]
提供分部公式所需的全部测试条件。每块板的和有限，要求各实轮廓有上述增长性质、系数和导数连续至端点、导数在内部成立。取具体分阶基时还须识别这些轮廓和相应的一致范数。

## 为什么除以 \(n\) 后两个端点都消失

[零时刻动量变分](../../lean/SlabHeat3D/SourceAtZero.lean) 为 Kronecker 符号。由于 \(n>0\)，两个端面的标签不重合。将其代入真实源与变分的恒等式，得到 [gibbs_source_power 和 propagated_power_le](../../lean/SlabHeat3D/SourcePower.lean)
\[
 \int \sigma^2\,d\mu=M^2,\quad \int(P_t\sigma)^2\,d\mu\le M^2,\quad
 |[f,P_t\sigma]|^2\le\frac{\|f\|_H^2/V}{n+1}.
\]
传播源平方界所用的收缩来自对浴噪声取条件期望及平稳性。上式中的配对界另用反演保测度。

设 \(Q(f)=V^{-1}\int_0^B\|f(r)\|_H^2\,dr\)。[generator_read](../../lean/SlabHeat3D/GeneratorRead.lean) 先把分部式除以 \(n\)，所以
\[
 \mathcal F(W)=\int_0^B[D(r),P_{n(B-r)}\sigma]\,dr
                   -[Z(B),\sigma]+[Z(0),P_{nB}\sigma].
\]
[端点迹界](../../lean/SlabHeat3D/EndpointCost.lean) 用在给定时刻达到范数的对偶泛函，归约到标量迹界。对 \(B>0\)，任意端点满足 \(\|Z(t)\|_H^2/V\le(2Q(Z)+2B^2Q(D))/B\)。由 [generator_h1_bound](../../lean/SlabHeat3D/GeneratorCost.lean) 和 [有限组合版本](../../lean/SlabHeat3D/MovingTrials.lean)，
\[
 |\mathcal F(W)|^2\le\frac{3}{n+1}
 \left(BQ(D)+2\,\frac{2Q(Z)+2B^2Q(D)}{B}\right).
\]
[generator_read_vanishes](../../lean/SlabHeat3D/GeneratorLimit.lean) 对固定 \(B>0,\nu,g\) 和任意趋于无穷的 \(n\) 给出复读数趋零。\(M\) 可任意取正整数，\(\epsilon\) 可变且最终非负，须最终满足上述测试条件及两项 \(Q\) 一致有界。没有用 \(Z''\) 或零端点假设。

## 从真实生成元换回分阶作用

[clock_replacement 和 replacement_vanishes](../../lean/SlabHeat3D/ReadReplacement.lean) 对连续的 \(W\) 和差 \(E=Y-W\) 使用 (212) 第一式。若 \(E\) 有平方可积导数 \(E'\) 并满足逐段积分关系，则
\[
 |\mathcal F(Y)-\mathcal F(W)|^2\le 2Q(E)+2B^2 Q(E').
\]
两项趋零即可传递上面的极限。对 (213)，取 \(Z=O_j\operatorname{Sym}K,\ W=LZ,\ Y=O_j\operatorname{Sym}\mathsf C_j K\)。[R20 (176)](../rounds/ROUND20_TRUE_ENDPOINT.md) 估计的是扣除升阶后的差。[能量张量证明](ENERGY_SLOT_TOWER.md)已识别升阶并给出其系数界。[真实分阶的 (176) 误差界](../../lean/SlabHeat3D/FullGradeComparison.lean)已经验证，并已用于 [R20 (178) 及 R21 (184)](GROWING_CUMULANTS.md)。下面给出 (213) 第一式如何使用该估计。

(221) 所需的两个精确零端点已在[真实分阶与有限层恒等式](GRADED_TOWER.md)中证明。该推导保留首层下降和末层上升。随阶增长的尾项、完整穿越结论及后续阶段仍须沿[证明图](PROOF_MAP.md)核对。⑥.7 累计漂移保持开放。

## R24 同阶漂移配对趋零

[原文 (213) 第一式](../rounds/ROUND24_DRESSED.md#L43-L51)用于第二式的平均差，以及 [(220) 前后的交换子](../rounds/ROUND24_DRESSED.md#L144-L157)。[极限定理](../../lean/SlabHeat3D/Weak213Limit.lean#L24)处理所需的每个固定 $j=k+2$。系数可随板变化，也可未经对称化。假设 $B>0$，$n\epsilon^2\to\ell$，并对 $Y$ 和 $Y'$ 分别有
$$
 \int_0^B |Y(r)|_V^2\,dr\le R,\qquad
 \int_0^B |Y'(r)|_V^2\,dr\le R,\qquad V=(n+1)M^2 .
$$
[时间条件](../../lean/SlabHeat3D/Weak213Time.lean#L18)取连续代表、平方可积速度及每个子区间上的原函数等式。固定 $j$ 下，(219) 使用的阶乘范数只多一个固定因子 $j!$。

**真实生成元和两个端点。** [三个实线性映射](../../lean/SlabHeat3D/Weak213Maps.lean#L60)分别给出 $Z=O_j\operatorname{Sym}$、$W=LZ$、$A=Z\mathsf C_j$ 在 Gibbs 空间中的值。对 $Y(r)=Y(0)+\int_0^r Y'(t)\,dt$，把固定系数的分部公式用于 $[t,B]$，在 $t<r$ 上交换积分。[所得等式](../../lean/SlabHeat3D/Weak213Parts.lean#L29)正是订正的 (212) 除以 $n$，
$$
 \mathcal F(WY)=\int_0^B[ZY'(r),P_{n(B-r)}\sigma]\,dr
       -[ZY(B),\sigma]+[ZY(0),P_{nB}\sigma].
$$
[迹界](../../lean/SlabHeat3D/Weak213Energy.lean#L47)和源收缩给出上文同一个 $3/(n+1)$ 平方界。它允许非零端点，无需 $Y''$。

**换回同阶作用。** 在原预算
$\epsilon\exp(C_\nu(j+3)^4)\le1/10$
下，$C_\nu$ 取 `fullGradeExponent ν 1`，覆盖升阶输出 $j+2$。[(176) 加回升阶](../../lean/SlabHeat3D/Weak213Static.lean#L60)使用同点两腿读取界、升阶系数界和真实分阶范数，得到
$$
 \|ZY\|_H/\sqrt V\le\sqrt{2j!}\,|Y|_V,\qquad
 \|(A-W)Y\|_H/\sqrt V\le c_j(\epsilon)|Y|_V,\qquad
 c_j(\epsilon)=O_{j,\nu}(\epsilon).
$$
同一线性映射作用于速度，故 $Q((A-W)Y)$ 与 $Q((A-W)Y')$ 都至多为 $c_j(\epsilon)^2R$。代入 (212) 第一式和上面的分部界，[原配对](../../lean/SlabHeat3D/Weak213Bound.lean#L50)满足
$$
 |\mathcal F_j(\mathsf C_jY)|\le
 \sqrt{\frac{3}{n+1}\left(Bb+2\frac{2b+2B^2b}{B}\right)}
 +\sqrt{(2+2B^2)c_j(\epsilon)^2R},\qquad b=2j!R .
$$
沿原序列 $\epsilon\to0$，预算最终成立，两项均趋零。Lean 在能量根尚未满足小量条件的有限前段将读数延拓为零。该结论只在固定阶使用。三腿平均的代入见下节。实际三角解的系数界及后续增长阶估计仍待证。

## R24 三腿平均与空间截断

[R24 (213) 第二式](../rounds/ROUND24_DRESSED.md#L43-L51) 在 [(218) 第三式](../rounds/ROUND24_DRESSED.md#L123-L136) 中用于读取两条新腿的项。送回的两条位置腿同址。对固定 $j=k+3$，[标出的三条腿](../../lean/SlabHeat3D/Triple213Maps.lean#L22) 给出
$$
 QH=\operatorname{Sym}\sum_i q_i\otimes q_i\otimes e^c_{y(i)}\otimes H_i,
 \qquad c\in\{q,p\}.
$$
这里 $q_i,e^c_{y(i)}$ 是原能量坐标中的行。对称化允许换槽。$y$ 可随板而变。端面以外的项在系数上置零。原调用无需三条腿各自独立选址、选分量。

[时间假设](../../lean/SlabHeat3D/Triple213Energy.lean#L27) 对 $H$ 取连续代表及平方可积速度，对 $X=H,\partial_r H$ 分别要求
$$
 \int_0^B V^{-1}\sum_i\|X_i(r)\|^2\,dr\le D,\qquad V=(n+1)M^2 .
$$
若固定线性映射的输出归一范数至多为输入堆叠范数的 $a$ 倍，同一个映射也作用于速度。由 (212) 和分阶界，[配对费用](../../lean/SlabHeat3D/Triple213Energy.lean#L72)至多为 $a\sqrt{(2+2B^2)2j!D}$。

按原文用 [零频三角积分](../../lean/SlabHeat3D/Triple213Maps.lean#L53)
$$
 T_R=\int_0^R(1-t/R)U(t)^{\otimes j}\,dt,\qquad
 M_R=R^{-1}\int_0^R U(t)^{\otimes j}\,dt=I+\mathsf C_j T_R .
$$
[R19 (167)](../rounds/ROUND19_FIRST_FULL_RETURN.md#L41-L48) 的三腿平均界同时用于 $H$ 和速度。$M_R Q$ 的费用为 $O_{j,D,B}(R^{-1/2})$，常数还依赖固定模型参数和板比例界。$T_R Q$ 的两个平方积分均有固定 $R$ 的界。[代回 (213) 第一式](../../lean/SlabHeat3D/Triple213Bound.lean#L31) 控制 $\mathcal F_j(\mathsf C_j T_R QH)$。先取板极限，再令 $R$ 增大，得到[同一尺寸起点对全体上述系数、偏移及分量有效](../../lean/SlabHeat3D/Triple213Limit.lean#L26)。这里逐固定层取极限，增长阶预算另由原文处理。

**代回两新腿。** 固定谐传播时间 $t\ge0$。记两次读取为 $F,G$，余下一条新腿为 $L_i$。原配对内的系数为
$$
 \operatorname{Sym}\sum_{j',i} F_{ij'}G_{ij'}\,
 q_{j'}\otimes q_{j'}\otimes L_i\otimes H_i .
$$
按 [R22 (196)](../rounds/ROUND22_LOCAL_CONTACTS.md#L84-L96) 截断 $F,L$，保留完整 $G$。沿用 [R14 (121)](../rounds/ROUND14_FOURTH_RETURN.md#L42-L58) 的偏移与分量处理。[两次有限偏移求和](../../lean/SlabHeat3D/Triple213Contact.lean#L88)包含端面和小周期上重复代表的处理。固定权重与移位同步作用于速度，故[每个有限和的配对趋零](../../lean/SlabHeat3D/Triple213Finite.lean#L27)。[两处替换的算子误差](../../lean/SlabHeat3D/Triple213Error.lean#L41)经 (212) 对函数和速度一并控制。令精度趋零，得到[固定传播时间下原配对趋零](../../lean/SlabHeat3D/Triple213Physical.lean#L28)。

**与实际分层解的接合。** [实际三角解和微观积分式](ENERGY_SLOT_TOWER.md#r24-辅助传播与有限层代入)已证。[局部矩阵与两腿偏移](ENERGY_SLOT_TOWER.md#r24-局部矩阵与两腿偏移)已证。[(215) 第一式](ENERGY_SLOT_TOWER.md#r24-增长阶全范数)已给出实际 $Z_k$ 的全范数界。第二式的[两腿读取递推](ENERGY_SLOT_TOWER.md#r24-两腿读取递推)已保留延迟与时间权。[原历史代入与 (217)](ENERGY_SLOT_TOWER.md#r24-原历史与第零层极限)已证。[(218) 第一式和 (219)](ENERGY_SLOT_TOWER.md#r24-第零层下降与谐作用)已验证系数下降与谐作用的时间范数界。[含旧腿的两腿读取](ENERGY_SLOT_TOWER.md#r24-含旧腿的两腿读取)已在固定正层的有序积分和导数上趋零。[(218) 第二式](ENERGY_SLOT_TOWER.md#r24-完整返回算子)已给出完整返回算子和阶乘时间误差。第三式在下两节完成。

## R24 同阶配对的新旧腿分拆

[R24 (218) 第三式](../rounds/ROUND24_DRESSED.md#L123-L136)供 [(220) 第二式](../rounds/ROUND24_DRESSED.md#L138-L157) 消去同阶生成元的一阶项。这里的 $\mathsf P_j$ 是 [R22 (194)](../rounds/ROUND22_LOCAL_CONTACTS.md#L49-L61) 的三倍选腿和。[Lean 定义](../../lean/SlabHeat3D/Pair218Mark.lean#L25)保留每一对标签及两种漂移选择。[配对](../../lean/SlabHeat3D/Pair218Read.lean#L27)使用实际 Gibbs 分阶量、对称化和原时间积分。[由 (212) 得到的界](../../lean/SlabHeat3D/Pair218Read.lean#L57)同时控制系数和时间导数，保留体积归一、阶乘和分阶小量预算。

**第零层。** 将 (217) 分别用于输入时间函数和它的导数，取零延迟、零位移。每对标签的两种读取经[同点送回](../../lean/SlabHeat3D/Pair218Mark.lean#L44)后仍为 $o(n^{-1/2})$。固定次数求和，乘 $n\epsilon$ 后只需 $\sqrt n\,\epsilon\to\sqrt\ell$。[结果](../../lean/SlabHeat3D/Pair218Zero.lean#L28)对原频率、两类输入、两种相位选择、板变换选择与截止一致。

**正层。** 固定层 $i+1$ 和截止，令 $Y$ 为 (216) 对称化和升阶系数之前的有序积分。记 $k=2(l+i)+3$，输出次数为 $k+3$。[分拆](../../lean/SlabHeat3D/Pair218Split.lean#L40)逐对、逐置换检查两条读取腿在置换前是否都属于前三槽。记两新腿之和为 $A Y$，其余为 $D Y$，两者均带 $3(k+1)/(k+3)!$。[原配对中的恒等式](../../lean/SlabHeat3D/Pair218Board.lean#L37)为
$$
 n\epsilon\,\mathcal F_j(\mathsf P_j Z_{i+1})
 + n\epsilon^2\,\mathcal F_j(A Y)
 = -n\epsilon^2\,\mathcal F_j(D Y).
$$
(217) 后的加强估计适用于 $Y$ 和实际时间导数。由 (212) 和 $n\epsilon^2$ 有界，[右侧一致趋零](../../lean/SlabHeat3D/Pair218Physical.lean#L24)。这里没有对 $A Y$ 假定小量。

## R24 两新腿的完整配对

[原文 (218) 末段](../rounds/ROUND24_DRESSED.md#L136)调用 [R22 (196)](../rounds/ROUND22_LOCAL_CONTACTS.md#L85-L94) 和 [R24 (213) 第二式](../rounds/ROUND24_DRESSED.md#L43-L51)。下面令 $t$ 表示微观传播时间，$r$ 表示原配对的时间变量。

1. **保留真实时间窗。** 输入在负半轴为零，故 $t>nr$ 时 $Z_i(r-t/n)=0$。[将上限从 $nr$ 延至 $Bn$](../../lean/SlabHeat3D/New218Integral.lean#L61)后，在这个紧矩形上对实际 Gibbs 时钟使用 [Fubini](../../lean/SlabHeat3D/New218Clock.lean#L20)。阻尼 $e^{-s_{i+1}t/n}$ 仍在积分内。
2. **固定传播时间。** [额外矩阵的张量幂误差](../../lean/SlabHeat3D/New218Maps.lean#L61)在固定层上为 $O(\epsilon^2 t)$。同时估计输入和速度，由 [(212)](../../lean/SlabHeat3D/New218Move.lean#L34) 得到相同量级的配对误差。谐传播下，两种混合读取各有负号。输出对称化消去置换，得到[两个原接触配对](../../lean/SlabHeat3D/New218Contact.lean#L23)。
3. **核对共同基点和导数。** 保留原平移 $r-t/n$。时间导数就是速度在同一点的值，负半轴也成立。若原层和速度在 $r\le B$ 的归一范数均不超过 $D$，对称化、动量切片和谐传播收缩给出[堆叠平方积分各不超过 $BD^2$](../../lean/SlabHeat3D/New218Tails.lean#L49)。因此可直接调用[已验证的固定偏移近似和 (213) 第二式](../../lean/SlabHeat3D/Triple213Physical.lean#L28)，得到[固定 $t$ 的极限](../../lean/SlabHeat3D/New218Point.lean#L46)。这里无需把平移输入换成 $Z_i(r)$。
4. **撤去时间截断。** 先对带完整矩阵的输入和速度使用[两新腿读取界](../../lean/SlabHeat3D/New218Maps.lean#L79)。由 (212) 和阻尼不超过一，配对绝对值受 $C d(t)$ 控制，其中 $d(t)=(1+t)^{-14/13}$。将 $[0,Bn]$ 外的被积函数补零，[支配收敛](../../lean/SlabHeat3D/New218Limit.lean#L32)同时处理任意固定区间和可积尾部。
5. **恢复原输入与系数。** 固定层和截止后，若一致估计失败，逐尺寸选取违反估计的曲线就会与上述极限矛盾。见[一致性证明](../../lean/SlabHeat3D/New218Uniform.lean#L30)。[有限求和](../../lean/SlabHeat3D/New218Sum.lean#L38)保留 $3(k+1)/(k+3)!$。由 (217) 给出实际层和速度的界，再用 $n\epsilon^2\to\ell$，得到[两新腿项趋零](../../lean/SlabHeat3D/New218Physical.lean#L24)。

结合上节恒等式，[第三式](../../lean/SlabHeat3D/New218Physical.lean#L92)得到
$$
 n\epsilon\,\mathcal F_j(\mathsf P_j Z_i)=o(1).
$$
容差先于频率和全部原输入选择，层号和截止先固定。该结论消去 (220) 第二式中来自 (194) 的一阶同阶项。二阶余项、体内替换和能量比较见下文。[(221) 增长末层与截断](ENERGY_SLOT_TOWER.md#r24-增长末层与截断)已证。


## R24 真实下降配对

[R24 (220)](../rounds/ROUND24_DRESSED.md#L138-L157) 需要的是 [(221)](../../lean/SlabHeat3D/Tower214Physical.lean#L24) 中的真实下降。固定原历史层、截止和输出层，保留两族输入、原板尺寸条件和 $n\epsilon^2\to b$。Lean 中参数 `ℓ` 表示 $b$，首式取 $b>0$。按[原层编号](ENERGY_SLOT_TOWER.md#r24-辅助传播与有限层代入)，Lean 的 `l` 比原文历史层小一，`l = 0` 对应原文第一层。尺寸起点先于频率及原输入选择。

1. 用实部和虚部的[同一 Gibbs 正交投影](../../lean/SlabHeat3D/Down220Projection.lean#L29)，在实际有限层上[识别生成元分块](../../lean/SlabHeat3D/Down220Frame.lean#L46)。因此对曲线和速度可用同一线性算子，无需对 (195) 中逐点选取的系数求导。
2. 对输入次数 $j+2$，从真实下降减去 $\epsilon O_j\mathsf D^\downarrow_{j+2}$。[R22 (195)](../rounds/ROUND22_LOCAL_CONTACTS.md#L73-L82) 与分阶 Gram 界给出[差的 Gibbs 范数](../../lean/SlabHeat3D/Down220Board.lean#L57)。对 $Z$ 及其速度分别使用 (217) 的零延迟读取。除以 $\sqrt V$ 后，误差至多为固定层常数乘 $\epsilon^2(n^{-1/2}+\epsilon)$。[两项小量条件](../../lean/SlabHeat3D/Down220Scale.lean#L48)在固定层最终同时满足。由 (212)，[乘回 $n$ 的原时间配对误差](../../lean/SlabHeat3D/Down220Error.lean#L23)趋零。
3. 用 [(212) 的阶乘时间范数界](../../lean/SlabHeat3D/Down220Clock.lean#L65)接入 (218) 前两式。其 $o(\epsilon)$ 误差再乘 $n\epsilon$ 后仍趋零。[首式](../../lean/SlabHeat3D/Down220Physical.lean#L21)消去第零层下降，包含输出为二次的情形。[相邻层](../../lean/SlabHeat3D/Down220Physical.lean#L63)给出
$$
 n\mathcal F_j(\mathsf L_{j,j+2} Z_{k+1})
 +n\epsilon^2\mathcal F_j((T_{\rm ret})_{[j]} Z_k)=o(1).
$$
这里 $T_{\rm ret}$ 保留系数 $6$ 和上限 $(2B+1)n$。由于 $E_k$ 减去下降，代入后返回项带正号。[独立命题检查](../../lean/PhysicalStatementChecks.lean)展开原有限层和积分。

第二式的同阶作用见下节。这里的结论只控制固定层的时间配对。逐时能量及导数见[本节之后的证明](#r24-逐时能量与返回正号)。[(221) 增长末层与截断](ENERGY_SLOT_TOWER.md#r24-增长末层与截断)已证。

## R24 同阶展开与开板配对

[R24 §5 (220)](../rounds/ROUND24_DRESSED.md#L138-L157) 第二式先用 [R22 (194)](../rounds/ROUND22_LOCAL_CONTACTS.md#L46-L72) 消去真实同阶作用。[旧结论](../../lean/SlabHeat3D/Slice194Result.lean#L30)的输入是原历史 $V_l$。这里复用同一分拆和矩阵估计，将其所需的输入界直接取自 (215)。

1. 固定层和截止。由 (215) 在零延迟下有 $|X|_V\le C$、$\sqrt n\,p_e(X;0)\le C$，对 $X=Z_k,Z_k^\prime$ 都成立。[分离估计](../../lean/SlabHeat3D/Same220Read.lean#L39)允许在指定腿先作用漂移，保留自由腿的平方和。用同一位移截断控制[跨槽多点块及求导切片](../../lean/SlabHeat3D/Same220Multi.lean#L23)。
2. [低次投影](../../lean/SlabHeat3D/Same220Lower.lean#L52)在输入侧是 $o(\epsilon)$。代回原正交 Gram 和[梯度交叉项](../../lean/SlabHeat3D/Same220Weak.lean#L25)，得 $o(\epsilon^2)$。一阶选腿项再乘 Gram 差也由分离性消去。全二点项中，求导腿不能带协方差修正，减去完整 Gram 后[留下](../../lean/SlabHeat3D/Same220Mass.lean#L25) $-\sum_h(D_*C^T)_h$。把候选代回同一方程并用逆界，[得到 (194)](../../lean/SlabHeat3D/Same220Diagonal.lean#L24)。对每个固定次数，尺寸起点对满足上述共同界的全部对称输入一致。
3. [识别 (221) 的真实同阶投影](../../lean/SlabHeat3D/Same220Project.lean#L38)。由 R23 的静态矩阵界，[用 $6K_q$ 替换质量项](../../lean/SlabHeat3D/Same220Static.lean#L30)，保留外面的 $\epsilon^2$。在 Gibbs 空间把差写成时间无关的线性算子，按体积平方根归一，[对曲线和速度](../../lean/SlabHeat3D/Same220Limit.lean#L21)同为 $o(\epsilon^2)$。由 (212)，[乘 $n$ 后原配对误差趋零](../../lean/SlabHeat3D/Same220Error.lean#L20)。
4. (218) 第三式消去一阶同阶配对。$E_k$ 中下降项前的负号使返回项变为正号。[逐点合并](../../lean/SlabHeat3D/Same220Join.lean#L39)后，[实际配对](../../lean/SlabHeat3D/Same220Physical.lean#L22)满足
$$
 \mathcal F_j(E_k)=n\epsilon^2\,
 \mathcal F_j\big((P-6K_q+T_{\rm ret})_{[j]}Z_k\big)+o(1).
$$
这里的 $P$ 仍作用在开板上。$6K_q-T_{\rm ret}$ 恰是 R23 的局部矩阵取参数 $2B$，[独立命题检查](../../lean/PhysicalStatementChecks.lean)展开原有限层和积分上限 $(2B+1)n$。结论对两族原输入、允许的历史和频率一致。

**从开板到 (220) 第二式。** 由 (215) 和 (219)，[实际层与速度](../../lean/SlabHeat3D/Same220Interior.lean#L23)在整个时间窗内满足共同的大小界和 $|\mathsf C_j X|_V\le C/\sqrt n$。故可把 R23 输入估计右端的辅助频率取零，实际输入的 $\eta$ 仍任意。

5. [固定端面带](../../lean/SlabHeat3D/Band204Limit.lean#L45)通过[短时比较](../../lean/SlabHeat3D/Bulk205Transfer.lean#L40)用于每条腿。在 $X=Z_k,Z_k^\prime$ 上，分别替换 [多项式](../../lean/SlabHeat3D/Poly211Transfer.lean#L23)、[局部矩阵](../../lean/SlabHeat3D/Haar205Board.lean#L21)和[交换子的两个乘序](../../lean/SlabHeat3D/Polar207Transfer.lean#L20)。第二项整体由 $6K_q-T_{\rm ret}$ 换到 $B_\infty$。没有在此分别断言两者的能量极限。
6. 记 (207) 的交换乘子为 $Z$。[不同腿的作用对消](../../lean/SlabHeat3D/Same220Comm.lean#L36)后，$Z_{[j]}\mathsf C_j X$ 由 (219) 在范数中趋零。对另一个乘序 $\mathsf C_j Z_{[j]}X$，把 (213) 用在 $Z_{[j]}Z_k$ 的[真实时间配对](../../lean/SlabHeat3D/Same220Time.lean#L43)上。仅后者需要弱估计。
7. 由周期乘子的统一界、(212) 和 $n\epsilon^2\to b$，[换回给定系数](../../lean/SlabHeat3D/Same220Replace.lean#L56)。[完整第二式](../../lean/SlabHeat3D/Same220Second.lean#L21)为
$$
 \mathcal F_j(E_k)=b\,\mathcal F_j((P_{\rm per}-D)_{[j]}Z_k)+o(1).
$$
独立命题检查展开实际有限层、裸周期漂移和 $D$ 的调用。该结论只用于 (221) 的固定层。逐时能量及导数见下节。增长末层由 (215) 和整块矩阵预算另行控制。

## R24 逐时能量与返回正号

[R24 §5 (220) 第三、四式](../rounds/ROUND24_DRESSED.md#L147-L157)在[§7 (223) 与随后的能量估计](../rounds/ROUND24_DRESSED.md#L199-L217)中使用。固定 $K,l,k$，令 $j=2(l+k)+4$，$X=Z_k(r)$ 或 $Z'_k(r)$。对任意精度，尺寸起点可在 $0\le r\le B$、频率以及两族实际输入上共同选取。

1. [能量配对](../../lean/SlabHeat3D/Energy220Pair.lean#L24)在两侧各除以体积平方根，再乘 $j!$。[复内积对照](../../lean/SlabHeat3D/Energy220Real.lean#L20)证明该量给出实部，并证明 $\Lambda$ 的配对本身为实数。
2. [实际层及导数](../../lean/SlabHeat3D/Same220Interior.lean#L23)满足 (201) 在零频的估计。(219) 控制 $\mathsf C_j X$，(204) 控制两面动量带。用漂移与转置之和得到 [$\mathsf C_j^*X=o(1)$](../../lean/SlabHeat3D/Energy220Adjoint.lean#L24)。对 (207) 的交换子，一项移到左侧，另一项留在右侧，因而[能量配对趋零](../../lean/SlabHeat3D/Energy220Adjoint.lean#L48)。这里没有断言交换子作用后的范数趋零。
3. 在 (205) 的同一积分上限，[取位置行](../../lean/SlabHeat3D/Energy220Rows.lean#L34)恰好留下 $6K_q$。对这个行块，若唯一可能非零的右上元为 $v$，取左上元为 $v/(2\Omega)$、其余为零的交换矩阵。减去与裸旋转的交换子后，[剩余矩阵反对称](../../lean/SlabHeat3D/Energy220Static.lean#L76)，这给出原文所需的极化对角实部为零。[两种乘序的体内比较](../../lean/SlabHeat3D/Energy220Transfer.lean#L43)仍用 (207) 的加宽端面带。
4. 完整局部矩阵是 $6K_q-T_{\rm ret}$。去交换子后留下 $D$，而 [$D+\Lambda$ 反对称](../../lean/SlabHeat3D/Energy220Loss.lean#L55)。相减得到[返回项的正号](../../lean/SlabHeat3D/Energy220Return.lean#L52)。[第三式](../../lean/SlabHeat3D/Energy220Physical.lean#L21)没有额外次数系数。
5. 对原文选定的多项式，先用 (205) 的比较换到周期板，再由 [(211) 的一致逼近](../../lean/SlabHeat3D/Poly211Grid.lean#L96)逐腿支付 $\delta$。[第四式](../../lean/SlabHeat3D/Energy220Physical.lean#L48)保留 $j\delta\|X\|_j^2$ 和负损失项。任意正精度都已有这样的多项式，证明可用于同一对给定的合格多项式。

[两项一致性估计](../../lean/SlabHeat3D/Energy220Uniform.lean#L26)将尺寸误差与给定的多项式误差分开。固定层的尺寸起点允许依赖层号。[(221) 增长末层与截断](ENERGY_SLOT_TOWER.md#r24-增长末层与截断)已证。第二式已逐层代入[(222) 共同子列与上极限](ENERGY_SLOT_TOWER.md#r24-共同子列与上极限)。第三式已代入[(223) 相邻层能量传递](ENERGY_SLOT_TOWER.md#r24-相邻层能量传递)。第四式已代入[(224)–(225) 加权能量与相邻层递推](ENERGY_SLOT_TOWER.md#r24-加权能量与相邻层递推)。由此得到[(226) 与原式的源配对 (211)](ENERGY_SLOT_TOWER.md#r24-撤去截层与恢复源配对)。下一步按 §8 作频率积分，代回 (210) 以证明 (227)。
