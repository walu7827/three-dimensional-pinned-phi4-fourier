# 能量张量接入真实分阶与穿越时间

> 以下保留当时的有限层结果和条件。后续按 R21 第二节完成的 [R20 (176) 真实范数估计](GROWING_CUMULANTS.md)使用同一真实分阶的统一 Gram 界。当前剩余项见[六阶段总图](PROOF_MAP.md)。

[physical_slot_identity](../../lean/SlabHeat3D/SlotIdentity.lean) 在原三维板上直接以复能量张量驱动 [R24 (214)、(221)](../rounds/ROUND24_DRESSED.md) 的有限层系统。可给定任意连续的首层驱动和各层固定的实线性同阶算子。所有相邻驱动均由原生成元的真实升阶确定。[独立命题核对](../../lean/PhysicalStatementChecks.lean) 展开了时钟、体积分母、两端源与末层系数。

对 [R20 (176)](../rounds/ROUND20_TRUE_ENDPOINT.md)，已精确识别升阶，并把剩余平方误差拆为两个正交分量。下降的系数主项有同点两腿界，真实下降与该主项的配对差由相邻两阶的 Gram 偏差确定。[真实分阶坐标与下降范数](SLOT_GRAM_RETURN.md)已证明对称坐标的存在唯一性、纯动量配对和下降消失，并给出一般输入在明确静态假设下的强范数估计。[纯位置归约](POSITION_GRAM_REDUCTION.md)将所需真实度量比较化为原位置律下的试探上下界。仍需证明这些界和同阶生成元比较。

## 约定与真实多项式

固定 \(n,M>0,\ \nu>0,\ g,\epsilon\ge0\)。记 \(V=(n+1)M^2\)，\(\mu\) 为温度均为 1 时的真实相互作用 Gibbs 律，\(L\) 为相应的零温差微分生成元。写 \(y=(Uq,p)\)，\(A U=1\)。本文 \(A\) 表示位置坐标逆，论文同阶演化矩阵另记为 \(A_{\rm dyn}\)。令 \(a_i\) 是 \(A\) 第 \(i\) 行补零，\(b_i\) 是动量单位向量。于是 \(a_i\cdot y=q_i\)，由已有 [energy_position_read](../../lean/SlabHeat3D/EnergyPolynomialRealization.lean) 给出。一般恒等式只需左逆。具体 Hartree 版本用 [已有正平方根及逆界](../../lean/SlabHeat3D/HartreeEnergyRoot.lean)，沿用其条件 \(3\epsilon<\nu^4\)。

令 \(J\) 是位置和动量的坐标标签并集。数组按全部有序槽 \(t:\{1,\ldots,j\}\to J\) 存储。定义
\[
 P_U(K)(q,p)=\sum_t K_t\prod_{r=1}^j y_{t_r},\qquad
 O_jK=\Pi_j P_U(K).
\]
\(\Pi_j\) 是真实精确分阶的正交投影。Lean 中 slotObservable 的参数为低次截断 \(d=j-2\)。多项式取值没有阶乘因子。

- [SlotSymmetry](../../lean/SlabHeat3D/SlotSymmetry.lean) 用全部 \(j!\) 个置换平均。它保持对角取值，在有序系数平方和下收缩，对称输入保持不变。
- [EnergySlots](../../lean/SlabHeat3D/EnergySlots.lean) 证明次数。[SlotObservable](../../lean/SlabHeat3D/SlotObservable.lean) 给出真实低次修正。[SlotOrthogonality](../../lean/SlabHeat3D/SlotOrthogonality.lean) 进一步证明每个偶阶 \(j\ge2\) 都有代表 \(P_U(K)-b\)，其中 \(b\) 属于同奇偶的低两次空间。该代表与所有更低次的奇偶分次多项式正交，奇次使用原 Gibbs 全局变号对称。
- [SlotLinearity](../../lean/SlabHeat3D/SlotLinearity.lean) 和 [ComplexSlotFrame](../../lean/SlabHeat3D/ComplexSlotFrame.lean) 实现连续线性合成及实虚部延拓。证明不要求坐标映射已有一致逆界。

## 升阶与系数范数

对 \(j\ge1\)，先将输入对称化为 \(K_s\)。用 \(t\) 标记余下 \(j-1\) 个槽。定义
\[
 T_{uwzt}=\sum_i a_i(u)a_i(w)a_i(z)K_s(b_i,t),\qquad
 \mathsf R_j K=-j\,\operatorname{Sym}T .
\]
这里 \(K_s(b_i,t)\) 直接取第一个坐标为动量 \(i\) 的列。[MarkedSlots](../../lean/SlabHeat3D/MarkedSlots.lean) 和 [SlotMomentum](../../lean/SlabHeat3D/SlotMomentum.lean) 逐槽微分并交换到首槽，保留相同标签值的重数。[SlotInsertion](../../lean/SlabHeat3D/SlotInsertion.lean)、[SlotEvaluation](../../lean/SlabHeat3D/SlotEvaluation.lean) 和 [EnergyInsertion](../../lean/SlabHeat3D/EnergyInsertion.lean) 证明
\[
 P_U(\mathsf R_j K)=-\sum_i q_i^3\partial_{p_i}P_U(K).
\]
低次修正经过生成元最多回到本阶。[slot_projected_upper](../../lean/SlabHeat3D/SlotObservable.lean) 因此在原模型上得到
\[
 \Pi_{j+2}L O_jK=\epsilon O_{j+2}\mathsf R_jK\qquad (j\ge2).
\]

定义 \( |K|_{j,V}^2=(j!/V)\sum_t |K_t|^2 \)。[SlotNorm](../../lean/SlabHeat3D/SlotNorm.lean) 固定其余标签，将三位置插入接到已有三列估计，求和时不对格点取上确界。结合对称化收缩、相邻阶乘之比及真实 Hartree 逆根界，[SlotFactorial](../../lean/SlabHeat3D/SlotFactorial.lean) 和 [ComplexSlots](../../lean/SlabHeat3D/ComplexSlots.lean) 给出实、复两种版本
\[
 |\mathsf R_j K|_{j+2,V}^2
 \le \frac{j^2(j+1)(j+2)}{\nu^6}\,|K|_{j,V}^2.
\]
这对尺寸一致，常数随阶数增长。二升四的平方常数为 \(48/\nu^6\)。真实 \(L^2(\mu)\) 的对应估计还涉及 Gram 矩阵。

## 下降与 (176) 的实际差额

以下配对公式在实对称系数上验证。用 \((\cdot,\cdot)_{j,V}\) 表示上面的阶乘系数内积。[SlotContraction](../../lean/SlabHeat3D/SlotContraction.lean) 构造其精确伴随 \(\mathsf R_j^*\)。先将三条位置腿按同一 \(i\) 收缩，写入动量列 \(i\)，再对称化并乘 \(-j(j+1)(j+2)\)。两阶的体积分母相同。

令 \(B\) 为 \(j+2\) 阶系数，写
\[
 p_{qq}^2(B)=V^{-1}\sum_{t,i,z}
 \left|\sum_{u,w}a_i(u)a_i(w)B_{uwzt}\right|^2 .
\]
[TwoPositionReturn](../../lean/SlabHeat3D/TwoPositionReturn.lean) 用第三条位置行的平方范数界得到
\[
 V^{-1}\sum_t|(\mathsf R_j^*B)_t|^2
 \le [j(j+1)(j+2)]^2\nu^{-2}\,p_{qq}^2(B).
\]
这是 (176) 中 \(p_2(B;0)\) 所含的一种读取。保留共同格点和全部剩余标签。这里使用不带阶乘的平方和。

记
\[
 \Delta_j(K,H)=V^{-1}\langle O_jK,O_jH\rangle_\mu-(K,H)_{j,V}.
\]
[SlotDescent](../../lean/SlabHeat3D/SlotDescent.lean) 将真实相邻分量的反伴随关系代入，得到 \(j\ge2\) 时的精确式
\[
 \frac{\langle O_jK,\Pi_j L O_{j+2}B+\epsilon O_j\mathsf R_j^*B\rangle_\mu}{V}
 =\epsilon\left(\Delta_j(K,\mathsf R_j^*B)
       -\Delta_{j+2}(\mathsf R_jK,B)\right).
\]
符号采用 \(L\) 和已含负号的 \(\mathsf R_j\)。只有控制两个真实度量偏差并把测试配对转成范数，才能给出真实下降的二阶余量。

对 \(j\ge4\) 及任意同阶候选 \(C\)，令 \(w=L O_jK\)。[SlotResidual](../../lean/SlabHeat3D/SlotResidual.lean) 在真实空间中证明
\[
 \|w-O_j C-\epsilon O_{j+2}\mathsf R_jK\|_\mu^2
 =\|\Pi_{j-2}w\|_\mu^2+\|\Pi_jw-O_j C\|_\mu^2 .
\]
两侧同时除以 \(V\) 即为归一平方形式。取 \(C=\mathsf C_jK\) 时，下降项已有[带静态假设的估计](SLOT_GRAM_RETURN.md)。仍须验证这些假设，并控制同阶真实生成元与谐系数演化之间的差。

## 直接在能量系数上求解 (214)

[RealSlotSums](../../lean/SlabHeat3D/RealSlotSums.lean) 和 [SlotFrame](../../lean/SlabHeat3D/SlotFrame.lean) 在整阶真实基中展开多项式及其生成元，证明换到下一基后的坐标向量恰等于 \(\epsilon\mathsf R_j\) 作用后再取坐标。[复坐标版本](../../lean/SlabHeat3D/ComplexSlotFrame.lean) 保留实虚两部分。

取 \(j_i=2(k+i)+4\)，首层驱动 \(f\) 连续，各层 \(D_i\) 是给定的时间无关实线性算子，作用于复系数。[SlotContinuity](../../lean/SlabHeat3D/SlotContinuity.lean) 和 [SlotDrive](../../lean/SlabHeat3D/SlotDrive.lean) 在系数空间逐层构造
\[
 h_0=f,\quad h_{i+1}=n\epsilon\mathsf R_{j_i}X_i,\qquad
 X_i(r)=\int_0^r e^{(r-t)D_i}h_i(t)\,dt.
\]
[SlotCurve](../../lean/SlabHeat3D/SlotCurve.lean) 和 [SlotTower](../../lean/SlabHeat3D/SlotTower.lean) 把这些解映到 \(Z_i=O_{j_i}X_i\)，证明导数、零初值和真实升阶驱动一致。这里直接合成 \(a_i=O_{j_i}D_i X_i\)，无需假设 \(D_i\) 在另一套基下的矩阵。论文取 \(D_i=nA_{{\rm dyn},[j_i]}-s_i I\)。

沿用[原穿越配对及分块](GRADED_TOWER.md)的 \(\mathcal F,L^-,L^0\)，[SlotIdentity](../../lean/SlabHeat3D/SlotIdentity.lean) 给出所有有限 \(m\ge0\) 的等式
\[
\begin{aligned}
0={}&\mathcal F(O_{j_0}f)-n\mathcal F(L^-Z_0)\\
 &+\sum_{i<m}\mathcal F(a_i-nL^0Z_i-nL^-Z_{i+1})\\
 &+\mathcal F(a_m-nL^0Z_m)
 -n\epsilon\mathcal F(O_{j_m+2}\mathsf R_{j_m}X_m).
\end{aligned}
\]
这包括单层和零耦合。指定同阶算子和输入的代入见下节。(215)、(220) 和 (221) 所需的增长阶尾已在下文验证。没有据此推出穿越极限或微观直流结论。⑥.7 累计漂移保持开放。

## R24 辅助传播与有限层代入

### 从原输入开始

按 [R24 §1](../rounds/ROUND24_DRESSED.md#L17-L28)，原层 $\ell\ge1$。Lean 用 $l=\ell-1$，新层 $i$ 的次数为 $2(l+i)+4=j_\ell+2i$。在 [start214](../../lean/SlabHeat3D/Tower214Seed.lean#L23) 中只沿次数相等搬运原系数，乘上时钟后得到完全相同的 Gibbs 观测量。输入允许 (211) 的两种末段权，可选作用输入多项式 $P_0$ 的逐腿和。[种子对称性](../../lean/SlabHeat3D/Tower214Seed.lean#L51)覆盖这四种组合，初始二次系数可取原文任一种。

按 [R24 §3](../rounds/ROUND24_DRESSED.md#L54-L74) [独立选择传播多项式](../../lean/SlabHeat3D/Tower214Product.lean#L47)。同一对实多项式给出所有裸周期板上至多 $\delta$ 的算子误差。开板范数界可依赖所选多项式。由 Hartree 解的横向平移不变性和非负平方根唯一性，平移保持能量根。两面摩擦只依赖纵坐标，所以[两个横向余弦平移](../../lean/SlabHeat3D/Tower214Shift.lean#L61)都与 $C^T$ 对易。按多项式结构归纳后，[开板上严格成立](../../lean/SlabHeat3D/Tower214Product.lean#L38)
$$
 A=C^T+\epsilon^2P,\qquad e^{tA}=U(t)e^{\epsilon^2tP}.
$$
推导没有使用开板 $P$ 的耗散性。

### 三角方程和导数

[同阶算子](../../lean/SlabHeat3D/Tower214System.lean#L20)为 $D_i=nA_{[j(i)]}-s_i I$，方括号对全部腿相加。$i\le K$ 时 $s_i=0$，其后为 $j(i)\exp(2(7/5)^{i-K-1})$。以 $gH$ 起步，后继驱动为 $n\epsilon\mathsf R Z_i$，真实升阶仍用原能量根的逆。每个有限前缀由零初值卷积给出。[首层和后继方程](../../lean/SlabHeat3D/Tower214System.lean#L63)保留原系数。由[置换对称性](../../lean/SlabHeat3D/Tower214Symmetry.lean#L42)，解始终是对称系数。

对 $g\in C_c^\infty(0,B)$，所有阶时间导数在零点消失。先用反向指数恢复零初值解，再对卷积求导。驱动在零点为零使导数仍有零初值。[沿升阶递推](../../lean/SlabHeat3D/Tower214Time.lean#L50)得到对每个 $m$，
$$
 \partial_r^m Z_i[g]=Z_i[\partial_r^m g].
$$
[负半轴上解恒为零](../../lean/SlabHeat3D/Tower214Micro.lean#L49)，对各阶导数同样适用。这给 (218) 所用的补零。时间平移误差还需统一的导数界。

### 微观时间和有限层配对

[逐腿乘积求导](../../lean/SlabHeat3D/Tower214Tensor.lean#L42)识别方括号生成元，再把[阻尼和时间换元](../../lean/SlabHeat3D/Tower214Flow.lean#L17)代入卷积。首层保留 $1/n$。后继层该因子与 $n\epsilon$ 中的 $n$ 抵消，得到 [R24 (216)](../../lean/SlabHeat3D/Tower214Product.lean#L59)
$$
 Z_{i+1}(r)=\epsilon\int_0^{nr}e^{-s_{i+1}t/n}
 (U(t)e^{\epsilon^2tP})^{\otimes j(i+1)}
 \mathsf R_{j(i)} Z_i(r-t/n)\,dt .
$$
乘积分解只在各次升阶之间使用，保留每次升阶的位置。

将这些系数代入[真实有限层恒等式](../../lean/SlabHeat3D/Tower214Physical.lean#L24)，等式中的源项正是 (211) 换权后的 $\mathcal F_{j_\ell}(gH)$。任意有限末层 $m$ 都保留首层下降、全部同阶与相邻下降、阻尼和末层升阶，末层没有来自下一层的下降。见 [R24 (221)](../rounds/ROUND24_DRESSED.md#L160-L174)。

(215)、(217)、(218) 第一式和 (219) 的证明见下文。(218) 后两式与 (220) 四式的实际代入见[生成元证明对照](GENERATOR_PARTS.md#r24-逐时能量与返回正号)。随尺寸选定末层后的误差与截断见下文。有限层等式本身没有给出 (211) 的消失。

## R24 局部矩阵与两腿偏移

[R24 §4 (215) 后第一段](../rounds/ROUND24_DRESSED.md#L83-L93) 在读取腿外侧乘固定多项式、换基和额外指数。以下估计先固定钉扎，再选多项式和缩放时间上界，常数对开板尺寸一致。没有要求开板上的 $P$ 耗散，也没有要求对逼近精度一致。

1. 在刚度的共同正谱区间上，[截断二项级数](../../lean/SlabHeat3D/Local215Series.lean#L15)得到误差 $Lq^m$，其中 $0<q<1$。取 $m$ 为两格点的板距离，次数小于 $m$ 的刚度多项式在该处为零，$m=0$ 时直接取零多项式。由谱误差得到[两个幂的共同指数衰减](../../lean/SlabHeat3D/Local215Roots.lean#L44)。
2. 用一半衰减率求[绝对行列和](../../lean/SlabHeat3D/Local215Distance.lean#L45)，带上两个分量、端面摩擦、横向平移和[两种换基](../../lean/SlabHeat3D/Local215Shift.lean#L45)。距离三角不等式给[乘积界](../../lean/SlabHeat3D/Local215Rows.lean#L85)，再对[指数级数](../../lean/SlabHeat3D/Local215Exp.lean#L27)逐项求和。[开板估计](../../lean/SlabHeat3D/Local215Board.lean#L38)可分别用于 $P$ 与 $P_0$，若多项式界为 $L$，则指数界为 $\exp(|v|L)$。
3. 对[真实偏移](../../lean/SlabHeat3D/Local215Offsets.lean#L18)，纵向用未绕回的差，横向各取一个最短代表。越界或重复代表的系数为零，小周期也只计算一次。权的绝对值有共同[可求和上界](../../lean/SlabHeat3D/Local215Offsets.lean#L54) $w(u)=C\exp(-r|u|_1)$。这允许系数依赖读取格点。由与谐传播的对易和两次换基，[单腿恒等式](../../lean/SlabHeat3D/Local215Read.lean#L50)只留下两个分量与偏移的和，谐时间恰为 $t+h$。没有跨越升阶算子交换。
4. 固定两处标记。若 $X$ 在 $t+h$ 的所有移动读取的体积归一范数至多 $D$，且 $t\ge0,\ \epsilon^2t\le B_*$，则在 $h$ 读取 $U_A(t)^{\otimes j}X$ 的同一范数至多
$$
 R^{j-2}\left(2\sum_{u\in\mathbb Z^3}w(u)\right)^2D .
$$
[两次求和](../../lean/SlabHeat3D/Local215Pair.lean#L52)对两个标记分别取偏移和分量。其余 $d=j-2$ 个标签[逐腿传播](../../lean/SlabHeat3D/Local215Transport.lean#L28)，每腿用谐收缩和额外指数的算子界。两侧均除以 $\sqrt V$。[最终估计](../../lean/SlabHeat3D/Local215Physical.lean#L13)先给出 $R,w$ 再量化尺寸、时长与次数。这里 $D$ 控制两条腿各自按格点置换的输入读取，沿用 (193) 的记号。[求和证明](../../lean/SlabHeat3D/Local215Cost.lean#L24)实际取的是原置换后接各自的固定平移。对 (216) 仍须由递推给出所需的 $D$，不能把它作为原模型的新假设。

三腿时间平方估计和全范数递推见下文。两腿读取还要在上一层保留 $t+h$，并追踪沿链的时间预算。

## R24 增长阶全范数

**机器已证 [R24 (215)](../rounds/ROUND24_DRESSED.md#L83-L107) 第一式。** [first215](../../lean/SlabHeat3D/Birth215Physical.lean#L29) 对每条允许序列、固定原层和固定多项式选出 $c\ge0$。对充分大的尺寸、任意频率、阻尼起点、层数 $k$ 及 $0\le r\le B$，
$$
 \frac{\|Z_k(r)\|_{\ell^2}}{\sqrt V}
 \le \exp(c(k+1)^6)\prod_{j=1}^k(1+s_j)^{-1/2}.
$$
空积为一。$k$ 可以随尺寸增长。左侧保留原系数范数，不含 $j!$。多项式精度改变时常数可以改变。

**把 (167) 用到三条新腿。** [R19 (167)](../rounds/ROUND19_FIRST_FULL_RETURN.md#L41-L47) 允许剩余标签的系数依赖时间。[谐估计](../../lean/SlabHeat3D/Birth215Base.lean#L45)先保留任意额外连续标量权。由 (214) 的对易分解，对每条新腿展开 $e^{\epsilon^2tP}$。第 $m$ 项把 $P^m$ 放到时间积分外，把 $(\epsilon^2t)^m/m!$ 乘进时间权。对 $n\epsilon^2\le b$ 及 $t\le Bn$，矩阵级数部分和逐元由 $e^{Bb\|P\|}$ 控制，可以[支配收敛](../../lean/SlabHeat3D/Birth215Limit.lean#L17)。[每腿求和](../../lean/SlabHeat3D/Birth215Turn.lean#L18)只付这个指数。[三腿结果](../../lean/SlabHeat3D/Birth215Flow.lean#L40)的其余标签仍可任意堆叠，因而还能用于两腿都旧的读取。

**代回 (216)。** 对其余 $d$ 条腿，[逐时估计](../../lean/SlabHeat3D/Birth215Tail.lean#L55)保留上一层在 $r-t/n$ 的动量切片，平方和由上一层全范数控制。乘上三腿费用得到 $e^{Bb\|P\|(d+3)}$。[真实升阶](../../lean/SlabHeat3D/Birth215Rise.lean#L49)的前后对称平均均收缩，另付升阶位置数 $d+1$。这里直接估计时间积分的范数，保留了阻尼的平方积分。

令 $I=\int_0^{nr} e^{-2s_k t/n}\,dt$。由 $I\le nr$ 和 $s_k I\le n$ 得
$$
 \epsilon\sqrt I\le\sqrt{b(B+1)}\,q_k .
$$
[阻尼证明](../../lean/SlabHeat3D/Birth215Damping.lean#L63)包含 $s_k=0$。[第零层](../../lean/SlabHeat3D/Birth215Start.lean#L55)由 $1/n$ 抵消积分时长的 $n$。[逐层代入](../../lean/SlabHeat3D/Birth215Step.lean#L40)留下每层的 $q_k$。对固定原层，位置数、每腿指数和时间常数的乘积由[原文的六次幂预算](../../lean/SlabHeat3D/Birth215Growth.lean#L12)吸收，$Q_k$ 原样保留。

**实际依赖。** [输入界](../../lean/SlabHeat3D/Birth215Inputs.lean#L28)调用 (211) 的两种源、末段三角权或纯相位、恒等或固定 $P_0$ 的逐腿和。传播多项式 $P$ 可独立选取。沿原序列用 (26) 在 $(2B+1)n$ 内的界和固定多项式范数界。对固定光滑紧支时间权的任意固定阶导数，可用 [state_time214](../../lean/SlabHeat3D/Tower214System.lean#L75) 换驱动后应用同一估计。

## R24 两腿读取递推

[R24 §4 (215)–(217)](../rounds/ROUND24_DRESSED.md#L83-L114) 的第二式只写了 $h=0$。归纳时要对 $0\le h\le (B-r)n$ 一起估计。令 $\delta(h)=(1+h)^{-1/13}$。[tower_marks215](../../lean/SlabHeat3D/Marks215Tower.lean#L28) 在原 (214) 三角演化上证明

$$
 \sqrt n\,p_e(Z_k(r);h)
 \le e^{c(k+1)^6}\frac{Q_k}{q_k}\delta(h).
$$

**适用条件。** 对单板给定比例、位置衰减、矩阵、时间驱动及初始全范数界，并要求初始历史在 $0\le h\le Bn$ 有 $\sqrt n\,p_e(H;h)\le D\delta(h)$。界对两个标记的位置、种类和格点置换同时成立。定理显式保留常数 $c$ 的初值与递推不等式，可在输入界统一后对两类费用取最大并使用 [allowance215](../../lean/SlabHeat3D/Birth215Growth.lean)。下节验证原序列上的这一步和初始读取条件。

1. [外侧矩阵](../../lean/SlabHeat3D/Marks215Outside.lean#L46)沿两条读取分别求和偏移。额外指数保持读取时长 $h$，完整传播把时长改为 $t+h$。其余腿按张量算子范数估计。
2. [触及新腿](../../lean/SlabHeat3D/Marks215Fresh.lean#L62)时，按 (177) 保留一条未读新腿的格点标签，用上一层全范数。时间界保留 $\int |w(t)|d(t+h)\,dt$，其中 $d$ 是原文可积衰减。
3. [两条都是旧腿](../../lean/SlabHeat3D/Marks215Old.lean#L56)时，先在上一层读取 $t+h$，保留全部三条新腿给 (167)。按[动量切片](../../lean/SlabHeat3D/Marks215Slice.lean#L41)求和后，上一层随时间变化的读取上界 $H_t$ 与阻尼一起留在 $\sqrt{\int(w(t)H_t)^2\,dt}$ 内。
4. [对称升阶](../../lean/SlabHeat3D/Marks215Rise.lean#L32)计入位置数，[代回 (216)](../../lean/SlabHeat3D/Marks215Step.lean#L35) 时按 $r-t/n$ 取上一层。[时间窗和阻尼](../../lean/SlabHeat3D/Marks215Clock.lean#L26)给出 $t+h\le (B-(r-t/n))n$、$q_{k+1}Q_k/q_k\le Q_k=Q_{k+1}/q_{k+1}$ 和 $q_0=1$。由此统一处理任意层数。
5. [第零层](../../lean/SlabHeat3D/Marks215Start.lean#L27)保留 $n^{-1}\int_0^{nr}\delta(t+h)\,dt$，归纳只用其上界 $B\delta(h)$。下节用前一式证明 (217)。

## R24 原历史与第零层极限

[physical217](../../lean/SlabHeat3D/Seed217Physical.lean#L22) 将上述递推代回 [R24 §4](../rounds/ROUND24_DRESSED.md#L79-L114) 的两个原源、两种末权和可选的固定多项式作用。在每条允许序列上，先固定原历史层、所选多项式和时间驱动，再选同一个 $c$ 和趋零函数 $a_n$。对充分大的板，同时对全部频率、截止 $K$、层 $k$、读取选择和 $0\le r\le B,\ 0\le h\le(B-r)n$ 成立

$$
 \begin{aligned}
 |Z_k(r)|_V &\le e^{c(k+1)^6}Q_k,\\
 \sqrt n\,p_e(Z_k(r);h)&\le e^{c(k+1)^6}(Q_k/q_k)(1+h)^{-1/13},\\
 \sqrt n\,p_e(Z_0(r);h)&\le a_n,\qquad a_n\longrightarrow0 .
 \end{aligned}
$$

取 $h=0$ 得 (215)，其中 $q_0=1$。第三行是 (217)。Lean 对两行各自的格点置换直接给界，[实际偏移读取](../../lean/SlabHeat3D/Read193Layout.lean#L81)额外删去越界项，仍服从同一界。

1. [逐路径读取](../../lean/SlabHeat3D/Seed215History.lean#L19)沿 [R22 (193)](../rounds/ROUND22_LOCAL_CONTACTS.md#L34-L42) 归纳。前面各窗用原权，最后一窗只用平方可积和模至多一。[求和与对称化](../../lean/SlabHeat3D/Seed215Sum.lean#L19)据此同时覆盖原末权和纯相位。原路径时长至多 $(B+1)n$，额外读取至多 $Bn$，全过程只用到 $(2B+1)n$ 的位置衰减。
2. [固定多项式作用](../../lean/SlabHeat3D/Seed215Leg.lean#L35)在自由腿付算子范数，在任一读取腿按分量和位移求和。[遍历实际作用位置](../../lean/SlabHeat3D/Seed215Action.lean#L23)后重新标记次数。结合端面和体内输入的二次张量界，[seed_reads215](../../lean/SlabHeat3D/Seed215Inputs.lean#L20)消去了上一节的初始读取前提。
3. [同一常数](../../lean/SlabHeat3D/Seed217Board.lean#L27)用两式初值和逐层费用各自的最大值选取，因而允许 $k$ 随尺寸增长。第零层另保留原平均，利用单调性将其界为固定常数乘
   $n^{-1}\int_0^{nB}(1+t)^{-1/13}\,dt$。
   [缩放到固定区间](../../lean/SlabHeat3D/Seed217Mean.lean#L14)后，除左端点外逐点趋零，由常数一支配。

## R24 第零层下降与谐作用

[原文 §1](../rounds/ROUND24_DRESSED.md#L15-L27) 固定 $n\epsilon^2\to\ell\in(0,\infty)$，沿用两个源、两种末权和可选的固定多项式 $P_0$。对支撑在 $(0,B)$ 内的固定光滑驱动，以下两条结论均已在这些输入上由 Lean 验证。

**时间范数。** [gradeH1218](../../lean/SlabHeat3D/Down218Time.lean#L18) 对次数 $j$ 的系数曲线使用
$$
 \|X\|_{H^1,j}^2=j!\int_0^B \bigl(|X(r)|_V^2+|X'(r)|_V^2\bigr)\,dr .
$$
两项的平方均除原体积 $V$。[时间求导](../../lean/SlabHeat3D/Down218Time.lean#L47)由 (214) 和驱动在零附近消失得到，再通过固定系数算子。因而对导数可用同一系统换驱动，时间范数中取的是实际输出曲线的导数。

**[(218) 第一式](../../lean/SlabHeat3D/Down218Physical.lean#L23)。** [下降算子](../../lean/SlabHeat3D/Down218Read.lean#L22)按 [R22 (195)](../rounds/ROUND22_LOCAL_CONTACTS.md#L72-L82) 读取三条位置腿，送回一条动量腿，对称化并乘正的 $j(j-1)(j-2)$。它在对称输入上等于已有的 `leadingReturn`。先用 [third_bound197](../../lean/SlabHeat3D/Return197Bound.lean#L53) 把第三次读取与送回的费用控制为固定常数，再用 (217) 控制同点前两腿。分别对驱动及其导数应用此界，在输出次数 $j-2$ 得
$$
 \sqrt n\,\|\mathsf D_j^\downarrow Z_0\|_{H^1,j-2}=o(1).
$$
[正穿越尺度](../../lean/SlabHeat3D/Down218Scale.lean#L12)给 $\sqrt n\,\epsilon\to\sqrt\ell>0$。因此给定任意 $\delta>0$，充分大的板上有 $\|\mathsf D_j^\downarrow Z_0\|_{H^1,j-2}\le\delta\epsilon$，对频率和截止一致。这里估计的是系数主项。转到 (220) 第一式还要处理真实 Gibbs 下降的 Gram 误差和源配对。

**[(219)](../../lean/SlabHeat3D/Harm219Physical.lean#L21)。** 固定保留层 $k$、截止 $K$ 和多项式。在 [(214) 的原方程](../../lean/SlabHeat3D/Harm219Equation.lean#L41) 中移项，令 $Y_k$ 为该层右端，得
$$
 n\mathsf C_j Z_k=Z_k'+s_kZ_k-Y_k-n\epsilon^2P_{[j]}Z_k .
$$
[逐层估计](../../lean/SlabHeat3D/Harm219Board.lean#L25)保留全部腿的和。由 (215)，初始驱动有界，正层的 $Y_k=n\epsilon\mathsf R Z_{k-1}$ 至多为 $O_k(\sqrt n)$，其余项有界。对驱动求导后同样成立。[逐时界](../../lean/SlabHeat3D/Harm219Point.lean#L20)及积分界给出
$$
 \|\mathsf C_j Z_k\|_{H^1,j}
 +\sup_{0\le r\le B}\bigl(|\mathsf C_j Z_k(r)|_V+
       |(\mathsf C_j Z_k)'(r)|_V\bigr)=O_k(n^{-1/2}).
$$
常数可依赖固定层和截止。(218) 第二式要逐时对函数和导数使用 (202)，(220) 的端面带比较还要将同一界代入 (204)。

## R24 含旧腿的两腿读取

[R24 §4 末段](../rounds/ROUND24_DRESSED.md#L114) 在 [§5 的 (218) 后两式](../rounds/ROUND24_DRESSED.md#L121-L136) 中使用。固定历史、层 $i$ 和截止 $K$，记 $j=2(l+i)+4$。在 (216) 中先保留升阶新生的三条位置腿为前三槽，其他槽称为旧腿。令 $Y_i$ 为[有序积分](../../lean/SlabHeat3D/Old218Piece.lean#L26)，其中保留阻尼、全部传播及 $Z_i(r-t/n)$ 的内层对称化。[还原下一层](../../lean/SlabHeat3D/Old218Piece.lean#L38) 给出
$$Z_{i+1}(r)=\epsilon\,(-j)\,\mathrm{Sym}\,Y_i(r).$$
因此要在外层对称化之前标记新旧槽。[时间求导](../../lean/SlabHeat3D/Old218Piece.lean#L63)使用零初值和 (214) 的卷积，把时间输入换成其导数。这里对有序积分本身求导，积分上限 $nr$ 随 $r$ 变化。

- **双旧腿。** [把标记传回上一层](../../lean/SlabHeat3D/Old218Both.lean#L28) 后读取延迟为 $t$。(215) 给出常数乘 $\Delta(t)/\sqrt n$，其中 $\Delta(t)=(1+t)^{-1/13}$。保留时间平方积分，由阻尼至多为一和 $\Delta^2\le\Delta$，[平方界](../../lean/SlabHeat3D/Old218Square.lean#L13) 归到 (217) 已证趋零的 $n^{-1}\int_0^{nB}\Delta(t)\,dt$。
- **一新一旧。** [先截时间](../../lean/SlabHeat3D/Old218Window.lean#L12)。尾部由 $d(t)=(1+t)^{-14/13}$ 控制。固定 $t$ 后用 (192) 的有限距离限制，旧腿和升阶动量组成上一层的一对读取。[传过外层矩阵](../../lean/SlabHeat3D/Old218Mixed.lean#L31) 后得到 $C(t,\delta)/\sqrt n+C'\delta$。[固定窗内用支配收敛](../../lean/SlabHeat3D/Old218Window.lean#L43)，允许 $nr$ 小于截点，且无需让有限距离常数对时间一致。由此得到[混合读取趋零](../../lean/SlabHeat3D/Old218Limit.lean#L12)。

[原输入结论](../../lean/SlabHeat3D/Old218Physical.lean#L91) 对端面和乘积两类输入、允许的历史和矩阵作用同时成立。若两标记中至少一个属于旧槽，则在零延迟下，$Y_i(r)$ 和 $Y_i'(r)$ 的读取长度除以体积平方根均为 $o(1)$，对 $0\le r\le B$、频率、标记位置、站点置换和两行类型一致。这里尚未乘外面的 $\epsilon$。尺寸起点可依赖层与截止，增长层仍使用 (215)。

## R24 三腿下降与固定时间积分

[R24 §5 (218) 第二式](../rounds/ROUND24_DRESSED.md#L121-L136) 调用 [R22 (197)](../rounds/ROUND22_LOCAL_CONTACTS.md#L109-L116)。固定 $l,i,K$，记 $j=2(l+i)+4$。下文 $D_n(t)$ 是 (216) 的完整单腿传播矩阵，$A_j(D,x)$ 是[全新腿返回作用](../../lean/SlabHeat3D/Triple218Action.lean#L22)，含输入的 $j$ 个微分位置。令
$$
 I_i(r)=\int_0^{nr} e^{-s_{i+1}t/n}
 A_j(D_n(t),Z_i(r-t/n))\,dt .
$$
[原输入上的结论](../../lean/SlabHeat3D/Triple218Physical.lean#L23) 为
$$
 \big\|\mathsf D^\downarrow_{j+2}Z_{i+1}
             +6\epsilon I_i\big\|_{H^1,j}=o(\epsilon).
$$
这里用输出次数 $j!$、体积归一和实际时间导数。尺寸起点对原文两类输入、允许的历史和频率一致，依赖固定层与截止。

1. [含旧腿的三腿下降](../../lean/SlabHeat3D/Triple218Old.lean#L28)按 (197) 换序。仅第三腿为旧腿时也能先取含旧腿的一对，再以一致代价读第三腿并送回动量行。固定次数下可对丢弃的置换求和。[有序积分导数](../../lean/SlabHeat3D/Triple218Integral.lean#L62)在整条实轴上成立，因此端点也使用实际导数。
2. 全新腿占 $3!(j-1)!/(j+2)!$。乘下降系数 $(j+2)(j+1)j$ 得 $6$，前一次升阶贡献负号和 $\epsilon$。[带符号的等式和误差界](../../lean/SlabHeat3D/Triple218Six.lean#L47)把 $j$ 留在 $A_j$ 中。[共同站点的三次方](../../lean/SlabHeat3D/Triple218Action.lean#L27)保留其余各腿同一时刻的传播。
3. [两条新腿给出的衰减](../../lean/SlabHeat3D/Triple218Decay.lean#L36)控制长时间尾。记 $\Delta(T)=(1+T)^{-1/13}$。先将时间截到 $T$ 并去掉标量阻尼，[误差界](../../lean/SlabHeat3D/Triple218Window.lean#L61)为常数乘 $\Delta(T)+s_{i+1}T/n$。若 $nr<T$，超出部分由负时间零延拓消去。
4. 在 $T\le Bn$ 上，[固定输入时刻](../../lean/SlabHeat3D/Triple218Fixed.lean#L32)另付常数乘 $T/n$。对导数使用同一论证，输入换成时间导数，所需的再一次导数仍由 (214)、(215) 控制。

具体地，设 $J_{i,T}(x)=\int_0^T A_j(D_n(t),x)\,dt$。[统一结论](../../lean/SlabHeat3D/Triple218Freeze.lean#L45)是对每个精度，先取充分大的固定 $T$，再取充分大的尺寸，以下两项在 $0\le r\le B$ 上同时小于等于该精度
$$
 |I_i(r)-J_{i,T}(Z_i(r))|_V,\qquad
 |I_i'(r)-J_{i,T}(Z_i'(r))|_V .
$$
这里标量阻尼和平移误差可以分别估计，完整矩阵一直保留到固定窗。

## R24 完整返回算子

[R24 §5 (218) 第二式](../rounds/ROUND24_DRESSED.md#L116-L136)已由 [second218](../../lean/SlabHeat3D/Ret218Physical.lean#L24) 验证。对固定历史层 $l$、辅助层 $i$ 和截止 $K$，令 $j=2(l+i)+4$。沿原允许序列，对每个 $\delta>0$，充分大的尺寸同时满足
$$
 \left\|\mathsf D^\downarrow_{j+2} Z_{i+1}
       +\epsilon (T_{\rm ret})_{[j]} Z_i\right\|_{H^1,j}
 \le \delta\epsilon,\qquad
 T_{\rm ret}=6\int_0^{(2B+1)n} K(t)U(t)^*\,dt .
$$
这里 $\mathsf D^\downarrow$ 是 (195) 的正号系数下降，$U$ 是开板谐传播。尺寸起点在物理频率、端面或乘积输入、允许的历史选择之前。范数平方按输出次数乘 $j!$，除以体积，对曲线与实际一阶导数的系数平方和在 $[0,B]$ 上积分。上式直接与 $\delta\epsilon$ 比较，无须除以可能为零的 $\epsilon$。

1. 在上节选定的固定窗 $0\le t\le T$ 上，按 (216) 分解完整传播。[对小矩阵的整层张量幂求导](../../lean/SlabHeat3D/Ret218Move.lean#L21)，参数从零走到 $\epsilon^2t$。先用[升阶和三腿返回的一致界](../../lean/SlabHeat3D/Ret218Ends.lean#L51)，再由 (215) 控制输入，得到[逐时替换误差](../../lean/SlabHeat3D/Ret218Matrix.lean#L32)至多为固定常数乘 $\epsilon^2T$。常数保留次数与所选多项式的依赖。
2. 对纯谐传播使用 (197) 的[精确作用](../../lean/SlabHeat3D/Triple218Action.lean#L43)。(215) 和 (219) 给出 $\lvert Z_i\rvert_V\le b$ 和 $\lvert\mathsf C_jZ_i\rvert_V\le b/\sqrt n$。这正好允许在 [R23 (202)](../rounds/ROUND23_ONE_LEG.md#L28-L32) 的有限时间估计中把辅助频移取零，[原输入频率仍任意](../../lean/SlabHeat3D/Ret218Input.lean#L23)。[逐腿应用 (202)](../../lean/SlabHeat3D/Ret218Adjoint.lean#L20)后，剩余腿传播换成所选单腿的伴随，得到 $K(t)U(t)^*$。
3. 由核的可积界，[恢复到原上限](../../lean/SlabHeat3D/Ret218Integral.lean#L45)时尾误差至多为常数乘 $(1+T)^{-1/13}$。[先选充分大的固定截点，再取尺寸极限](../../lean/SlabHeat3D/Ret218Limit.lean#L35)。核界只在原开板时间范围内使用。
4. 把[返回积分比较](../../lean/SlabHeat3D/Ret218Input.lean#L50)与 (197) 的含旧腿误差相加。对时间输入及其导数分别代入，再用[实际误差的导数恒等式](../../lean/SlabHeat3D/Ret218Point.lean#L22)和阶乘范数收尾。全新腿系数 $6$ 已计入 $T_{\rm ret}$。

[返回矩阵的算子范数](../../lean/SlabHeat3D/Ret218Norm.lean#L27)对尺寸一致有界。下游 (220) 要用的 $6K_q-T_{\rm ret}$ [恰等于](../../lean/SlabHeat3D/Ret218Norm.lean#L21) R23 的 `localMatrix203` 在参数 $2B$ 处的值。该等式保留了积分上限。[(218) 第三式](GENERATOR_PARTS.md#r24-两新腿的完整配对)已将 (213) 第二式用于两新腿，完成全部固定层的真实同阶配对极限。[(220) 首式与相邻下降项](GENERATOR_PARTS.md#r24-真实下降配对)已证。[(220) 第二式的开板配对](GENERATOR_PARTS.md#r24-同阶展开与开板配对)已合并真实同阶与下降项。替换为周期乘子后得到[(220) 完整第二式](../../lean/SlabHeat3D/Same220Second.lean#L21)。[(220) 逐时能量两式](GENERATOR_PARTS.md#r24-逐时能量与返回正号)也已对实际层及其导数验证。这四式只需在固定层调用，截断依据如下。

## R24 增长末层与截断

[R24 §6 (221)](../rounds/ROUND24_DRESSED.md#L161-L180) 中有两个不同的层号。实际构造到随尺寸增长的 $m_n$。应用 (220) 时只保留 $0\le i<J$，其中 $J$ 在尺寸极限前固定。下面的估计均允许依赖固定的 $K,P,P_0$、原层和驱动。

**原截层。** [最小整数](../../lean/SlabHeat3D/GrowingCutoff.lean#L41)与 R21 相同，满足
$2\sum_{h<h_n}\rho^h\ge(3/2)\log n$，$\rho=7/5$。
[实际末层](../../lean/SlabHeat3D/Tail221Cut.lean#L16)为 $m_n=K+h_n$。前 $K$ 个因子为一，此后 $q_{K+h+1}\le e^{-\rho^h}$，故 [$Q_{m_n}\le n^{-3/4}$](../../lean/SlabHeat3D/Tail221Cut.lean#L50)。由[增长界](../../lean/SlabHeat3D/CutoffGrowth.lean#L16)，$m_n=O_K(\log\log n)$，任意固定次数的多项式都是 $o(\log n)$。

**原归一化和末次升阶。** [整块矩阵预算](../../lean/SlabHeat3D/Tail221Degree.lean#L16)一次覆盖到 $2(l+m_n)+6$，包括两条新腿。对实际 $Z_i,Z_i'$，[共同使用 (215)](../../lean/SlabHeat3D/Tail221States.lean#L21)，再将真实升阶和输出阶乘代入 [(212)](../../lean/SlabHeat3D/Tail221Read.lean#L25)。$n\epsilon\le H\sqrt n$，固定常数与阶乘由六次幂吸收。[末项界](../../lean/SlabHeat3D/Tail221Discount.lean#L42)为
$$
 \sqrt n\,e^{C(m_n+2)^6}Q_{m_n}\le n^{-1/4+o(1)}\longrightarrow0 .
$$
[真实末项](../../lean/SlabHeat3D/Tail221Terminal.lean#L22)保留原时钟、Gibbs 观测量和 $n\epsilon$。将它与 (220) 首式一起代回[有限层恒等式](../../lean/SlabHeat3D/Tower214Physical.lean#L24)，得到[去掉两端外向项的等式误差](../../lean/SlabHeat3D/Tail221Balance.lean#L23)。此时 $m_n$ 层仍没有来自更高层的下降。

**逐项可求和。** 对 (176) 的完整误差取[真实正交投影](../../lean/SlabHeat3D/Tail221Projection.lean#L24)，升阶在两个投影中均精确消失。[(215) 的两腿读取](../../lean/SlabHeat3D/Tail221Error.lean#L35)保留 $\sqrt n$，与 $n\epsilon$ 合并。由[逐时估计](../../lean/SlabHeat3D/Tail221Point.lean#L28)和 [(212) 的实际调用](../../lean/SlabHeat3D/Tail221Board.lean#L26)，按输入层 $i$ 分别控制含阻尼的同阶差和向下作用。两项都由下式的固定常数倍控制。
$$
 e^{C(i+2)^6}\left(Q_i/q_i+Q_i+s_i Q_i\right).
$$
其中多项式作用和阻尼各自计费，见[费用展开](../../lean/SlabHeat3D/Tail221Blocks.lean#L36)。对 $i=K+h+1$，[阻尼权重](../../lean/SlabHeat3D/Tail221Weights.lean#L16)至多为
$\sqrt{j(i)}\exp(\rho^h-\sum_{r<h}\rho^r)$。因 $\rho=7/5$，指数恰为 $(5-3\rho^h)/2$。沿用 R21 的几何级数比较，得到[可求和性](../../lean/SlabHeat3D/Tail221Price.lean#L102)。[实际两项的共同界](../../lean/SlabHeat3D/Tail221Bounds.lean#L22)先于板尺寸、频率和输入选择。

**代回原式。** 记 $S_i$ 为含阻尼的同阶差，$D_i$ 为乘 $n$ 后的下降，均按输入层编号，见[原投影定义](../../lean/SlabHeat3D/Tail221Frame.lean#L29)。[截断证明](../../lean/SlabHeat3D/Tail221Truncate.lean#L15)将被舍弃的普通层按 $d_i+d_{i+1}$ 控制，最后一层只付 $d_{m_n}$。于是对每个 $t>0$，所有充分大的 $J$，再对充分大的 $n$，[真实结论](../../lean/SlabHeat3D/Tail221Physical.lean#L23)给出
$$
 \left|\mathcal F_{j_l}(wH)+\sum_{i<J}\mathcal F(S_i-D_{i+1})\right|\le t .
$$
这一步对两族实际输入、两种末权、可选的 $P_0$ 作用和频率一致。每个保留层都有下一层下降项，正好可用 (220) 第二式。下节用 (173) 和 (212) 控制保留层。上面的粗界依赖固定辅助参数，只用于允许截断。

## R24 共同子列与上极限

[R24 §6 (222)](../rounds/ROUND24_DRESSED.md#L182-L197) 的 [Lean 结论](../../lean/SlabHeat3D/Limit222Physical.lean#L25) 对任意[实际输入序列](../../lean/SlabHeat3D/Limit222Input.lean#L32)成立。频率、两族输入、末权和是否作用输入多项式都可随板变化。固定 $K$ 和满足周期算子误差 $\delta$ 的辅助多项式。对每个 $\delta>0$，[周期逼近](../../lean/SlabHeat3D/Poly211Grid.lean#L96)已给出这种多项式。为使序列在所有尺寸有定义，根矩阵在小量条件尚未成立的有限前段可填零。所有读数估计只用最终成立的原条件。

1. [加权积分](../../lean/SlabHeat3D/Limit222Energy.lean#L25)同时含 $Z_i$ 和实际时间导数 $Z'_i$。损失中保留 $\ell$、单腿损失和原阶乘内积。原文的 $a$ 在代码中写作 $\alpha$。由 (212) 与 (173) 的上界，配合权重比较，[读数界](../../lean/SlabHeat3D/Limit222Clock.lean#L31)可取 $C_B=\sqrt{2(2+2B^2)}$，另乘 $e^{aB}$。小量条件的尺寸起点仍依赖层号。
2. [逐层代入](../../lean/SlabHeat3D/Limit222Row.lean#L34) (220) 第二式时恢复阻尼。周期误差对 $j(i)=2(l+i)+4$ 条腿付 $\ell\delta j(i)$。在 (221) 保留 $i<J$ 和对应的下一层下降，[有限和](../../lean/SlabHeat3D/Limit222Finite.lean#L35)的误差可任意小，先定足够大的 $J$ 再增大尺寸。
3. [固定层界](../../lean/SlabHeat3D/Limit222Bounds.lean#L22)来自 (215) 及导数式，乘费用后用于范数的控制列[可求和](../../lean/SlabHeat3D/Limit222Summable.lean#L23)。先取实现上极限的子列，再为所有层的范数和损失[同时抽取](../../lean/SlabHeat3D/Limit222Extract.lean#L27)。沿这条子列先取有限和极限，再[撤截断](../../lean/SlabHeat3D/Limit222Series.lean#L15)，得到
$$
 \limsup_n |\mathcal F_{j_l}(wH)|
 \le C_B e^{aB}\sum_{i\ge0}(s_i+\ell\delta j(i))N_i.
$$
这里 $N_i^2,L_i$ 是同一子列上两项积分的极限。依赖 $K,P$ 的粗界只用于取极限和可求和性。下节沿用同一组 $N_i,L_i$，验证相邻层传递。

## R24 相邻层能量传递

[R24 §7 (223)](../rounds/ROUND24_DRESSED.md#L199-L210) 用在 (224) 的正层源项。以下 $i\ge0$ 表示前一层，$j=j(i)=2(l+i)+4$。写 $E_j$ 为含 $j!$ 和每体积归一化的实内积。保持原文的 $b=n\epsilon^2$。

**精确伴随。** 对称系数 $x,y$ 分别有 $j,j+2$ 条腿。[阶乘配对](../../lean/SlabHeat3D/FactorialReturn.lean#L48)含上下层阶乘之比。[R22 (195)](../rounds/ROUND22_LOCAL_CONTACTS.md#L74-L82) 中下降取正号，因此[带符号的返回](../../lean/SlabHeat3D/Down195Column.lean#L38)等于负下降。两边各有两个 $V^{-1/2}$，取实部后得到[精确等式](../../lean/SlabHeat3D/Transfer223Adjoint.lean#L34)
$$
 E_{j+2}(y,\mathsf R_j x)=-E_j(x,\mathsf D^\downarrow_{j+2}y).
$$
这里的伴随只作用于 (214) 系数方程。(220) 中的真实 Gibbs 下降配对继续用原来的 Gram 估计。

**两个误差。** 取 $x=Z_i(r),y=Z_{i+1}(r)$。[沿用 (218) 的逐时估计](../../lean/SlabHeat3D/Transfer223Descent.lean#L23)，将[含旧腿项](../../lean/SlabHeat3D/Old218Physical.lean#L20)与[全新腿积分](../../lean/SlabHeat3D/Ret218Input.lean#L50)代回[原下降余项](../../lean/SlabHeat3D/Ret218Point.lean#L31)。任给 $d>0$，充分大尺寸时
$$
 |\mathsf D^\downarrow_{j+2}y+\epsilon(T_{\rm ret})_{[j]}x|_V\le\epsilon d.
$$
故若 $|x|_V\le C_i$，乘 $n\epsilon$ 后从升阶配对到 $bE_j(x,(T_{\rm ret})_{[j]}x)$ 的误差至多 $b j! C_i d$。再用 [(220) 第三式](../../lean/SlabHeat3D/Energy220Physical.lean#L21)换成 $bE_j(x,\Lambda_{[j]}x)$。[合并估计](../../lean/SlabHeat3D/Transfer223Pair.lean#L45)将层号相关的粗界全部留在趋零误差中。到加权极限时用返回算子的一致界和 $b\to\ell$ 换系数。

**时间导数与同一子列。** 对 $w'$ 应用同一步，并用 (214) 轨道的导数恒等式。[逐时结论](../../lean/SlabHeat3D/Transfer223Time.lean#L31)同时控制两对实际轨道，在 $[0,B]$ 上一致。两项误差各至多 $t$ 时，乘 $e^{-2ar}$ 后的[积分误差](../../lean/SlabHeat3D/Transfer223Integral.lean#L36)至多 $2Bt$。因此在整条尺寸序列上，[下一层加权源项减前一层加权损失](../../lean/SlabHeat3D/Transfer223Limit.lean#L22)趋零。沿 [(222)](../../lean/SlabHeat3D/Limit222Physical.lean#L25) 已选子列，[两者极限同为 $L_i$](../../lean/SlabHeat3D/Transfer223Physical.lean#L23)。

这给出 [(224)](../rounds/ROUND24_DRESSED.md#L212-L223) 中 $k=i+1$ 的右端。下节补齐左端、零层源项与单腿损失上下界。

## R24 加权能量与相邻层递推

[R24 §7 (224)–(225)](../rounds/ROUND24_DRESSED.md#L212-L230) 需要同一组 $N_i,L_i$ 同时控制原读数与相邻层费用。下面 $a$ 是时间权，$b=n\epsilon^2$，$j=j(i)=2(l+i)+4$，$\Lambda$ 是符号 $\lambda$ 的周期板算子。

**单腿常数。** [周期乘子](../../lean/SlabHeat3D/Balance224Grid.lean#L43)在两个极化上都是同一个非负实标量。取 $r=\|\lambda\|_\infty/2$，由网格 Parseval 得 $\|\Lambda-rI\|\le r$。将这个区间逐腿代入[阶乘实内积](../../lean/SlabHeat3D/Balance224Leg.lean#L39)，对状态和导数一起[加权积分](../../lean/SlabHeat3D/Balance224Rates.lean#L54)，得到 $0\le L_i\le c j N_i^2$ 所需的有限尺寸界，$c=\ell\|\lambda\|_\infty$。原 (208) 严格正下界保证 $c>0$。

**能量积分。** 在 [(214)](../../lean/SlabHeat3D/Tower214System.lean#L63) 及其导数式上，分别积分 $e^{-2ar}\|Y\|_j^2/2$ 的导数。[初值为零且终值非负](../../lean/SlabHeat3D/Balance224Clock.lean#L27)。谐项逐腿为负的端面平方和，见[耗散](../../lean/SlabHeat3D/Balance224Leg.lean#L28)。代入 [(220) 第四式](../../lean/SlabHeat3D/Energy220Physical.lean#L48)，若其逐时容差为 $t$，记 $M_{n,i},D_{n,i}$ 为 (222) 中趋于 $N_i^2,L_i$ 的两个积分，$F_{n,i}$ 为加权源项，则[有限板不等式](../../lean/SlabHeat3D/Balance224Finite.lean#L37)为
$$
 (a+s_i-b\delta j)M_{n,i}+(b/\ell)D_{n,i}
 \le F_{n,i}+2btB.
$$
$D_{n,i}$ 定义中已含 $\ell$。先沿原子列令 $b\to\ell$，再[消去 $t$](../../lean/SlabHeat3D/Balance224Limit.lean#L15)。尺寸起点可依赖层号与辅助参数。

**两个源项。** 正层沿用 [(223)](../../lean/SlabHeat3D/Transfer223Physical.lean#L23)，$F_{n,i+1}\to L_i$。零层用[原输入界](../../lean/SlabHeat3D/Birth215Inputs.lean#L28) $|H|_V\le R$，对 $wH,w'H$ 作[积分 Cauchy–Schwarz](../../lean/SlabHeat3D/Balance224Seed.lean#L38)。于是 $F_{n,0}\le C\sqrt{M_{n,0}}$，其中
$$
 C^2=j(0)!\,R^2\int_0^B(|w|^2+|w'|^2)\,dr .
$$
[(224) 完整结论](../../lean/SlabHeat3D/Balance224Physical.lean#L25) 在选择 $K$、辅助多项式、时间权和精度之前固定 $C$。输入多项式 $P_0$ 仍可影响 $R$。这正是后续先撤辅助多项式所需的次序。

**递推。** 固定 $a>0$。[选择精度](../../lean/SlabHeat3D/Balance225Choice.lean#L15)时，前段只需检查 $j(K)$，后段用 $s_i\ge j(i)$，故可同时满足 $\delta\le(K+1)^{-2}$ 和 $\ell\delta j(i)\le(a+s_i)/2$。调用[同一周期逼近](../../lean/SlabHeat3D/Poly211Grid.lean#L96)。由 (224) 得 $N_0\le2C/a$ 和 $L_0\le2C^2/a$。对 $i>0$，将 $N_i^2\ge L_i/(c j(i))$ 代回得到 [(225) 的两条递推](../../lean/SlabHeat3D/Balance225Physical.lean#L25)
$$
 L_i\le\frac{L_{i-1}}{1+(a+s_i)/(2c j(i))},\qquad
 N_i^2\le\frac{2L_{i-1}}{a+s_i}.
$$
同一结论保留 (222) 的原读数上极限及其可求和界。逐个固定 $K$ 的可求和性只允许在该 $K$ 下求和。下面给出撤去 $K$ 所需的一致界。

## R24 撤去截层与恢复源配对

按 [§7 从 (225) 到 (226)](../rounds/ROUND24_DRESSED.md#L231-L246)，固定 $a>40c+1$。原层编号从一开始，Lean 的参数 $l$ 从零开始，故第 $i$ 个相对层的次数为 $2(l+i)+4$。

1. **前段乘积。** 写 $A=a/(4c)$、$t=i+1$、$d=l+2$。[对数估计](../../lean/SlabHeat3D/Decay226Log.lean#L18)只取原展开中所需的一侧，
   $$10\log((t+1)/t)\le\log(1+A/(t+d))+A(d+A)/t^2.$$
   平方余项可求和。[乘回 (225)](../../lean/SlabHeat3D/Decay226Product.lean#L18) 得 $L_i(1+i)^{10}\le D$，对所有 $i\le K$ 成立。第二条递推给出 $N_{i+1}\le C/(1+i)^5$（$i<K$）。连同统一的 $N_0$ 界，[前段费用](../../lean/SlabHeat3D/Decay226Prefix.lean#L18)至多 $C\delta$。
2. **后段尾和。** [迭代阻尼](../../lean/SlabHeat3D/Decay226Damped.lean#L36)保留 $\sqrt{L_K}$ 和逐层指数。对 $K+h$ 层（$h\ge1$），先以 $C\sqrt{s_{K+h}L_{K+h-1}}$ 控制该项，再从次数中提出 $\sqrt{K+1}$。余下的几何因子与 $\sqrt{1+h}$ 由 §6 同一可求和指数控制。[式 (226)](../../lean/SlabHeat3D/Decay226Tail.lean#L45)因此给出从 $K+1$ 起的全尾界 $C\sqrt{(K+1)L_K}$。
3. **撤去截层。** 取 $\delta\le(K+1)^{-2}$，[两段相加](../../lean/SlabHeat3D/Decay226Cost.lean#L19)至多 $C/(K+1)^2$。常数与 $K$、辅助周期多项式和子列无关。用 (221) 的有限截断给出[最终有界性](../../lean/SlabHeat3D/Decay226Bound.lean#L23)，从而可使用实数上极限。固定 $a,B$，保留 $e^{aB}$。即使各层极限量随 $K$ 改变，(222) 左侧仍为同一读数。[令 $K\to\infty$](../../lean/SlabHeat3D/Decay226Physical.lean#L24)得到原光滑测试读数趋零。
4. **恢复 [(211)](../rounds/ROUND24_DRESSED.md#L19-L25)。** 若任意大的板上仍有超出精度的输入，[逐板选出](../../lean/SlabHeat3D/Decay226Select.lean#L15)即与上一步矛盾。用 [§2 时间和 §1 输入逼近的误差界](../../lean/SlabHeat3D/Clock211Physical.lean#L24)撤去精度。[真实配对](../../lean/SlabHeat3D/Decay226Source.lean#L26)取时间 $Bn$、频率 $\eta/n$，同时覆盖端面与乘积输入、末段三角权与纯相位、原张量与真实 $D_{[j_l]}$ 逐腿作用之和。每个固定层、固定 $\eta$ 有共同尺寸起点，未得对频率一致的趋零。

[§8](../rounds/ROUND24_DRESSED.md#L248-L259) 调用 (211) 时还要带回系数和时钟权，用频率支配通过积分。原中窗左端与这里的逼近精度各自独立。(227) 尚未在 Lean 中得到。
