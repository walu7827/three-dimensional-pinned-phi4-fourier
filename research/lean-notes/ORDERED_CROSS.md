# 首轮式 (7) 在原有序时间域上的消失

[第四轮式 (27)](../rounds/ROUND4_REFLECTED_PROPAGATION.md) 对[首轮式 (7)](../rounds/ROUND1_CROSSING.md) 写出的交叉配对积分已在 Lean 中证明。取原两端符号、单位浴摩擦、键系数 \(g=1\)、固定 \(\nu>0\)、\(0<\delta\le B\)、\(1\le n\le AM,\ M>0\)。令 \(G(u)\) 为 (7)，
\[
 X=\int_{z\delta n}^{zBn}v e^{-v}\int_0^{v/z}
       (1-u/(v/z))G(u)\,du\,dv .
\]
[ordered_decay](../../lean/SlabHeat3D/OrderedDecay.lean) 先选 \(E,C>0,\ 3E<\nu^4\)，再对全部上述尺寸、\(0\le\epsilon\le E,\ z>0\) 给出
\[
 |X|\le C\epsilon^4(n+1)n^{5/6},\qquad
 \epsilon^2n\le D\ \Longrightarrow\
 |X|\le 2CD^2 n^{-1/6}.
\]
这里 \(D\) 表示动力学厚度的上界。首轮用同一字母表示的面积在本页始终写成 \(M^2\)。

同文件的 ordered_vanishes 对任意趋于无穷的板厚、最终满足比例条件的横向尺寸、最终非负的耦合，以及 \(\epsilon^2n\to\ell>0,\ z=\alpha\epsilon^2,\ \alpha>0\)，证明任给正误差后，实际 Hartree 正根的构造条件最终成立且 \(|X|\) 小于该误差。它也同时控制所有可测的时间截取，允许截取随样品变化。没有要求在序列初段构造未必存在的正根。

## 从原两个时间单形出发

[OrderedPair](../../lean/SlabHeat3D/OrderedPair.lean) 的 orderedChain 取首轮 (6) 的三段传播，全部用实际有限板。元组按 \((i,i',j,j',p,o)\) 排列。两条轨道共用发送端口 \(p\) 和接收端口 \(o\)。orderedTerm 乘入同一对端口的左右符号及
\(H_{ij'}(r_1-r'_2)^2 H_{ji'}(r_2-r'_1)^2\)。
pair_at_times 逐项证明它们的和等于[带号收缩](SIGNED_CROSS.md)的零频密度。

[OriginalGraph](../../lean/SlabHeat3D/OriginalGraph.lean) 的 orderedGraph 是实数。它将有限和放在积分外，乘 \(4(3\epsilon)^4/(2M^2)\)，在
\(0<r_1<r_2<u,\ 0<r'_1<r'_2<u\) 上用四维乘积 Lebesgue 测度。[TrackCompact](../../lean/SlabHeat3D/TrackCompact.lean) 用零时刻能量坐标行的内积对称性拼合正负时差。各项在有界闭盒上连续，因此开单形上可积。加入 \(0<u<T\) 和记录权后，五维密度也可积。graph_sum、order_slice 和 record_order_integral 分别核对求和、实复嵌入、固定总时间的截面和记录积分。record_integrable 给出记录内可积性。

## 五维保测换元

[第三轮](../rounds/ROUND3_RECEIVER_PAIR.md) 用 \(x=r_1-r'_2,\ y=r_2-r'_1,\ d=r_1-r'_1\)，以及首段共同时间 \(e\) 和末段共同时间 \(h\)。令 \(r=d_+,\ s=(-d)_+\)，\(c=\max(r+y-d,s+d-x)\)。[fromLag](../../lean/SlabHeat3D/OrderedClock.lean) 取
\[
 r_1=e+r,\quad r'_1=e+s,\quad
 r_2=r_1+y-d,\quad r'_2=r'_1+d-x,\quad u=e+c+h.
\]
[ClockShear](../../lean/SlabHeat3D/ClockShear.lean) 在乘积测度上逐坐标平移、反射和交换。固定其他坐标即可平移任意可测的量。依次形成 \(r'_2=e+r-x,\ r_2=e+s+y,\ r'_1,\ r_1,\ u=\max(r_2,r'_2)+h\)，再按原积分排列。clock_preserving 证明整张映射推前 Lebesgue 测度仍是 Lebesgue 测度。这直接覆盖两次取最大值的分界。

[ClockDomain](../../lean/SlabHeat3D/ClockDomain.lean) 证明原严格有序域的原像恰为
\(x<d<y,\ e,h>0,\ e+c+h<T\)。
若 \(T\le L\)，这已强制 \(-L<x<y<L\)。[ClockPullback](../../lean/SlabHeat3D/ClockPullback.lean) 将原记录权连同域外零值一起对回三角窗，得到逐点等式。[LagFubini](../../lean/SlabHeat3D/LagFubini.lean) 在已证全空间可积后逐次应用 Fubini，用单点零测度从开区间接到区间积分。[original_record_eq 和 original_middle_eq](../../lean/SlabHeat3D/OrderedWindow.lean) 分别把原记录和整个中窗接回时差坐标。外窗在 \(0<a\le b\le Lz\) 上可积。

## 可测截取和常数

[RestrictedGraph](../../lean/SlabHeat3D/RestrictedGraph.lean) 对原五时间空间中的任意固定可测集 \(S\) 定义 restrictedMiddle，并证明记录积分对时长可测。取全集恢复原实数积分。给定时差平面的可测集，lagCut 直接取两个原时差的原像，lag_cut_exact 核对次序和符号。

[AbsoluteTriangle](../../lean/SlabHeat3D/AbsoluteTriangle.lean) 在完整格点求和后取模，利用原五维绝对可积性及双半轴绝对积分界。[ClosedLagCut](../../lean/SlabHeat3D/ClosedLagCut.lean) 用乘积投影证明 \(x,y=\pm L\) 各边界为零测集，包括 \(L=0\)。[RestrictedBound](../../lean/SlabHeat3D/RestrictedBound.lean) 因而证明第三轮 (21)
\[
 |X_S|\le \frac{162\epsilon^4(n+1)}{4\nu^4}
    \int_{-L}^{L}\int_x^L (y-x)b_n(|x|)b_n(|y|)\,dy\,dx .
\]
当 \(b/z\le L\) 时可任取 \(S\)。更短的 \(L\ge0\) 同样适用于包含在闭截取 \(|x|,|y|\le L\) 内的 \(S\)。该有限板估计允许 \(g\ge0\)，要求 \(3\epsilon<\nu^4\)。截取作用于整张带号和，不允许分别改动各个格点项的符号。

[OrderedScale](../../lean/SlabHeat3D/OrderedScale.lean) 给出 (22) 的矩上界，随后在 \(g=1\) 代入[已证开板色散](SLAB_DISPERSION.md)得到两级界。两端原符号的情形直接成立。带筛选的具体接收投影需要另外验证其收缩和原图表示。

## 证明边界

这里从写明的 (7) 出发，已验证其完整带号积分的估计。[物理命题核对](../../lean/PhysicalStatementChecks.lean) 分别展开实际传播列、两条开放时间单形、系数、闭截取和动力学极限。[共同高斯律与联合矩](GAUSSIAN_CROSS.md)已在原协方差上证明配对重数，并定位同次序两泡、同轨两泡和三个环。[指定布朗驱动的位置场](BROWNIAN_FIELD.md)已验证同一联合律及内部时间积分交换。[同浴物理参考解](REFERENCE_RECORD.md)已核对相空间方程和初态。[首轮 (5) 的真实变分](MOMENTUM_RESPONSE.md)已接回净热响应。[由真实变分推出 (6)](ORDERED_INSERTION.md)后，原净热与保留其余全部项的读数之差正是上述积分的负值。还需处理非高斯差和更深的余项。第三轮 (17) 的独立频率公式也待核对。单个交叉图消失尚不能推出真实净热的穿越极限、直流输运或后续至⑥.6 的全部结论。⑥.7 累计漂移保持开放。
