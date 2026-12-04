# 一次位置 Gram 的尺寸一致二阶界

对应 [R20 (173) 的投影度量与 (174)](../ROUND20_TRUE_ENDPOINT.md)，代回 (176) 和 [R24 (221)](../ROUND24_DRESSED.md) 的下降项。沿用[位置试探归约](POSITION_GRAM_REDUCTION.md)。下文至“下一步”前均已有 Lean 证明。

## 原板上的结论

取 \(\nu>0,\ g,\epsilon\ge0,\ 3\epsilon<\nu^4\)。对任意板厚和横向周期，令
\[
 K=\nu^2 I+g\nabla^*\nabla,\quad H=K+3\epsilon\,\mathrm{diag}(c),
 \qquad c_i=(H^{-1})_{ii},\quad U=H^{1/2}.
\]
这里 \(c\) 是[实际自洽解](SlabHeat3D/HartreeFixedPoint.lean)，\(0<c_i\le\nu^{-2}\)。设
\[
 D=\frac{24}{\nu^4(\nu^4-3\epsilon)},\qquad \eta_1=D\epsilon^2.
\]
[physical_linear_position 与 physical_position_diagonal](SlabHeat3D/LinearPositionBound.lean) 对所有实向量 \(y\) 和每个格点给出
\[
 \left|\mathbb E (y^TUq)^2-\|y\|_2^2\right|\le\eta_1\|y\|_2^2,\qquad
 |\mathbb E q_i^2-c_i|\le\eta_1/\nu^2 .
\]
期望取原非线性 Gibbs 律。若 \(3\epsilon\le\nu^4/2\)，可统一取 \(D=48/\nu^8\) 作上界。靠近 \(3\epsilon=\nu^4\) 时保留吸收分母。证明包含 \(\epsilon=0\)，没有除以 \(\epsilon\)。

## 从原密度到三次余项

1. [按各点绝对值求符号和](SlabHeat3D/PositionSigns.lean)。在原边图的双副本势中取中点零和参数 \((\nu/\sqrt2,g/2,\epsilon/2)\)，所得势逐项等于原势。符号翻转保持 Lebesgue 测度，符号和使用每条边的非负耦合，含自由端点、重边和自环。故 \(q_iq_j\) 乘任意非负的两点平方权后积分非负。这里用到的权均为多项式，[可积性和分部](SlabHeat3D/PositionWard.lean)来自原 Gibbs 律的增长界。特别地，取权 \((q_i^2-q_j^2)^2\) 后才有
   \[
   2\mathbb E q_i^3q_j^3\le\mathbb E q_i^5q_j+\mathbb E q_iq_j^5.
   \]
   未对不同符号的样本逐点断言这个不等式。

2. [逐项 Green 核比较](SlabHeat3D/OddGreen.lean)。固定奇数 \(m\) 和 \(i\)，写 \(v_j=\mathbb E q_i^m q_j\)。在 \(q_j\) 方向分部得到
   \[
     (Kv)_j+\epsilon\,\mathbb E q_i^m q_j^3
        =m\,\delta_{ij}\mathbb E q_i^{m-1}.
   \]
   左侧第二项非负。[原板逆核](SlabHeat3D/BareGreen.lean) \(P=K^{-1}\) 逐项非负且对称，常数方向的边差为零，故行和恰为 \(\nu^{-2}\)。用[单点偶矩](SlabHeat3D/SitePositionMoments.lean)，\(m=1,3,5\) 的 \(v_j\) 分别夹在零和
   \(P_{ij},3P_{ij}/\nu^2,15P_{ij}/\nu^4\) 之间。

3. [保留展开的正负号](SlabHeat3D/CubicGreen.lean)。设 \(w_i=q_i^3-3c_iq_i\)。在 \(\mathbb E w_iw_j\) 中，相加的两项之和在 \([0,24P_{ij}/\nu^4]\)，减去的两项之和在 \([0,18P_{ij}/\nu^4]\)。这把先前草稿中的 42 降至 24。[对称行和估计](SlabHeat3D/PositionSquare.lean)给出
   \[
     \mathbb E (z^Tw)^2\le 24\nu^{-6}\|z\|_2^2 .
   \]
   没有用随维数增长的范数换算。

## 一次分部与自洽吸收

[真实势梯度](SlabHeat3D/CubicDirection.lean)沿 \(z\) 等于 \(L+\epsilon W\)，其中 \(L=(Hz)^Tq,\ W=z^Tw\)。取测试 \(L-\epsilon W\)。乘积中混合项逐点消失。[分部后的精确等式](SlabHeat3D/ScoreCancellation.lean)为
\[
 \mathbb E L^2-z^THz=\epsilon^2\mathbb E W^2
 -3\epsilon\sum_i z_i^2(\mathbb E q_i^2-c_i).
\]
设 \(b=\max_i|\mathbb E q_i^2-c_i|\)。先代 \(z=U^{-1}y\)，用逆根平方界，得到相对误差至多
\((24\epsilon^2/\nu^6+3\epsilon b)/\nu^2\)。
再代 \(y=U^{-1}e_i\)，[其模方恰为 \(c_i\)](SlabHeat3D/PositionRootTest.lean)。在最大点得
\[
 b\le(24\epsilon^2/\nu^6+3\epsilon b)/\nu^4 .
\]
原自洽范围允许吸收。代回即得上面的两条结论。全程使用原密度，未用全体积换测度近似。

## 哪些输入已经不需要静态假设

[一次数组还原](SlabHeat3D/OnePositionSlot.lean)保留 \(1!/V\)，其中 \(V=(n+1)M^2\)。一次没有低次试探自由度，无序对和为零。因此 [linear_position_trial](SlabHeat3D/LinearPositionTrial.lean) 对任意修正系数成立，只需所选误差预算 \(\eta\ge\eta_1\)。

更一般地，固定任意总次数 \(j=d+1\)。若实对称输入 \(b\) 在含两个及以上位置标签的元组上为零，则对任意实测试 \(a\)，令
\[
 E_j(a,b)=\langle O_ja,O_jb\rangle_\mu/V-m_j(a,b).
\]
[两条直接估计](SlabHeat3D/LinearGramReturn.lean)为
\[
 |E_j(a,b)|,\quad |E_j(a,b)+3\epsilon m_j(a,D_jb)|
   \ \le\ \eta_1\,s_j(a)s_j(b).
\]
符号同[位置试探归约](POSITION_GRAM_REDUCTION.md)。[按动量次数递推](SlabHeat3D/SinglePositionSector.lean)时，\(j>1\) 的纯位置部分为零，去掉一个动量标签仍满足同一支撑条件。对原误差和扣除一阶项后的误差分别应用该递推。重复的动量标签保留重数，常数与总次数无关。

在同一预算下，higher_expansion_iff_trials 把一般 (174) 的未知试探限制到 \(k>0\)，即实际次数至少二。higher_trial_residual 对 \(C\ge D\) 把这一改动代回下降残差，保留原小量条件和同阶项。这里给的是足够的统一预算，更小预算仍可用原等价定理单独核对。一般高次位置块、(173) 的生成式多项式比较、复系数接合、(175)、完整 (176)、增长阶尾、穿越极限和⑥.7 均未由此关闭。

## 下一步的二次候选推导，尚未在 Lean 验证

二次只允许减常数，最优值就是方差。下面给出直接核查 \(-3\epsilon D_2\) 的路线。此节没有计入已审计声明。用 \(a\) 表示能量坐标下的对称位置矩阵，\(B=UaU,\ T=H^{-1}B\)。取两个独立原样本 \(q,q'\)，保留[现有双副本变量](SlabHeat3D/ReplicaTransport.lean)
\(s=(q+q')/2,\ r=(q-q')/2\)。令 \(z=Ts\)，
\(w_{s,i}=r_i^3+3(s_i^2-c_i)r_i\)。
方差等于 \(8\mathbb E(s^TBr)^2\)。固定 \(s\)，沿 \(z\) 的势导数为 \(2(L+\epsilon W)\)，其中 \(L=s^TBr,\ W=z^Tw_s\)。以 \(L-\epsilon W\) 分部，候选恒等式为
\[
 \operatorname{Var}(q^TBq)
 =4\mathbb E s^TBH^{-1}Bs
 -12\epsilon\sum_i\mathbb E z_i^2(s_i^2+r_i^2-c_i)
 +8\epsilon^2\mathbb E W^2 .
\]
须使用真实双副本雅可比、未归一化分部和积分交换。首项的矩阵半正定，本轮一次界预期给出 \(2\|a\|_F^2\) 及至多 \(2\eta_1\|a\|_F^2\) 的误差。

**中项。** 令 \(t^T\) 为 \(T\) 的第 \(i\) 行，\(x=H^{-1}e_i\)。由独立性和反演对称性，单项期望为
\[
 \tfrac14\{\mathbb E[(t^Tq)^2(q_i^2-c_i)]
        +\mathbb E(t^Tq)^2\,\mathbb E(q_i^2-c_i)\}.
\]
第一项在 \(x\) 方向对 \(q_i(t^Tq)^2\) 分部，等于
\[
 2(t^Tx)\,\mathbb E[q_i(t^Tq)]
 -\epsilon\,\mathbb E[(x^Tw)q_i(t^Tq)^2].
\]
一次界极化可替换二点项。因 \(x\ge0,\ \sum_k x_k\le\nu^{-2}\)，最后一项的期望只需一致控制 \(\mathbb E q_k^{2l}(t^Tq)^2\)，\(0\le l\le2\)。例如 \(|q_k^3 q_i|\le(3q_k^4+q_i^4)/4\)。于是预期中项主值为 \(-6\epsilon\sum_i(t^Tx)^2\)，其中 \(t^Tx=(U^{-1}aU^{-1})_{ii}\)。除以体积并计入二阶的 \(2!\)，即得到 (174) 的系数。

**下一条具体不等式。** 扩展符号平均，允许第三个格点的平方权。令 \(P=K^{-1}\)，对 \(q_i^{2l}q_j\) 在 \(q_k\) 方向分部，丢掉非负的四次势贡献后预期有
\[
 0\le \mathbb E q_i^{2l}q_jq_k
 \le P_{kj}\mathbb E q_i^{2l}
      +2l\,P_{ki}\mathbb E q_i^{2l-1}q_j,\qquad l=1,2 .
\]
右侧为已有行和核及一个可控的外积。这一步应给出与 \(i\) 及板尺寸无关的 \(C_\nu\|t\|^2\) 界，避免逐项求绝对值造成体积损失。

**末项。** 在固定 \(s\) 下复用 [replica_power_ward](SlabHeat3D/ReplicaWard.lean)，保留额外非负的对角势。用同样的奇次核比较和平方差权，目标是把 \(r\) 与 \(r^3\) 的二次型分别压到与中点无关的常数乘副本配分函数。现有 [original_replica_quadratic_bound](SlabHeat3D/ReplicaQuadratic.lean) 的三次方向带 \(\epsilon\)，直接除去它会损失所需阶数。新界应将 \(\mathbb E W^2\) 控制为常数乘 \(\sum_i\mathbb E(1+s_i^4)(Ts)_i^2\)，再由上面的加权矩及独立性控制到 \(O(\|T\|_F^2)\)。还需逐项验证 \(U,U^{-1}\) 的尺寸一致换算、矩阵收缩和试探归一化，不能将这个候选当作一般二次结论。

**供下一轮逐式检查的常数。** 记 \(N=\|t\|^2\)。上面的加权核若成立，按绝对值取向量，利用 \(P\) 行和及第 \(i\) 列的二范数至多 \(\nu^{-2}\)，可依次取
\[
 \mathbb E (t^Tq)^2\le N/\nu^2,\quad
 \mathbb E q_i^2(t^Tq)^2\le 3N/\nu^4,\quad
 \mathbb E q_i^4(t^Tq)^2\le 15N/\nu^6.
\]
后式的 15 来自 \(3+4\cdot3\)。由此
\(\mathbb E|(x^Tw)q_i|(t^Tq)^2\le24N/\nu^8\)。
对中点取凸性并展开独立两份，得到
\(\mathbb E s_i^4(t^Ts)^2\le9N/\nu^6\)，且
\(\mathbb E(t^Ts)^2\le N/(2\nu^2)\)。

固定中点时，裸刚度是 \(2K\)。若同样的三次核估计给出条件二次型常数 \(15/(8\nu^6)\) 和线性常数 \(1/(2\nu^2)\)，则用 \((u+v)^2\le2u^2+2v^2\) 两次可取
\[
 \mathbb E W^2\le
 [15/8+18(9+1/2)]\nu^{-8}\|T\|_F^2
 \le173\nu^{-8}\|T\|_F^2 .
\]
一次界极化预期给出
\(|\mathbb E q_i(t^Tq)-t^Tx|\le\eta_1\sqrt N/\nu^2\)。
合并后的待证误差预算为
\[
 \left|\operatorname{Var}(q^TBq)-2\|a\|_F^2
      +6\epsilon\sum_i(U^{-1}aU^{-1})_{ii}^2\right|
 \le 2\eta_1\|a\|_F^2+
 \left(9\epsilon\eta_1/\nu^4+1456\epsilon^2/\nu^8\right)\|T\|_F^2 .
\]
这里 \(1456=3\cdot24+8\cdot173\)。从 \(T=U^{-1}aU\) 和板的边度数上界六，预期可用
\(\|T\|_F^2\le(\nu^2+12g+3\epsilon/\nu^2)\nu^{-2}\|a\|_F^2\)。
这些数字只用于检查推导中的系数和尺度，仍需完成本节所有依赖。
