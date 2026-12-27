# 一次位置 Gram 的尺寸一致二阶界

对应 [R20 (173) 的投影度量与 (174)](../rounds/ROUND20_TRUE_ENDPOINT.md)，代回 (176) 和 [R24 (221)](../rounds/ROUND24_DRESSED.md) 的下降项。沿用[位置试探归约](POSITION_GRAM_REDUCTION.md)。本页保留已经验证的一次特例。已撤回未验证的二次候选，原稿保留在 046d886。当前任务按 [R21 第二节](GROWING_CUMULANTS.md) 统一处理增长阶。

## 原板上的结论

取 \(\nu>0,\ g,\epsilon\ge0,\ 3\epsilon<\nu^4\)。对任意板厚和横向周期，令
\[
 K=\nu^2 I+g\nabla^*\nabla,\quad H=K+3\epsilon\,\mathrm{diag}(c),
 \qquad c_i=(H^{-1})_{ii},\quad U=H^{1/2}.
\]
这里 \(c\) 是[实际自洽解](../../lean/SlabHeat3D/HartreeFixedPoint.lean)，\(0<c_i\le\nu^{-2}\)。设
\[
 D=\frac{24}{\nu^4(\nu^4-3\epsilon)},\qquad \eta_1=D\epsilon^2.
\]
[physical_linear_position 与 physical_position_diagonal](../../lean/SlabHeat3D/LinearPositionBound.lean) 对所有实向量 \(y\) 和每个格点给出
\[
 \left|\mathbb E (y^TUq)^2-\|y\|_2^2\right|\le\eta_1\|y\|_2^2,\qquad
 |\mathbb E q_i^2-c_i|\le\eta_1/\nu^2 .
\]
期望取原非线性 Gibbs 律。若 \(3\epsilon\le\nu^4/2\)，可统一取 \(D=48/\nu^8\) 作上界。靠近 \(3\epsilon=\nu^4\) 时保留吸收分母。证明包含 \(\epsilon=0\)，没有除以 \(\epsilon\)。

## 从原密度到三次余项

1. [按各点绝对值求符号和](../../lean/SlabHeat3D/PositionSigns.lean)。在原边图的双副本势中取中点零和参数 \((\nu/\sqrt2,g/2,\epsilon/2)\)，所得势逐项等于原势。符号翻转保持 Lebesgue 测度，符号和使用每条边的非负耦合，含自由端点、重边和自环。故 \(q_iq_j\) 乘任意非负的两点平方权后积分非负。这里用到的权均为多项式，[可积性和分部](../../lean/SlabHeat3D/PositionWard.lean)来自原 Gibbs 律的增长界。特别地，取权 \((q_i^2-q_j^2)^2\) 后才有
   \[
   2\mathbb E q_i^3q_j^3\le\mathbb E q_i^5q_j+\mathbb E q_iq_j^5.
   \]
   未对不同符号的样本逐点断言这个不等式。

2. [逐项 Green 核比较](../../lean/SlabHeat3D/OddGreen.lean)。固定奇数 \(m\) 和 \(i\)，写 \(v_j=\mathbb E q_i^m q_j\)。在 \(q_j\) 方向分部得到
   \[
     (Kv)_j+\epsilon\,\mathbb E q_i^m q_j^3
        =m\,\delta_{ij}\mathbb E q_i^{m-1}.
   \]
   左侧第二项非负。[原板逆核](../../lean/SlabHeat3D/BareGreen.lean) \(P=K^{-1}\) 逐项非负且对称，常数方向的边差为零，故行和恰为 \(\nu^{-2}\)。用[单点偶矩](../../lean/SlabHeat3D/SitePositionMoments.lean)，\(m=1,3,5\) 的 \(v_j\) 分别夹在零和
   \(P_{ij},3P_{ij}/\nu^2,15P_{ij}/\nu^4\) 之间。

3. [保留展开的正负号](../../lean/SlabHeat3D/CubicGreen.lean)。设 \(w_i=q_i^3-3c_iq_i\)。在 \(\mathbb E w_iw_j\) 中，相加的两项之和在 \([0,24P_{ij}/\nu^4]\)，减去的两项之和在 \([0,18P_{ij}/\nu^4]\)。这把先前草稿中的 42 降至 24。[对称行和估计](../../lean/SlabHeat3D/PositionSquare.lean)给出
   \[
     \mathbb E (z^Tw)^2\le 24\nu^{-6}\|z\|_2^2 .
   \]
   没有用随维数增长的范数换算。

## 一次分部与自洽吸收

[真实势梯度](../../lean/SlabHeat3D/CubicDirection.lean)沿 \(z\) 等于 \(L+\epsilon W\)，其中 \(L=(Hz)^Tq,\ W=z^Tw\)。取测试 \(L-\epsilon W\)。乘积中混合项逐点消失。[分部后的精确等式](../../lean/SlabHeat3D/ScoreCancellation.lean)为
\[
 \mathbb E L^2-z^THz=\epsilon^2\mathbb E W^2
 -3\epsilon\sum_i z_i^2(\mathbb E q_i^2-c_i).
\]
设 \(b=\max_i|\mathbb E q_i^2-c_i|\)。先代 \(z=U^{-1}y\)，用逆根平方界，得到相对误差至多
\((24\epsilon^2/\nu^6+3\epsilon b)/\nu^2\)。
再代 \(y=U^{-1}e_i\)，[其模方恰为 \(c_i\)](../../lean/SlabHeat3D/PositionRootTest.lean)。在最大点得
\[
 b\le(24\epsilon^2/\nu^6+3\epsilon b)/\nu^4 .
\]
原自洽范围允许吸收。代回即得上面的两条结论。全程使用原密度，未用全体积换测度近似。

## 哪些输入已经不需要静态假设

[一次数组还原](../../lean/SlabHeat3D/OnePositionSlot.lean)保留 \(1!/V\)，其中 \(V=(n+1)M^2\)。一次没有低次试探自由度，无序对和为零。因此 [linear_position_trial](../../lean/SlabHeat3D/LinearPositionTrial.lean) 对任意修正系数成立，只需所选误差预算 \(\eta\ge\eta_1\)。

更一般地，固定任意总次数 \(j=d+1\)。若实对称输入 \(b\) 在含两个及以上位置标签的元组上为零，则对任意实测试 \(a\)，令
\[
 E_j(a,b)=\langle O_ja,O_jb\rangle_\mu/V-m_j(a,b).
\]
[两条直接估计](../../lean/SlabHeat3D/LinearGramReturn.lean)为
\[
 |E_j(a,b)|,\quad |E_j(a,b)+3\epsilon m_j(a,D_jb)|
   \ \le\ \eta_1\,s_j(a)s_j(b).
\]
符号同[位置试探归约](POSITION_GRAM_REDUCTION.md)。[按动量次数递推](../../lean/SlabHeat3D/SinglePositionSector.lean)时，\(j>1\) 的纯位置部分为零，去掉一个动量标签仍满足同一支撑条件。对原误差和扣除一阶项后的误差分别应用该递推。重复的动量标签保留重数，常数与总次数无关。

在同一预算下，higher_expansion_iff_trials 把一般 (174) 的未知试探限制到 \(k>0\)，即实际次数至少二。higher_trial_residual 对 \(C\ge D\) 把这一改动代回下降残差，保留原小量条件和同阶项。这里给的是足够的统一预算，更小预算仍可用原等价定理单独核对。一般高次位置块、(173) 的生成式多项式比较、复系数接合、(175)、完整 (176)、增长阶尾、穿越极限和⑥.7 均未由此关闭。
