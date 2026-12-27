# 原三维板的 Hartree 坐标和四阶返回

此处落实[论文技术附录中的返回矩阵定义](../../papers/three_dimensional_fourier/sections/technical.tex)。记 \(n\) 为法向键数，\(M^2\) 为端面格点数，原动力学保持体内确定性。以下有限维结论在 \(M>0\)、\(\nu>0\)、\(g,\varepsilon\ge0\) 下成立。使用自洽坐标的结论另取充分条件 \(3\varepsilon<\nu^4\)。论文取 \(\nu=g=1\)。

## 从原力到能量坐标

令 \(E\) 为包含开板法向键及两类横向周期键的关联矩阵。保留小周期中的重键和自环。[刚度的二次型](../../lean/SlabHeat3D/HartreeSlab.lean)给出 \(q^\top H_0 q=2V_{\nu,g,0}(q)\)，其中 \(H_0=\nu^2 I+gE^\top E\)。设 \(H(v)=H_0+3\varepsilon\operatorname{diag}(v)\)。对所有 \(v\ge0\)，[逆矩阵列界及预解恒等式](../../lean/SlabHeat3D/HartreeResolvent.lean)给出
\[
 \|H(v)^{-1}e_i\|_2^2\le\nu^{-4},\qquad
 |(H(v)^{-1}-H(w)^{-1})_{ii}|\le 3\varepsilon\nu^{-4}\|v-w\|_\infty
 \quad(w\ge0).
\]
[压缩映射](../../lean/SlabHeat3D/HartreeFixedPoint.lean)在非负剖面上有唯一固定点 \(v_i=(H(v)^{-1})_{ii}\)，且 \(0<v_i\le\nu^{-2}\)。写 \(H_*=H(v)\)，\(U=\sqrt{H_*}\)。[平方根证明](../../lean/SlabHeat3D/HartreeEnergyRoot.lean)给出 \(U^2=H_*\) 和 \(\|U^{-1}z\|_2\le\nu^{-1}\|z\|_2\)。以上常数均不依赖 \(n,M\)。

令 \(y=(Uq,p)\)，\(\Gamma\) 为两个端面的原摩擦。对原非线性确定漂移做同一线性变换，[逐点恒等式](../../lean/SlabHeat3D/HartreePhysicalDrift.lean)给出
\[
 \dot y= C y+(0,-\varepsilon(q_i^3-3v_iq_i)_i),\qquad
 C=\begin{pmatrix}0&U\\-U&-\Gamma\end{pmatrix}.
\]
该式描述漂移项。沿原含浴轨道还存在端面随机驱动。矩阵 \(C\) 生成附录选定的谐参考传播。

## 两种内积的接合

对实对称二次系数 \(X\)，用 \(O_2 X\) 表示 \(X[y,y]\) 减去真实 Gibbs 均值。\(O_4F\) 是 \(F[y,y,y,y]\) 到真实 Gibbs 精确四阶的正交投影。记 \(a_i=(U^{-1}e_i,0)\)、\(b_i=(0,e_i)\)。[四次张量](../../lean/SlabHeat3D/EnergyQuarticTensor.lean)、[动量方向微分](../../lean/SlabHeat3D/EnergyPolynomialRealization.lean)和[真实 Gibbs 投影](../../lean/SlabHeat3D/PhysicalEnergyAscent.lean)一起给出
\[
 R_2 X=-2\,\mathrm{Sym}\sum_i a_i^{\otimes3}\otimes X(\cdot,b_i),\qquad
 \Pi_4 K O_2X=-n\varepsilon\,O_4R_2X,\qquad K=-nL_0.
\]
\(\mathrm{Sym}\) 为归一化平均。以下张量范数取 \(\|F\|_j^2=j!\sum F^2\)。[三次位置收缩的系数界](../../lean/SlabHeat3D/CubicTensorBound.lean)是 \(\|R_2 X\|_4^2\le48\nu^{-6}\|X\|_2^2\)。[张量伴随](../../lean/SlabHeat3D/EnergyTensorAdjoint.lean)将 \(F\) 与三个 \(a_i\) 收缩得向量，放入第 \(p_i\) 列，得矩阵 \(D\)。对对称 \(X,F\)，返回二次系数为 \(-12(D+D^\top)\)。因子来自原张量的 \(-2\)、阶乘比 \(4!/2!\) 及二次对称化。该配对恒等式对循环不变的 \(F\) 已成立。这里没有把张量内积等同于真实 Gibbs 配对。

## 有限时间的返回有多大

\(C_4\) 对四个系数位置分别作用一次 \(C^\top\) 并求和。[多项式验证](../../lean/SlabHeat3D/FourthPolynomialDrift.lean)直接对 \(F[(y+sCy)^{\otimes4}]\) 在零求导，所得正是 \(C_4F\) 的多项式值。[四阶耗散](../../lean/SlabHeat3D/FourthHarmonicDissipation.lean)逐项保留在每个位置固定一个端面动量、对其余三个位置求和所得的平方。将左右端面、四个位置的这些非负和记为 \(B_4(F)\)。
[实际矩阵指数](../../lean/SlabHeat3D/FourthHarmonicFlow.lean)给出 \(F_t=e^{tC_4}F\)、半群律及
\[
 \frac{d}{dt}\sum F_t^2=-2B_4(F_t).
\]
因此 \(e^{tC_4}\) 对 \(t\ge0\) 收缩。系数随时间连续，原区间 \([0,n]\) 的各返回矩阵元均可积。[有限板返回定理](../../lean/SlabHeat3D/FiniteFourthReturn.lean)在该构造上验证了
\[
 \langle X,D_nY\rangle_2
 =\int_0^n\langle R_2 X,e^{tC_4}R_2Y\rangle_4\,dt,\qquad
 |\langle X,D_nX\rangle_2|\le \frac{48n}{\nu^6}\|X\|_2^2 .
\]
这里 \(X\) 对称，第二式不需要时间积分具有固定符号。\(D_n\) 的输出是对称二次系数，这与 \(D_n\) 自身是否为自伴算子是两个问题。线性增长来自积分时长，点态收缩本身未给出散射衰减。

## 用单个位置协方差控制完整四阶返回

本节已在 Lean 中验证。对应声明及原坐标的接合见[有限板返回、位置协方差与横向模](POSITION_COVARIANCE_RETURN.md)。 令 \(S=e^{t C^\top}\) 作用在一个系数位置，\(A\) 的第 \(i\) 列为 \(a_i\)，\(V,W\) 的相应列分别为 \(Xb_i,Yb_i\)。在 \(t\ge0\) 有 \(\|S\|_{\rm op}\le1\)，因为其转置是已核对能量耗散的状态传播。对四个单粒子指数的张量积求导并用线性常微分方程解的唯一性，可知四阶传播在每个初等张量上分解成 \(S^{\otimes4}\)。令
\[
 H=A^\top S A,\quad P=A^\top S W,\quad Q=V^\top S A,\quad Z=V^\top S W,
 \qquad m(t)=\max_{ij}|H_{ij}|.
\]
在两个归一化置换平均中固定左侧的特殊位置。右侧有一个位置与之重合，另外三个与一条位置腿交换。于是精确配对为
\[
 \langle R_2X,e^{tC_4}R_2Y\rangle_4
   =24\sum_{ij}\bigl(H_{ij}^3 Z_{ij}+3H_{ij}^2 P_{ij}Q_{ij}\bigr).
\]
这里的 \(24\) 来自 \(4!\times(-2)^2/4\)。在散射识别前仍须保留第二项及其符号。

该式可直接给出一个对任意二次测试矩阵适用的充分估计。记 \(\|\cdot\|_{\rm HS}\) 为未加阶乘的范数。因为 \(\|H\|_{\rm op}\le\nu^{-2}\)，非负矩阵 \((|H_{ij}|^2)_{ij}\) 的每个行和、列和均至多 \(\nu^{-4}\)，其欧氏算子范数也至多 \(\nu^{-4}\)。再用 \(|Z_{ij}|\le\|V_i\|\|W_j\|\)（下标表示列），第一类项的绝对和至多 \(m(t)\nu^{-4}\|V\|_{\rm HS}\|W\|_{\rm HS}\)。对第二类项，Cauchy–Schwarz 给出上界 \(m(t)^2\|P\|_{\rm HS}\|Q\|_{\rm HS}\)。由 \(\|A\|\le\nu^{-1}\) 和 \(m(t)\le\nu^{-2}\)，它也至多 \(m(t)\nu^{-4}\|V\|_{\rm HS}\|W\|_{\rm HS}\)。合计并恢复二阶阶乘内积，
\[
 |\langle R_2X,e^{t C_4}R_2Y\rangle_4|
   \le 48\nu^{-4}m(t)\|X\|_2\|Y\|_2.
\]
积分并只用 \(m(t)\le\nu^{-2}\)，便回到已核验界中的 \(48n/\nu^6\)。要去掉这个 \(n\)，可直接攻击原位置协方差的最大矩阵元。[S4 式 (26)](../rounds/ROUND4_REFLECTED_PROPAGATION.md)给出的目标衰减为 \((1+t)^{-7/6}\)，适用于固定横纵比上下界和固定倍数的穿越时间。此处没有形式化该估计，亦未将其推广至任意横纵比。即使获得时间可积性，识别带符号的预定碰撞形式仍须独立论证。

## 仍需接合的原命题

要在预定动理学厚度识别碰撞项，需对传播后的局域三位置收缩证明跨尺寸的时间及动量估计。将张量返回放入 \(K_e\) 仍要控制真实 Gibbs 固定阶 Gram 矩阵 [S20 式 (173)](../rounds/ROUND20_TRUE_ENDPOINT.md)，并保留乘 \(n\) 的真实二次块中的精确协方差。[S42 的逆及端面源界](../rounds/ROUND42_SLOW_RESPONSE.md)、[S56 式 (1036) 的增长次数弱误差](../rounds/ROUND56_CROSS.md)和静态配对极限均未由上述有限时间结果推出。此处没有转移全体积 Gibbs 密度，没有假设原微观逆，也没有对⑥.7作结论。
