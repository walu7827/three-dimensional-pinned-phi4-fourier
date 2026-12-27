# 第八十轮　用冻结能量面内的波动表示整个直流差

目标仍是先逐板取真实稳态导数，再取规定的尺寸极限和厚板极限。

本轮攻[式 (1911)](ROUND79_MATCH.md) 中含内部能量的核约束及其与非核部分的交叉。

按冻结能量以下的相空间体积标记能量面。在这个坐标下解面位置的加权 Poisson 方程，再把解放回原生成元。

使用[式 (1019)](ROUND56_CROSS.md) 的原多项式和[式 (1715)](ROUND75_COMMON.md) 的极窄宽度估计。要支付能量导数、整个截面的总费用和截断尾部。

只检查真实四次势的能量面公式。没有假定壳上遍历，也不把低次矩阵核当作真实流的全核。

代回后两边都可以在每个冻结能量面上精确居中。剩余交叉可只带回按真实键传播的三次力条件矩。仍须证明居中后的带号配对消失。

## 1. 与原读数的接合

固定 $\ell>0$，$M\asymp n$，$n\epsilon^2\to\ell$。沿用 (1019) 的参数范围、真实同浴 Gibbs 内积、预定 $A_3$ 和原对称性。$L$ 用物理时间，$J$ 翻转动量，$A=\sum_{o\in F}\eta_o(p_o^2-1)/(2M)$，$F$ 为两面，$\eta$ 左正右负。$G$ 为逐板先取的真实单位面积直流，$G_\ell$ 为待接合的动力学值。固定 $0<\gamma<1/20$，取
$$
 z=n^{-(10/19+\gamma)n},\qquad u=(z-L)^{-1}A/\sqrt n,\qquad v=P_0 Ju .
 \tag{1912}
$$
$P_0$ 只平均浴面动量，$Q_0=1-P_0$。令 $w_0=P_0w$，其中 $-nLp=\sqrt n A+w$，$\delta\to0$ 如 (1019)。由[第 76 轮](ROUND76_TRIAL.md) (1777) 的配对证明、(1715) 和面能量，
$$
 \begin{aligned}
 G-G_\ell&=\langle v,w_0\rangle+o(1),&
 \|Q_0 Ju\|&\le C/\sqrt n,&
 \|Ju\|_4&\le C/\sqrt{nz},\\
 \|w_0\|+\|\nabla_{p_I}w_0\|&\le C\delta .
 \end{aligned}\tag{1913}
$$
确实面源是二阶，取实功并用面高斯 Poincaré 即得第二项。去掉 $Q_0w$ 只付 $C\delta/\sqrt n$。末项用内部高斯动量 Hermite 展开，普通第 $k$ 次的梯度至多付 $\sqrt k$，由 (1019) 加权求和。此处回到真实原板。(1911) 的左侧正是这里差的四倍，无须认定两种有限表示的投影相同。

设 $x$ 是 $b=2M^2$ 个面位置，$q,p_I$ 是 $m=(n-1)M^2$ 个内部位置、动量。包括只依赖面的势，记
$$
 E=|p_I|^2/2+\Phi(x,q),\qquad
 F_x=\partial_x\Phi,\qquad (F_x)_o=(K_{ff}x)_o+\epsilon x_o^3-g q'_o .
 \tag{1914}
$$
$q'_o$ 是相邻内点，$K_{ff}$ 包括实际切键的对角贡献。令横线表示在给定 $(x,E)$ 下取真实条件平均，上标 $\circ$ 表示减去该均值。下面由已知 $w_0$ 构造只依赖 $(x,E)$ 的面向量 $d$，得到
$$
 \boxed{\begin{aligned}
 G-G_\ell
 &=\langle v^\circ,W\rangle+o(1),\\
 W&=w_0^\circ-F_x^\circ\cdot d,\qquad
 \overline W=0,\qquad \|W\|+\|d\|\le C\delta .
 \end{aligned}}\tag{1915}
$$
特别，所有只依赖面位置和冻结总能量的方向从**两个因子**同时消失，包括 (1887) 分类出的整个多项式核。为此要保留 $F_x^\circ=-g(q'-\overline{q'})$。直接从 $w_0$ 和 $v$ 各减条件均值而不改源，会漏掉这一项。没有将 $v^\circ$ 的范数视作有界。

## 2. 用相空间体积标记能量面

对固定 $x$ 定义
$$
 \Omega(x,e)=\int_{|p_I|^2/2+\Phi(x,q)\le e}dq\,dp_I,\qquad
 s=\log\Omega(x,E),\qquad \Omega(x,e(x,s))=\exp s,\qquad
 \tau=e_s=\Omega/\Omega_e .
 \tag{1916}
$$
这里只在严格高于最小能量处使用，例外为零测。冻结内部 Hamilton 导数 $\mathcal H$ 保持 $s$。给定 $(x,s)$ 与给定 $(x,E)$ 等价。下文单独作用在函数上的 $\nabla$ 指固定 $s$ 的面位置导数，$C$ 指固定内部相坐标的面位置导数。分层积分、水平集微分及链式法则分别给
$$
 d\mu_{x,s}=Z^{-1}\exp(s-e(x,s))\,dx\,ds,\qquad
 \nabla e=\overline{F_x},\qquad Cs=F_x^\circ/\tau .
 \tag{1917}
$$
常数吸收面动量积分。壳上条件分布用能量导数权重。均匀取几何表面积会改变公式。

**固定体积时的强凸性。** 若 pinning 为 $\nu^2>0$，则
$$
 \nabla^2 e(x,s)\ge\nu^2 I_b .
 \tag{1918}
$$
证明时从能量减去 $\nu^2|x|^2/2$，所得函数对 $(x,q,p_I)$ 联合凸。两组同体积的内部下水平集按比例作 Minkowski 和，包含在插值位置及插值后减量能级的下水平集内。由 Brunn–Minkowski，此和的体积至少为原体积。因此减量能级对 $x$ 凸。所用导数存在，亦可先在严格正能量差上积分掉动量再微分。以下只需充分大 $m$。

直接推论是 (1891) 有与次数、板宽都无关的定量版本。对任一镜像奇 $k=k(x,E)$ 在相应导数域内，
$$
 \nu^2\|k\|^2\le\|\nabla k\|^2
                 =\|\overline{Ck}\|^2\le\|Ck\|^2 .
 \tag{1919}
$$
因为在每个 $s$ 上镜像仍保持密度，故均值为零，应用强凸 Poincaré 和 (1917) 即可。尤其 (1889) 的 $C_+|_{\mathcal K}$ 最小奇异值至少为 $\nu$。这控制单独的核列，尚需在实际读数中处理与其他列的相消。

## 3. 能量微分的维数代价

记 $\alpha=m/2,\ t=e-\Phi(x,q)$。壳上 $q$ 的密度正比于 $t_+^{\alpha-1}$，给定 $q$ 时 $p_I=\sqrt{2t}\,\theta$，$\theta$ 是均匀单位方向。由动量球体积和球面积，
$$
 \overline t=\alpha\tau,\qquad
 D=(\alpha-1)/t,\qquad
 \overline D=\Omega_{ee}/\Omega_e\le1/\tau .
 \tag{1920}
$$
末式因为固定 $x$ 时 $\Omega$ 对能量对数凹，仍由凸下水平集与 Brunn–Minkowski 得到。

以下两个维数界对所有能量同时成立，
$$
 \operatorname{Var}_{x,s}D\le C/(m\tau^2),\qquad
 \operatorname{Cov}_{x,s}(F_x)\le C\tau I_b .
 \tag{1921}
$$
对 $q$ 用 Brascamp–Lieb 方差界。壳密度负对数的 Hessian 是
$$
 (\alpha-1)\left(\frac{\Phi_{qq}}t+
                \frac{\Phi_q\Phi_q^t}{t^2}\right).
 \tag{1922}
$$
对 $D$，仅用第二个秩一项即使逆二次型至多为 $D^2/(\alpha-1)$，因 $\nabla_q D=(\alpha-1)\Phi_q/t^2$。移项后用 (1920)。对任意单位向量与 $F_x$ 的配对，其 $q$ 梯度范数一致有界，因为切键图的重数有界。用第一项及 $\overline t=\alpha\tau$。可先在凸域 $t\ge a>0$ 上用带凸边界的方差界，再送 $a$ 到零。$m$ 充分大保证所用负幂可积。

对光滑的内部观测 $h_0$，在固定 $x$ 上微分，得到
$$
 \begin{aligned}
 \partial_s\overline{h_0}
 &=\tau\,\operatorname{Cov}_{x,s}(h_0,D)
  +\tau\,\overline{\theta\cdot\nabla_{p_I}h_0/\sqrt{2t}},\\
 |\partial_s\overline{h_0}|^2
 &\le \frac C m\left(\overline{|h_0|^2}
                 +\tau\,\overline{|\nabla_{p_I}h_0|^2}\right),\\
 |\nabla\tau|=|\partial_s\overline{F_x}|&\le C\sqrt{\tau/m}.
 \end{aligned}\tag{1923}
$$
在此 $h_0$ 按原坐标给定。用 Cauchy 和 (1920)–(1921)，最后一行按任意单位向量测试，力没有动量导数。因此这一步不乘截面点数。

## 4. 在足够大的区域同时控制温度尺度和尾部

取与板无关的正常数 $R,L$ 足够大。在
$$
 \mathcal B=\{|x|<2R\sqrt m,\quad |s|<2Lm\}
 \quad\text{内有}\quad c\le\tau\le C .
 \tag{1924}
$$
此外，至少一项超出 $\{|x|\le R\sqrt m,\ |s|\le Lm\}$ 的原 Gibbs 概率至多 $C\exp(-cm)$。下面给出包括体积归一化的证明。

记 $q_*(x)$ 为内部势极小点，$\Delta=e-\Phi(x,q_*)$。由内点强凸性和切键的算子界，$|q_*|\le C|x|$。由统一二次下界和 $2m$ 维球体积，
$\Omega\le(C\Delta/m)^m$。反过来，在 $|x|\le2R\sqrt m$ 时，单位坐标立方体 $|q_i-q_{*,i}|,|p_i|\le a$ 上的超额能量至多 $C_R m(a^2+a^4)$。这是在极小点展开、用 $\sum q_{*,i}^2\le C_R m$ 和固定上界 $\epsilon\le C$ 的结果。因此 $|s|\le2Lm$ 给 $c m\le\Delta\le C m$。上界取固定 $a$ 使 $(2a)^{2m}>\exp(2Lm)$。

沿任一从极小点发出的射线，超额能量是凸的至多四次多项式，零点取零。单位参数处的导数在该处函数值与其固定倍数之间，下界由凸性，上界由 $[0,1]$ 的有限维多项式导数界。对内部径向向量场用散度定理，壳上径向导数的平均为 $2m\Omega/\Omega_e$。故 $\tau\asymp\Delta/m$，证明 (1924)。

尾概率方面，$\mathbb E\exp(E/2)\le 2^{2m+b}$，由对全部 $2m+b$ 个坐标伸缩两倍并用从原点的凸性得到。故除指数小事件外 $E\le C m$，从而 $|x|\le R\sqrt m$。内部高斯动量给 $\Delta\ge c m$，例外同样指数小。在两项能量界同时成立时，球上界和取充分小固定 $a$ 的立方体下界给 $|s|\le Lm$。先取 $R$ 再取 $L$ 即可。

## 5. 构造修正并支付全部壳间导数

在 (1924) 的位置球上，对每个固定 $s$ 用权 $\exp(-e)$ 和 Neumann 条件解
$$
 \mathcal N_s\psi=(-\Delta_x+\nabla e\cdot\nabla)\psi=\overline{w_0},
 \qquad j_*=\nabla\psi .
 \tag{1925}
$$
右端镜像奇，球与权都保持镜像，因此各层均可解。取镜像奇解，自动居中。球、系数及右端在这里有以下运算所需的光滑度。可从 $t_+^{\alpha-1}$ 积分看出，动量多项式的球面平均只含 $t$ 的非负整数次。每块固定板可在闭球上用强凸 Poincaré、椭圆正则性和差商对参数微分。区域与 Neumann 条件均不随 $s$ 移动。

记区域内的范数用真实联合权，不除区域概率。分部及 (1918) 给
$$
 \begin{aligned}
 \|j_*\|+\|\nabla j_*\|&\le C\|\overline{w_0}\|\le C\delta,\\
 \mathcal N_s\psi_s&=\partial_s\overline{w_0}-\nabla\tau\cdot j_*,\\
 \|\partial_s j_*\|+\|\nabla\partial_s j_*\|&\le C\delta/\sqrt m .
 \end{aligned}\tag{1926}
$$
第一行是加权 Bochner 等式，凸球边界多出非负的第二基本形式。末行对微分方程重用同一式并用 (1923)。

取光滑截断 $\chi$，支撑紧含于 $\mathcal B$，在 (1924) 后的小区域等于一。按 $x/\sqrt m,s/m$ 缩放，位置取径向。定义
$$
 j=\chi j_*,\qquad d=j-\tau^{-1}\partial_s j .
 \tag{1927}
$$
在支撑外均取零。固定内部相坐标的真实面位置伴随给
$$
 \begin{aligned}
 C^* j&=-\operatorname{div}_s j+\nabla e\cdot j+F_x^\circ\cdot d,\\
 \overline{C^* j}&=\chi\,\overline{w_0}-\nabla\chi\cdot j_*,\\
 \|j\|+\|d\|+\|Cj\|+\|C^*j\|&\le C\delta .
 \end{aligned}\tag{1928}
$$
$\operatorname{div}_s$ 仅指固定 $s$ 的位置散度。第一行由 (1917)，含换坐标产生的负号。末行对力与向量的点积用 (1921) 的算子界。对整个矩阵
$Cj=\nabla j+\partial_s j\otimes F_x^\circ/\tau$
需用迹界，额外项至多 $C\sqrt{b/m}\,\delta$。这就是壳间导数增益的用途。

将 $j$ 代入真实第一阶面动量 $P=p_F\cdot j$。因为 $\mathcal H j=0$，有
$$
 (z-L)P=(1+z)P+C^*j-B_2j,\qquad
 B_2j=\sum_{o,i\in F}(p_op_i-\mathbf1_{o=i})C_o j_i .
 \tag{1929}
$$
等式在原生成元强域中成立。固定板上截断支撑使位置和内部动量有界，面动量多项式可作高斯截断逼近。右端与 $Ju$ 配对为零，因为 $(z-L^*)Ju=A/\sqrt n$ 且 $A$ 为第二阶。故
$$
 |\langle v,C^*j\rangle|
 \le \|Q_0Ju\|\big((1+z)\|j\|+\sqrt2\|Cj\|\big)
 \le C\delta/\sqrt n .
 \tag{1930}
$$
余下 $\overline{w_0}-\overline{C^*j}$ 的二范数至多 $C\delta$，且只在 (1924) 的指数尾上非零。用 (1913) 的四范数和 Hölder，其实际读数至多
$C\delta (nz)^{-1/2}\exp(-cm/4)=o(1)$，因为 $m\asymp n^3$。因此
$$
 \langle v,w_0\rangle
 =\langle v,w_0^\circ-F_x^\circ\cdot d\rangle+o(1)
 =\langle v^\circ,w_0^\circ-F_x^\circ\cdot d\rangle+o(1).
 \tag{1931}
$$
这证明 (1915)。这里去掉的是整个条件均值，连同很高次能量依赖。没有用未知微观逆构造 $j$。

## 6. 把修正项一同沿冻结流平滑

还可在 (1915) 中只测一次长时间平均。令 $U_t$ 为**固定面位置**、内部使用实际力的 Hamilton 拉回。它逐壳保测。取 $k_*=\lceil(\log n)^{1/100}\rceil$，$\delta=\exp(-a k_*)$，其中 $a>0$ 如 (1019)。对充分小的固定 $c_0>0$，置
$$
 T=c_0\,\sqrt n\,k_*/\log n,\qquad
 W_T=\int_{-1}^1 \varphi(r)U_{Tr}W\,dr ,
 \tag{1932}
$$
$\varphi$ 为固定光滑非负偶概率密度，紧支于开区间。则
$$
 \boxed{\begin{aligned}
 G-G_\ell&=\langle v^\circ,W_T\rangle+o(1),\\
 \overline{W_T}&=0,\qquad
 \|\mathcal H^j W_T\|\le C_j\delta T^{-j}\quad(j=0,1,\ldots).
 \end{aligned}}\tag{1933}
$$
这个流与[式 (1800)](ROUND77_INTERIOR.md) 的条件平均力流不同。关键是也平滑 $F_x^\circ\cdot d$。以下支付其面导数，特别是 $\partial_s^2j$。

### 6.1 再一次壳间微分

下列壳内矩估计均在 (1924) 的区域成立。以 $\|\cdot\|_{r|}$ 表条件 $r$ 范数。由 (1922) 和 $\overline t=\alpha\tau$ 可得
$$
 \|D\|_{4|}+\|t/m\|_{2|}\le C,\qquad
 \|D-\overline D\|_{4|}\le C/\sqrt m,\qquad
 \|h\cdot F_x^\circ\|_{4|}\le C |h| .
 \tag{1934}
$$
给出细节。对 $D^2$ 用同一方差界得
$\operatorname{Var}(D^2)\le4\overline{D^4}/(\alpha-1)$，吸收后得四矩。对 $(D-\overline D)^2$ 得右端
$4\overline{(D-\overline D)^2D^2}/(\alpha-1)$，用 Cauchy、刚得的四矩和 (1921) 解二次不等式。$t\le\Delta\le C m$，故 (1922) 在该区域有固定正下界。于是线性位置量由强凸集中得最后一式，包括相邻内层的任意单位线性组合。

记点为固定 $x$ 和壳积分变量 $(q,\theta)$ 的 $s$ 微分，$\sigma=\tau(D-\overline D)$。则
$$
 \begin{aligned}
 \tau_s&=\tau(1-\tau\overline D),\quad
 \dot D=-\tau D^2/(\alpha-1),\\
 \|\sigma\|_{4|}+\|\dot\sigma\|_{2|}&\le C/\sqrt m,\\
 \partial_s^2\overline h
 &=\overline{\ddot h+2\sigma\dot h+(\dot\sigma+\sigma^2)h}.
 \end{aligned}\tag{1935}
$$
这里 $h$ 表被积观测。第二行用 $\partial_s\overline D=\overline{\dot D+\sigma D}$。末行用两次密度微分，且 $\overline{\dot\sigma+\sigma^2}=0$。对力的任意单位分量，点导数均为零，故 $|\nabla\tau_s|\le C/\sqrt m$。同样可证
$$
 \|\partial_s^2\overline{w_0}\|_{2,\mathcal B}
 \le C\delta/\sqrt m,\qquad \|\nabla\overline{q'}\|_{\rm op}\le C .
 \tag{1936}
$$
确实 $\dot p_I=\tau\theta/\sqrt{2t}$，$|\ddot p_I|\le C(t^{-1/2}+t^{-3/2})$。由 (1934) 有 $\|\dot p_I\|_{4|}+\|\ddot p_I\|_{2|}\le C/\sqrt m$。对 $\ddot w_0$ 的 Hessian 项用两次速度的四矩，其余用 Cauchy。内部动量至二阶导数的全二范数由 (1019) 的 Hermite 权给 $C\delta$。至于位置导数，在固定 $s$ 上沿单位方向 $b_0$ 微分壳密度，未居中的对数微分为 $-D\, b_0\cdot F_x^\circ$。与任意单位方向的 $q'$ 配对，用 (1934) 即得算子界。还由 (1923) 得 $|\partial_s\overline{q'}|\le C/\sqrt m$。

再微分 (1926) 的方程，右端为
$\partial_s^2\overline{w_0}-2\nabla\tau\cdot\partial_s j_*-\nabla\tau_s\cdot j_*$。
故 $\|\partial_s^2 j_*\|_{2,\mathcal B}\le C\delta/\sqrt m$。连同截断导数，得到
$$
 \|\nabla d\|+\sqrt m\,\|\partial_s d\|\le C\delta .
 \tag{1937}
$$
位置导数取全部分量的平方和。$d$ 的导数在此仍以 $(x,s)$ 为自变量。

### 6.2 变分增长只乘略高于二的矩

取 $r_n=\lceil K\log n/k_*\rceil$，$K$ 为足够大的固定常数，$1/p_n=1/2-1/r_n$。有
$$
 \|d\|_{p_n}+\|w_0\|_{p_n}+\|\nabla_{x,q,p_I}^{\rm orig} w_0\|_{p_n}
 \le C\delta .
 \tag{1938}
$$
末两项由 (1817) 前对原多项式的证明。具体地，(1019) 与 (1778) 给一阶导数二范数界。对普通次数至 $d_p$ 的每个分量，由强凸对数 Sobolev 及 (1778) 作用在平方上，四范数相对二范数至多 $\exp(C(d_p+1))$。插值只付 $\exp(C(d_p+1)/r_n)$，仍一致有界，因为 $d_p=O(k_*+\log\log n)$。对向量分量按平方和合并。$P_0$ 不增加这些代价。此处上标 orig 表普通原坐标导数。

为证第一项，可在 (1925) 的每个球上用如下维数一致界。若 $\mathcal N_s f=h$ 且满足 Neumann 条件，$2\le p\le3$，则
$$
 \|\nabla f\|_{L^p(e^{-e}dx)}\le C\|h\|_{L^p(e^{-e}dx)} .
 \tag{1939}
$$
将梯度方程
$(\mathcal N_s+\nabla^2 e)\nabla f=\nabla h$
乘 $|\nabla f|^{p-2}\nabla f$ 分部。左侧控制
$\nu^2\int|\nabla f|^p+\int|\nabla f|^{p-2}|\nabla^2 f|^2$，因边界项非负。右侧再分部时边界项为零，带权散度中全迹由方程直接换成 $h$。故右侧至多
$\int |h|^2|\nabla f|^{p-2}+(p-2)\int |h|\,|\nabla f|^{p-2}|\nabla^2 f|$，积分均带权。吸收一半并用 Hölder 即得，零梯度处可先正则化。由 (1923)、条件 Jensen 和刚证的多项式界，$\partial_s\overline{w_0}$ 在区域上的 $p_n$ 范数至多 $C\delta/\sqrt m$。先后应用 (1939) 于 (1925)、(1926) 即得 $j_*,\partial_s j_*$ 的所需界，再用 (1927)。

### 6.3 冻结变分与原热读数

固定 $x$ 的内部方程为
$\dot q=p_I,\ \dot p_I=-K_{II}q+P x-\epsilon q^{\odot3}$，
这里 $P x$ 是实际切键给的力，$\|P\|_{\rm op}\le C$。对面初始方向 $h$ 求变分，令位置变分减去 $K_{II}^{-1}Ph$。这样谐变分中恒定的外力精确消去。剩下的强迫只有
$-3\epsilon\operatorname{diag}(q(t)^2)$
乘未平移的位置变分。用谐能量等距和 Gronwall 得
$$
 \begin{aligned}
 \|C(q(t),p_I(t))\|_{\rm op}
 &\le H_t:=C\exp\left(C\epsilon\int_{[0,t]}\max_i|q_i(a)|^2\,|da|\right),\\
 \sup_{|t|\le T}\|H_t\|_{r_n}&\le C\delta^{-1/2}.
 \end{aligned}\tag{1940}
$$
第二行由真实冻结不变性、时间 Jensen 和强凸高斯尾。取 $K$ 充分大使 $(C n^3)^{1/r_n}\le C\exp(a k_*/2)$，再取 $c_0$ 充分小使 $C\epsilon T r_n$ 低于逐坐标高斯尾的固定指数。这里 $a$ 是 (1932) 前的常数。先平移是为了避免多付 $T$。

因而 (1938) 给 $\|C U_t w_0\|\le C\sqrt\delta$。这里须另外支付 $\overline{w_0}$ 的面导数，尤其在 (1924) 外。可避开对它作任何微分。只在 $w_0-C^*j$ 上取时间差。所有只依赖 $(x,s)$ 的函数在差中精确消去，留下
$$
 U_t W-W=(U_t w_0-w_0)
            -\big(U_t F_x^\circ-F_x^\circ\big)\cdot d .
 \tag{1941}
$$
更具体地，取 $b_0=w_0-F_x^\circ\cdot d$。$b_0$ 与 $W$ 相差一个逐壳常量，并且
$$
 \sup_{|t|\le T}\big(\|U_t b_0\|+\|C U_t b_0\|\big)\le C\sqrt\delta .
 \tag{1942}
$$
核对乘积微分。$U_t F_x^\circ=-g(q'(t)-\overline{q'})$。当 $C$ 打在 $q'(t)$ 上时用 (1940)、(1938)。打在 $\overline{q'}$ 上时用 (1936)、(1917) 和 $|\partial_s\overline{q'}|\le C/\sqrt m$，后一项乘 $F_x^\circ$ 的条件二范数至多多付 $C\sqrt b$。打在 $d$ 上时，固定 $s$ 的部分用 (1921) 和 (1937)，因为 $U_t$ 逐壳保测。余项条件二范数满足
$$
 \left\|\frac{F_x^\circ}{\tau}
     \big(U_t F_x^\circ\cdot\partial_s d\big)\right\|_{2|}
 \le C\sqrt b\,|\partial_s d|
 \tag{1943}
$$
由 (1934) 两次四矩即可，不要求起点与末点独立。用 (1937) 后付 $C\sqrt{b/m}\,\delta$。所有含 $d$ 及其导数的估计只在 (1924) 内使用。

最后取 $f_t=\int_0^t U_r b_0\,dr$。则 $\mathcal H f_t=U_t W-W$。用原生成元 $Lf_t=\mathcal H f_t+p_F\cdot C f_t$ 和 (1912) 的伴随方程，因 $\langle A,f_t\rangle=0$，
$$
 \begin{aligned}
 |\langle v^\circ,U_t W-W\rangle|
 &=|\langle v,U_t W-W\rangle|\\
 &\le z\|v\|\|f_t\|+\|Q_0 Ju\|\,\|C f_t\|\\
 &\le C |t|\sqrt{\delta/n}(1+\sqrt z),\qquad |t|\le T .
 \end{aligned}\tag{1944}
$$
强域可直接核对。先乘 $E$ 的光滑大能量截断，与 $\mathcal H$ 对易。固定板送截断至无穷，面导数打在截断上的项由 $F_x f_t$ 的二范数控制。此积可积，因为 $b_0$ 的修正紧支于 $(x,s)$，而多项式沿冻结轨道由守恒和正 pinning 按总能量多项式控制。紧集内按需平滑，面动量作高斯截断。由 (1942) 和 $\mathcal H f_t$ 的显式差即有图范数收敛。

对 (1944) 平均，误差至多 $C\sqrt\delta\, k_*/\log n$。再对平滑核分部，逐壳不变性及 (1915) 给 (1933)。没有对任意未知慢解使用统一逆界。

## 7. 可直接检验的剩余量

记 $\mathcal A_T=\int\varphi(r)U_{Tr}\,dr$，这是冻结内部流的平均，保持所有壳均值。将 (1933) 展开得到
$$
 \boxed{\displaystyle
 G-G_\ell=
 \langle v^\circ,\mathcal A_T w_0^\circ\rangle+
 g\,\mathbb E\left[
 d(x,s)\cdot\overline{v^\circ\,\mathcal A_T(q'-\overline{q'})}
 \right]+o(1).
 }\tag{1945}
$$
若取[式 (1911)](ROUND79_MATCH.md) 两个读数的差，便是 (1945) 两项和的四倍加 $o(1)$。没有要求两项分别消失。$d$ 在固定 $(x,s)$ 时已知。$v^\circ$ 仍来自有两面浴的完整响应。冻结只用于构造被测试的观测量和时间平均。

### 7.1 进一步消去整个线性位置反馈

(1945) 第二项的全部线性部分可以直接估计。令 $R q=q'$，$h=gK_{II}^{-1}R^t d$，它在每条冻结轨道上恒定。用真实内部方程和 $\overline{\mathcal H p_I}=0$，得
$$
 g\,d\cdot\mathcal A_T(q'-\overline{q'})
 =-\epsilon h\cdot\mathcal A_T(q^{\odot3})^\circ
   -\mathcal H b_T,\qquad b_T=h\cdot\mathcal A_T p_I .
 \tag{1946}
$$
括号外的居中与时间平均可交换。这里的 $K_{II}^{-1}$ 只逆给定谐刚度。常量位移 $Px$ 已在每个壳上精确消去。

在 (1924) 内，任意单位方向的 $p_I$ 壳内四范数一致有界，因为方向均匀且 $2t\le C m$。由 (1937)–(1940) 及与 (1943) 相同的两次四矩，
$$
 \|b_T\|\le C\delta,\qquad \|C b_T\|\le C\sqrt\delta,\qquad
 |\langle v^\circ,\mathcal H b_T\rangle|\le C\sqrt{\delta/n}.
 \tag{1947}
$$
具体地，微分 $p_I(t)$ 时用变分增长乘 $\|h\|_{p_n}$。微分 $h$ 时，固定 $s$ 的矩阵导数按平方和与壳上方向二矩配对，另一项至多付 $C\sqrt b\,\|\partial_s h\|$。最后同 (1944) 测 $b_T$ 本身，因 $\mathcal H b_T$ 逐壳均值为零。这样避免了将形式上的短时间端项乘未知长解范数。

剩下的力在源范数中还多一个小因子。对 $h\cdot q^{\odot3}$ 用 (1922) 在 (1924) 中给出的壳上位置 Poincaré，
$$
 \begin{aligned}
 \|h\cdot(q^{\odot3})^\circ\|^2
 &\le C\,\mathbb E\sum_i h_i^2 q_i^4
 \le C\|h\|_{p_n}^2
        \big\|\max_i |q_i|^2\big\|_{r_n}^2
 \le C\delta^2(\log n)^2 .
 \end{aligned}\tag{1948}
$$
末步由原 Gibbs 逐点高斯尾及 $r_n=O(\log n)$。于是最终有
$$
 \boxed{\begin{aligned}
 G-G_\ell&=\langle v^\circ,\mathcal A_T
                  (w_0^\circ-\epsilon h\cdot(q^{\odot3})^\circ)\rangle+o(1),\\
 \|\epsilon h\cdot(q^{\odot3})^\circ\|
 &\le C\epsilon\log n\,\delta=o(\delta).
 \end{aligned}}\tag{1949}
$$
第二行没有单独支付第一行中的相应读数。$h$ 的构造保留了能量导数和两面的真实符号。非线性项与 $w_0^\circ$ 一起平均。

**适用范围。** (1919) 对任意次数的真实冻结多项式核都给出一致下界。(1945) 在真实读数中支付了所有能量面均值，并把必须保留的反馈写为相邻位置的一阶条件矩。没有证明冻结流在壳上遍历，因而 $W_T$ 仍可能含不由能量给出的不变分量，亦可能含非零小频率。即使在高频处 (1933) 给很小的二范数，也不能直接乘 $\|v^\circ\|$。这正是尚未闭合的跨尺寸问题。全程没有全局 Gibbs 换测度，没有给体内增加噪声。

## 8. 数值核对和下一步

[程序](../scripts/check_energy.py)与[输出](../scripts/round80_energy.json)使用原四次势、单横点、16 个内点、两面位置 $(0.53,-0.31)$、$E=16$、$\nu^2=g=1$，先取 $\epsilon=0.2$，再核对 $0.45$。为区别固定能量、固定体积和固定内部相坐标三种导数，直接积分静态能量面。没有随机抽样或时间离散。

沿 $\beta=1+\mathrm i t$ 数值反演体积的 Laplace 变换。除去共同动量常数，变换为 $\beta^{-m/2-1}\int e^{-\beta\Phi(x,q)}dq$。插入力和力平方同算。用链转移求位置积分。两档分别为 72、112 点 Gauss–Hermite，频率步长 0.08、0.04，上限 6、9。用 $\Omega_e$ 加权求力均值。对 $x,s$ 作步长 0.0002 的中心差分，每次重新解 (1916)。核对 $\nabla e,\tau,\nabla\tau$ 和固定体积 Hessian，也检查 $\partial_s\tau=\tau(1-\tau\overline D)$。Hessian与直接微分体积所得的
$\overline{\Phi_{xx}}-\Omega_e^{-1}\partial_e(\Omega_e\operatorname{Cov}_{x,s} F_x)$
比较。另用 $j=(x_L,-x_R)(1+0.4(s-s_0))$，在基准 $s_0$ 固定内部位置动量微分，检验 (1928) 第一行及漏掉 $\partial_s j$ 的代价。

| $\epsilon$ | $\tau$ | 固定体积 Hessian 最小特征值 | 忽略体积导数的壳内均方根误差 |
|---|---:|---:|---:|
| 0.20 | 1.0013862 | 1.7082749 | 0.1451816 |
| 0.45 | 1.0186965 | 1.8081897 | 0.1382174 |

首次散度差分在 0.20、72 点报错 0.0532062。加密求积后不变，定位到程序把已经乘步长的方向又乘了一次步长。另在自查中补回 (1935) 从能量导数换到体积对数导数时的因子 $\tau$，并加入对应差分检查。改用单位方向后四组散度误差均小于 $10^{-9}$，固定体积各导数核对误差小于 $2\cdot10^{-8}$。记录为修正后两档，复算逐字节一致。求积没有区间误差包围，检验只覆盖坐标与局部积分恒等式。增长尺寸界由上面推导承担。此轮未新增轨道模拟，未经独立审稿，未运行 Lean 或 CI。

**下一步。** 直接估计 (1949) 中同一个壳上慢配对。可以先在给定 $w_0$ 的生成式中追踪三次力收缩，和 $h$ 所测的同一批内部力合并，再判断哪些分量能写成面导数费用可控的冻结 Hamilton 导数。仅用 (1948) 不能丢弃该项。只有对每个固定 $\ell$ 证明合计趋零，才能按[式 (262)](ROUND27_KINETIC_DC.md)取厚板系数。
