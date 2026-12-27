# 第四十轮　真实四次自相关的穿板前极限和必须返回的负量

目标仍为 (430) 的跨板零点差。取 $D=M^2,\ N=n+1,\ V=ND,\ M\asymp n,\ \epsilon^2 n\to\ell\in(0,\infty)$。宽度是物理时间的倒数。

本轮关口是[式 (469)](ROUND39_SIGNED_RESPONSE.md) 中近共振四次量的传播。预定单次碰撞给出一个自然候选，但它是否在原动力学中出现，以及能否单独解释零宽度，须分别检验。

动作是从 (422) 的精确源出发，构造到增长次数的真实正交多项式，直接估计代回预解方程的全范数误差。随后从零点比较的两端同时扣去这一段传播。

调用 (26)、(53) 后的共振面识别、(83)、(167)、(173)–(178)、(185)、(215)、(375)、(384)–(385)、(404)、(409)、(421)–(430)。保留实际端面和所有升降阶。用辅助谐传播计算多项式系数，不转移全局 Gibbs 密度。

先取任意 $s=s_n\downarrow0$ 且 $ns\to\infty$。随后另取更窄的 $z$，包括每块板的严格零点。下文还给出固定大 $ns$ 再让它增大的版本。没有把穿板前的近似误差直接送进零宽度逆。

代回后得到一个已定值的正项和一个带号返回。已知穿板尺度再缩窗时，这个返回严格为负，并有显式的最小绝对值。还须证明有限板先取直流后收到同样的返回。

## 1. 两个不同的极限值

以下 $T=-L$，$R_z=(z+T)^{-1}$，$\partial$ 为面动量梯度，$\Theta$ 为动量反转。$Y=Y_n$ 始终是 (422) 的真实第四正交阶位置量，$A_n(z)=\langle Y,R_zY\rangle$。有限板零处对本文的中心多项式用 (309) 的积分解。定义
$$
 \begin{aligned}
 h_{\rm bal}(k)
 &=\frac{w(k)}{2v(k)}
   =\frac{\Omega(k)\sin k_1}{a+2-4\cos k_1},\qquad
 a=7-2\cos k_2-2\cos k_3,\\
 B_\ell&=\ell q_3(h_{\rm bal}),\qquad
 c_\ell=C_{\rm free}-G_\ell^{\rm kin}(0+).
 \end{aligned}                                                    \tag{471}
$$
在 $v=0$ 处用连续式。$q_3(h)=\langle h,A_3 h\rangle$ 是[第一轮](ROUND1_CROSSING.md)的完整四腿差平方形式。这里 $B_\ell$ 包含动力学厚度。下文证明
$$
 \boxed{\quad
 \lim_{\substack{n\to\infty,\ s\to0\\ ns\to\infty}} A_n(s)=B_\ell,
 \qquad
 0<c_\ell\le\frac{C_{\rm free} B_\ell}{C_{\rm free}+B_\ell}<B_\ell .
 \quad}                                                          \tag{472}
$$
而 (430) 给 $z=\alpha\epsilon^2$ 先取尺寸极限再令 $\alpha\downarrow0$ 时的值为 $c_\ell$，按绝对差的两次上极限理解。因而真实四次自相关在这两种宽度上的极限严格分开。

先证不等式。$c_\ell>0$ 由 (443)。按 (404)，写 $E,O$ 为实际预定算子的静止输运偶、奇解，则
$$
 c_\ell=\int w E_L\,dk
       =\int_0^\ell\langle h_{\rm bal},A_-O\rangle\,dx .
$$
(384)–(385) 的输运等式也可直接由 (256)、(259) 展开面平方项得到，
$$
 c_\ell=2\int w E_L^2\,dk+
 \int_0^\ell\big[\langle E,A_+E\rangle+\langle O,A_-O\rangle\big]\,dx .
$$
首项至少为 $c_\ell^2/C_{\rm free}$，因为 $\int w=2C_{\rm free}$。对前一式用碰撞形式的 Cauchy 不等式，得
$c_\ell^2\le B_\ell(c_\ell-c_\ell^2/C_{\rm free})$。这给出 (472) 右半。以下不把该输运计算当作左半的证据。

## 2. 精确源有三条同点腿

用 (173) 的 Hartree 能量坐标，$K_H=K+3\epsilon\operatorname{diag}(c_i)$，$c_i=(K_H^{-1})_{ii}$，$a_i$ 为位置 $q_i$ 的系数列。$O_j$ 是按真实 Gibbs 正交化的最高次映射。张量用通常 Hilbert–Schmidt 范数，**不除体积**，记 $\|\cdot\|_j$ 含 $j!$ 的平方权。已把物理面积因子放进输入。

设 $M_f=S(K+3\epsilon cI)+\epsilon J$，依次使用 (400) 的全部截断系数、(408) 的反对称修正和 (421) 的延伸。由 (421)–(422)，
$$
 Y=O_4 X,\qquad
 X=-\frac{\epsilon}{2\sqrt D}
        \operatorname{Sym}\sum_i a_i^{\otimes3}\otimes (M_f q)_i .
 \tag{473}
$$
末腿指相应线性形式的列。事实上 $\epsilon\mathcal Y_n=-F^T M_f q$，取最高次即给 (473)，真实低次已由正交性固定。把未对称的末腿连同系数记作 $b_i$，则 $\sum_i\|b_i\|^2\le C_\ell$。这是因为 $\|S\|_{\rm op}$ 一致有界，且 (409) 给
$\epsilon\|J\|_{\rm HS}/\sqrt V\le C\sqrt\epsilon$。后一个量可以在有一致估计的系数计算中略去，构造精确源时始终保留。

记 $U_j(t)=e^{t\mathsf C_j}$ 为 (175) 的**带浴摩擦**谐系数传播。对任一同型四次输入 $X_b=\operatorname{Sym}\sum_i a_i^{\otimes3}\otimes b_i$，令 $|b|^2=\sum_i\|b_i\|^2$。对 $0\le t\le 2n$，
$$
 \begin{aligned}
 |\langle X_d,U_4(t)X_b\rangle_4|
   &\le C |d|\,|b|(1+t)^{-7/6},\\
 \left\|\int_0^{2n} f(t) U_4(t)X_b\,dt\right\|_4
   &\le C |b|\|f\|_{L^2}.
 \end{aligned}                                                    \tag{474}
$$
第一行的配对有两种。三条指定腿全配到另侧的三条指定腿时，逐元立方的两时位置协方差有绝对行列和界 $C(1+t)^{-7/6}$，由 (26) 和平方行列和界。另一个因子逐项至多 $\|d_i\|\|b_l\|$。若只配到两条，取两项最大值，另外两个交叉矩阵各有 Hilbert–Schmidt 范数界 $C|d|,C|b|$，因为位置行堆叠有界。第二行就是 (167)，也允许时间依赖的末腿，右侧改用相应平方积分。

## 3. 一列可直接代回真实方程的多项式

以下 $s\to0,\ ns\to\infty$，先假设 $s\le1,\ ns\ge2$。取固定 $C^1$ 非增截断 $\chi$，在 $[0,1/2]$ 为一，在 $[1,\infty)$ 为零。设
$$
 \begin{aligned}
 Z_0&=\int_0^n e^{-st}\chi(t/n)U_4(t)X\,dt,\qquad j_k=4+2k,\\
 a_k'&=2(7/5)^{k-1},\qquad r_k=s^{-1}e^{-a_k'},\\
 Z_k&=\epsilon\int_0^{r_k}e^{-st}\chi(t/r_k)
         U_{j_k}(t)\mathsf R_{j_{k-1}}Z_{k-1}\,dt\quad(k\ge1).
 \end{aligned}                                                    \tag{475}
$$
$\epsilon\mathsf R$ 是真实 $L$ 的精确最高升阶项，符号同 (176)。取 $m$ 最小使 $D^\prime_m=\sum_{k=1}^m a_k'\ge(3/2)\log(1/s)$，$D^\prime_0=0$，定义
$$
 Z=\sum_{k=0}^m O_{j_k}Z_k,\qquad e=(s+T)Z-Y .
$$
$m=O(\log\log(1/s))$，$a_m'\le 2+(3/5)\log(1/s)$，故各 $r_k\ge1$ 对充分小 $s$ 成立。$n+\sum r_k\le 2n$。本节要证
$$
 \boxed{\quad
 \|e\|=o(\sqrt s),\qquad
 \sqrt s\,\|Z-O_4 Z_0\|=o(1),\qquad
 \sqrt s\,\|Z\|\le C_\ell .
 \quad}                                                          \tag{476}
$$

**增长次数和预算。** 写 $p=\epsilon/\sqrt s$，$Q_k=p^k e^{-D^\prime_k/2}$，$Q_0=1$。先在 $p\le1$ 下计价。下列 $C_k$ 可逐行增大，统一取 $\exp(C_\ell(k+1)^6)$。由[第二十一轮](ROUND21_MACRO_DENSITY.md)第 2 节的累积量及 Gram 界，(173)–(176) 对所取次数均可使用这样的费用，因为
$\epsilon\exp(C_\ell(2m+7)^4)=o(1)$。这里用 $s\ge 2/n$。下文既不假定任意次数下的范数等价，也不把增长阶常数藏进 $o(1)$。

由 (167)、(177) 的两腿证明，
$$
 \|Z_k\|_{j_k}\le C_k s^{-1/2} Q_k,\qquad
 p_2(Z_0;0)\le C,\qquad
 p_2(Z_k;0)\le C_k p Q_{k-1}\quad(k\ge1).
 \tag{477}
$$
$p_2$ 也按此处不除体积的约定。说明首段长 $n$ 与以后各段不同的处理。首段用 (474) 的时间平方界，$e^{-st}\chi(t/n)$ 的二范数至多 $(2s)^{-1/2}$。两腿读取中必有一条属于同点三腿且至少一条同点腿未读，故按 (177) 保留基点标签，一条读最大元 (26)、(83)，另一条用行堆叠的有界性。直接积 $(1+t)^{-14/13}$ 得常数。允许追加任意剩余预算内的谐时长，最大元中的时间只会增加。

以后每段的范数由三腿时间平方界付 $\epsilon\sqrt{r_k}$。两条标记腿中若有新腿，按上段的可积界只付 $C_k\epsilon\|Z_{k-1}\|_{j_{k-1}}$。若都是旧腿，就在上一张量先追加本段时间和以后指定的时长作这对读取，其余另选一腿升阶。新三腿仍全在，故按 (167) 的时间依赖版本，代价至多 $C_k\epsilon\sqrt{r_k}$ 乘前一层的两腿上界。因 $r_k$ 递减，归纳给 (477)。所有选腿、对称化及阶乘费用计入上述 $C_k$，逐步相乘仍在所述增长预算内，见 (215) 的同一计数。

**方程误差。** 对 (475) 积分分部，左端点恰给输入，上一层的真实升阶因此精确抵消。只需付下列费用，以下均已除 $\sqrt s$。

1. 首段截断导数用 (474)，费用至多 $C e^{-sn/2}/\sqrt{ns}$。第 $k\ge1$ 段截断导数的时间二范数至多 $C/\sqrt{r_k}$，故费用至多
   $C_k p Q_{k-1} e^{a_k'/2}$。
2. 每层其余升降和同阶误差用 (176)。首层至多 $C(p+p^2)$，以后至多
   $C_k(p^2 Q_{k-1}+p^2 Q_k)$。
3. 末层尚未抵消的精确升阶至多 $C_{m+1}p Q_m/\sqrt s$，由 $Q_m\le s^{3/4}$ 得 $p\,s^{1/4-o(1)}$。

第一个费用中的 $D^\prime_{k-1}-a_k'$ 对大 $k$ 至少为 $c(7/5)^k$，故即使乘 $C_k$ 也可求和。第二项同理。合计有
$$
 \frac{\|e\|}{\sqrt s}
 \le C_\ell\left(p+\frac{e^{-sn/2}}{\sqrt{ns}}\right)
        +p\,s^{1/4-o(1)},\qquad
 \sqrt s\,\|Z-O_4Z_0\|\le C_\ell p .
 \tag{478}
$$
这证明 (476)。只用第四阶谐预解时，首个未抵消升阶按同样范数计价会有 $\epsilon/s$，在这里并不总趋零。增长层的作用正是处理这一项及后续全部误差。

## 4. 首段的极限及面积因子

记 $\|f\|_{E,z}^2=z\|f\|^2+\|\partial f\|^2$。由 (244)，
$\|R_s g\|_{E,s}\le\|g\|/\sqrt s$，所以
$$
 \|R_sY-Z\|_{E,s}=o(1),\qquad
 \|Z\|_{E,s}^2=\langle Z,Y\rangle+o(1)
               =\langle Z_0,X\rangle_4+o(1).
 \tag{479}
$$
第二步用 (476)，末步用真实正交和 (173)，其 Gram 费用至多 $C\epsilon/\sqrt s=o(1)$。(474) 保证末项有界。因 $A_n(s)=\|R_sY\|_{E,s}^2$，只需计算末项。这个论证避免了直接用 $\|Y\|\|R_sY-Z\|$ 所损失的 $s^{-1/2}$。

按 (474) 第一行可以先在固定时长计算两时配对，再积到无穷。$\epsilon J$ 由 (473) 后的平方界消失。其余末腿可先在固定距离截断，因为 (400) 的 Neumann 尾指数可和，$K_H^{\pm1/2}$ 也有一致指数行列界。具体而言，改变末腿堆叠范数 $\delta$ 至多改变配对 $C\delta(1+t)^{-7/6}$。固定时长时，$K_H$ 可换成 $K$，单腿传播和坐标差在算子范数中为 $O_t(\epsilon)$。再将各单腿矩阵以一致有界的有限距离矩阵逼近，费用由张量范数控制。对有限距离表达式，每单位体积的和只有趋零比例的基点见到端面，其他基点恰给无限晶格值。这里按体积平均是因为两侧系数合计带 $\epsilon^2/(4D)$，从而产生 $\epsilon^2 V/(4D)\to\ell/4$。撤去固定距离逼近即得到裸无限晶格的四次配对。

在法向采用 $e^{ik_1 j}$，(372) 的正弦变换给
$$
 \widehat S=-2i\sum_{m\ge1}\beta_m\sin(m k_1)
           =\frac{-2i\sin k_1}{a+2-4\cos k_1},\qquad
 \widehat{SK}=-2i\,\Omega h_{\rm bal}.
$$
写 $b(k)=\Omega(k)h_{\rm bal}(k)$。对称化的四个位置取平均，再乘 (473) 的负半因子，得到 $i\sum_i b(k_i)/4$，此处已提出 $\epsilon/\sqrt D$。故对每个固定 $t$，
$$
 \lim_n\langle X,U_4(t)X\rangle_4
 =\frac{4!\,\ell}{16}
 \int_{k_0+k_1+k_2+k_3=0}
     \left|\sum_{i=0}^3 b(k_i)\right|^2
     \prod_{i=0}^3\frac{\cos(t\Omega_i)}{\Omega_i^2}\,dk_0dk_1dk_2 .
 \tag{480}
$$
此式下标改为四个三维动量，积分是归一 Haar。四阶 Wick 配对的 $4!$ 已在张量内积中。因只含位置腿，所有两时线性配对都是上式中的余弦核。

对 (480) 先加 $e^{-u t}$ 在半轴积分，再令 $u\downarrow0$。由 (474) 这给出所需积分。四个余弦的十六项中只有六项二入二出可能共振，质量钉扎给第一轮的严格次可加性。反转两个出动量，$b$ 奇，故分子成为 $\left|\sum_i s_i\Omega_i h_{{\rm bal},i}\right|^2$，$s_i=(+,+,-,-)_i$。实时间积分给 $\pi\delta_{\rm reg}(\Phi)$，此处使用[第六轮](ROUND6_FIRST_COLLISION.md) (53) 后对同一正测度的撤宽证明，连续有界乘子可直接用，临界集没有另一个质量。总系数是
$$
 \frac{4!}{16}\frac6{16}\pi=\frac{9\pi}{16}.
$$
所以 $\langle Z_0,X\rangle_4\to B_\ell$，由 (479) 得 (472) 左半。交叉配对已在四腿和的模平方中全部计入。

## 5. 首段到达浴面的费用趋零

还要说明这个正量在解的哪一部分中。下面证明
$$
 \|\partial Z\|+\|\partial R_sY\|\longrightarrow0,\qquad
 s\|Z\|^2,\ s\|R_sY\|^2\longrightarrow B_\ell,\qquad
 s\langle\Theta Z,Z\rangle\longrightarrow0 .
 \tag{481}
$$

先在谐辅助内积中工作。记 $D_F$ 为面动量梯度在谐四阶 Wick 式上的作用。对任意 (474) 的末腿堆叠，令
$W_b=\int_0^n e^{-st}\chi(t/n)U_4(t)X_b\,dt$。用 (475) 首段的分部及谐耗散式，
$$
 s\|W_b\|_4^2+\|D_F W_b\|_{\rm harm}^2
   =\langle W_b,X_b\rangle_4+
     O\big(|b|^2 e^{-sn/2}/\sqrt{ns}\big)
   \le C |b|^2 .
 \tag{482}
$$
若再乘 $\chi(t/H)$，$1\le H\le n$，两种输出之差来自零初始权，因而能量式中没有 $X_b$ 项。对差权及 $(\partial_t+s)$ 作用后的权用 (474) 第二行，得到差的能量平方至多
$C|b|^2 e^{-sH/2}/\sqrt{sH}$（$sH\ge1$）。例如权的二范数至多 $C e^{-sH/2}/\sqrt s$，导数项至多 $C e^{-sH/2}/\sqrt H$。

取 $H=\sqrt{n/s}$。由 (482) 可先删去 $\epsilon J$，再删去距面至多 $C_0 H$ 的基点，它们的末腿堆叠范数平方至多 $C_\ell H/n$。对其余点，三条位置腿和余下末腿在基点周围有一致的指数行界，已计入 $\epsilon/\sqrt D$ 的共同系数。这里用 Neumann 级数在距离大于 $m$ 时只含长度至少 $m-O(1)$ 的项，给出与截断无关的指数界。带浴单腿漂移在同一类小指数权下行列和一致有界，时间 $t\le H$ 的传播代价至多 $C e^{C t}$。求面梯度至少有一条腿必须到面，其范数至多再乘 $C e^{-c C_0 H+C H}$。取 $C_0$ 足够大，即便对全部基点及时间作绝对和，余项也趋零，因为 $H\ge\sqrt n$。故
$\|D_F Z_0\|_{\rm harm}\to0$。由 (482) 的等式及第 4 节得
$s\|Z_0\|_4^2\to B_\ell$。

回到真实 Gibbs，用 (173)、(476) 得 $s\|Z\|^2\to B_\ell$。它已用完 (479) 的能量，故 $\|\partial Z\|\to0$。由 (479) 也得到实际解的前两个结论。这个步骤无需对增长阶逐个作面导数估计。

最后，固定 $t>1$，由预解恒等式
$$
 (t-1)s\langle\Theta R_sY,R_{ts}Y\rangle=A_n(s)-A_n(ts)\to0 .
$$
而 $\|R_{ts}Y-R_sY\|\le (t-1)\|R_sY\|/t$。再令 $t\downarrow1$，用 (479) 即得 (481) 最后一项。特别地 $Z$ 的动量偶、奇两个分量各占 $B_\ell/2$ 的极限平方范数（乘 $s$ 后）。这项抵消只在所证尺度使用。

## 6. 代回有限板先取直流，留下一个归一化的带号返回

由可计算的 (475) 构造
$$
 H_n=Y-TZ=sZ-e,\qquad
 \mathcal R_n(z)=\langle\Theta H_n,R_z H_n\rangle .
 \tag{483}
$$
这里 $H_n$ 是原板上的多项式。全式保留 $e$，也保留 $\epsilon J$ 和每个实际正交化项。由 (476)、(481)，
$$
 \frac{\|H_n\|^2}{s}\to B_\ell,\qquad
 \|H_n-sO_4Z_0\|=o(\sqrt s),\qquad
 \frac{\langle\Theta H_n,H_n\rangle}{s}\to0 .
 \tag{484}
$$
因此可以直接描述这个输入的大部分平方质量。这里的范数逼近没有被用来替换零宽度逆中的源。

对于任意 $z=z_n\ge0$，只要 $z/s\to0$，
$$
 \boxed{\qquad A_n(z)=B_\ell+\mathcal R_n(z)+o(1).\qquad}         \tag{485}
$$
证明如下。$A_n(z)$ 沿这些序列一致有界，在 $nz\le1$ 用 (427)，$nz\to\infty$ 用 (472)，若 $1\le nz\le C$ 则用 (428) 的 Poisson 核比较 $A_n(z)\le C A_n(1/n)$。由 $\Theta T\Theta=T^*$，逐板展开 (483) 得
$$
 \begin{aligned}
 \mathcal R_n(z)={}& A_n(z)-2\langle Y,Z\rangle+\langle\Theta Z,TZ\rangle\\
   &+2z\langle\Theta Z,R_zY\rangle-z\langle\Theta Z,Z\rangle
                       +z^2\langle\Theta Z,R_z Z\rangle .
 \end{aligned}                                                    \tag{486}
$$
零处可从右取极限，均为中心多项式。第二行至多
$2\sqrt{z A_n(z)}\,\|Z\|+2z\|Z\|^2=o(1)$。由 $TZ=Y-sZ+e$，(476)、(479) 和 (481) 给第一行后两项合计 $-B_\ell+o(1)$。这就证明了 (485)，包括每板先取的零点。对 $0\le z\le C/n$ 误差一致。

同时，在 $0\le z\le C/n$ 有
$$
 \langle H_n,R_z H_n\rangle=A_n(z)+o(1).                         \tag{487}
$$
事实上 $R_z H_n=R_zY-Z+zR_z Z$。按 $\|\cdot\|_{E,z}$，后两项合计至多
$\|\partial Z\|+2\sqrt z\|Z\|=o(1)$。用真实能量式即得。比较 (485) 与 (487) 可见，左端的动量反转在实际极限中会改变一个非零常数。

令 $r_\ell=c_\ell-B_\ell$。结合 (430)、(472)，得到以下三个结论。
$$
 \begin{aligned}
 \mathcal R_n(z)&\longrightarrow 0
     &&(nz\to\infty,\ z/s\to0),\\
 \lim_{\alpha\downarrow0}\limsup_n
       |\mathcal R_n(\alpha\epsilon^2)-r_\ell|&=0,
     &r_\ell&\le-\frac{B_\ell^2}{C_{\rm free}+B_\ell}<0,\\
 \limsup_n|G_n^{\rm prep}-G_\ell^{\rm kin}(0+)|
    &=\limsup_n|\mathcal R_n(0)-r_\ell| .
 \end{aligned}                                                    \tag{488}
$$
第一行由 (472)、(485)。第二行给出实际返回在指定先缩放再缩窗读法中的符号、大小和目标值。第三行严格保留原极限次序。具体地，(427) 和 (485) 给 $G_n^{\rm prep}=C_{\rm free}-B_\ell-\mathcal R_n(0)+o(1)$。还有一个有限板先取直流就成立的单边结果，由 (427)、$G_n^{\rm prep}\ge0$，
$$
 \limsup_n\mathcal R_n(0)\le C_{\rm free}-B_\ell .                 \tag{489}
$$
故当 $\ell>C_{\rm free}/q_3(h_{\rm bal})$ 时，即使还没有微观零点接合，也已能排除零点没有负返回的情形。

## 7. 在真实时间中区分直接传播和返回

还有一个可检验的时间结论。写 $P_t=e^{-tT}$ 为真实同浴半群。对每个固定 $K<\infty$，在 $0\le r\le K$ 上一致有
$$
 \boxed{\quad
 s^{-1}\langle H_n,P_{r/s}H_n\rangle\to B_\ell e^{-r},\qquad
 s^{-1}\langle\Theta H_n,P_{r/s}H_n\rangle\to0 .
 \quad}                                                          \tag{490}
$$
时间用 $1/s$ 归一。这里的指数函数对应 (475) 的指数权，不宣称原四次量 $Y$ 按单指数衰减。

令 $u=R_sY$。由 (476)、(479)，$H_n=su+o(\sqrt s)$。在 (490) 及其对固定 $t>0$ 的 Laplace 变换中可以作此替换，因为所用的时间传播为收缩，变换宽度为 $ts$。先求第二个变换，
$$
 s^2\langle\Theta u,R_{ts}u\rangle
 =s^2\langle Y,R_s^2R_{ts}Y\rangle=o(1).
$$
对 $t\ne1$，由 $R_sR_{ts}=(R_s-R_{ts})/((t-1)s)$ 用两次部分分式，结论由 (472) 和
$s\langle Y,R_s^2Y\rangle=s\langle\Theta u,u\rangle\to0$ 得到。$t=1$ 用变换在紧正区间上一致有界的一阶导数逼近。

对第一个变换写 $U=R_{ts}u$。极化 (244) 给
$$
 (1+t)s\langle u,U\rangle
 =\langle Y,U\rangle+\|u\|^2-2\langle\partial u,\partial U\rangle .
$$
右侧乘 $s$ 后，第一项由同一预解恒等式趋零（$t=1$ 直接用 (481)），末项由 $\|\partial u\|=o(1)$ 和 $\|\partial U\|\le\|u\|/\sqrt{ts}=O_t(1/s)$ 趋零。因此第一个变换趋于 $B_\ell/(1+t)$。

为从变换回到逐时结论，取 $H_n/\sqrt s$ 的平稳双侧频率正测度，将频率除以 $s$ 得 $\nu_n$。全质量趋于 $B_\ell$。以上变换给
$$
 \int\frac{t}{t^2+x^2}\,d\nu_n(x)\ \longrightarrow\ \frac{B_\ell}{1+t}.
$$
取大的固定 $t$ 并乘 $t$，近似全质量，因而紧。偶测度由这些核唯一确定，例如再用 (431) 的变量替换与部分分式。唯一极限为 $B_\ell\,dx/[\pi(1+x^2)]$。故 Fourier 变换在紧区间上一致收敛，得到 (490) 首式。由平稳性，两个时刻的 $H_n/\sqrt s$ 的均方差是首个相关函数的零值减时间差处值的两倍。因此 Cauchy 给第二个相关函数在紧区间上渐近等度连续，它也一致有界。任一局部一致子列极限的 Laplace 变换恒为零，证明第二式。

于是对任意固定 $K$ 和任意 $z\ge0$，下式误差对 $z$ 一致，
$$
 \mathcal R_n(z)=
   \int_{K/s}^\infty e^{-zt}\langle\Theta H_n,P_t H_n\rangle\,dt+o(1).
 \tag{491}
$$
在被删掉的 $[0,K/s]$ 上，甚至绝对值积分也趋零。零处的无限积分由 (309) 逐板保证。可以把 (491) 直接代入 (488) 和 (489)。还可选一个充分慢趋无穷的 $K_n$ 作对角化，但没有为任意增长的 $K_n$ 证明此结论。

原 $Y$ 自身也有不依赖多项式构造的时间读法。对任意 $t_n\to\infty,\ t_n/n\to0$，
$$
 \frac{1}{2t_n}\mathbb E_\mu
      \left(\int_0^{t_n}Y(X_r)\,dr\right)^2\ \longrightarrow B_\ell .
 \tag{492}
$$
取 $s=1/t_n$，由 (472) 对每个固定 $u>0$ 有 $A_n(us)\to B_\ell$。在 (431)–(432) 的证明中以这个单序列及 $B_\ell$ 代入即得。和 (432) 的 $c_\ell$ 比较，记录方差在这两种时长上的极限也严格分开。

## 8. 源的大小可以固定在穿板归一化下

若希望待估源在改变板厚时有一致范数，可先取充分大的固定 $b$，在 (475)、(483) 取 $s=b/n$，用 $H_{n,b}$ 标记相应输出。记 $\widehat H_{n,b}=\sqrt n H_{n,b}$，则
$$
 \limsup_n\|\widehat H_{n,b}\|\le C_\ell\sqrt b,\qquad
 \mathcal R_{n,b}(z)=
 \int_0^\infty e^{-nzr}
 \langle\Theta\widehat H_{n,b},P_{nr}\widehat H_{n,b}\rangle\,dr .
 \tag{493}
$$
并且对每个固定 $C$，
$$
 \lim_{b\to\infty}\limsup_n
 \sup_{0\le z\le C/n}
 |A_n(z)-B_\ell-\mathcal R_{n,b}(z)|=0 .
 \tag{494}
$$
第一式由 (478) 以及 $H_{n,b}=sZ-e$。第二式可直接反证。若失败，选 $b_j\to\infty$，再选足够大的 $n_j$ 使误差有正下界且 $b_j/n_j\to0$，违反任意序列的 (485)。同理 (490) 在先取尺寸上极限再令 $b\to\infty$ 的绝对误差意义成立。因此对固定 $K$，(493) 的下限可改为 $K/b$，在 (494) 的同一次序只付趋零误差。这些结论没有要求先知道 $\mathcal R_{n,b}(0)$ 的尺寸极限。

对固定且足够大的 $b$，即使不让 $b\to\infty$，也可在两宽度相减时精确消掉 (486) 第一行中的两个静态数。具体写
$K_{n,b}(r)=\langle\Theta\widehat H_{n,b},P_{nr}\widehat H_{n,b}\rangle$。对任意固定 $L\ge0$，
$$
 \limsup_n |G_n^{\rm prep}-G_\ell^{\rm kin}(0+)|
 =\lim_{\alpha\downarrow0}\limsup_n
 \left|\int_L^\infty(1-e^{-\alpha\epsilon^2nr})K_{n,b}(r)\,dr\right| .
 \tag{495}
$$
因为 $\|Z\|\le C_{\ell,b}\sqrt n$，(486) 第二行在 $z=\alpha\epsilon^2$ 上只付 $O_{\ell,b}(\sqrt\alpha+\alpha)$。另由 (493)，删去 $[0,L]$ 至多付 $C_{\ell,b}\alpha L^2$。再用 (430) 即得。这里完整的被积相关函数在全部时间上有一致幅度上界；尚缺的是长时间的带号积分估计。

## 9. 原四次量本身在穿板时间上必须有负相关

这个结论不用 (483) 的换源。写 $C_n^Y(t)=\langle Y,P_t Y\rangle$。取任一偶的实光滑函数 $\psi$，在正半轴非增，$[0,1]$ 恒一，$[2,\infty)$ 恒零。定义
$$
 I_n(T')=\int_0^\infty\psi(t/T') C_n^Y(t)\,dt .
$$
则有
$$
 \begin{aligned}
 I_n(T_n)&\longrightarrow B_\ell
       &&(T_n\to\infty,\ T_n/n\to0),\\
 \lim_{b\to\infty}\limsup_n |I_n(n/b)-B_\ell|&=0,\qquad
 \lim_{R\to\infty}\limsup_n |I_n(Rn)-c_\ell|=0 .
 \end{aligned}                                                    \tag{496}
$$

证明用 (428) 中 $Y$ 自身的正测度 $\rho_n$，不要求时间协方差始终非负。置 $u=1/T'$，$f(x)=\int_0^\infty\psi(r)\cos(xr)\,dr$，则
$$
 I_n(T')=\int f(x)\,\frac{\rho_n(u\,dx)}u .
$$
$f$ 快速衰减，$\int_{\mathbb R} f(x)\,dx=\pi$，因为 $\psi(0)=1$。对首行，(472) 给 $A_n(tu)\to B_\ell$ 对每个固定 $t>0$ 成立。依 (431) 的证明，在紧化变量 $(1+x^2)^{-1}$ 上，加权测度 $\rho_n(u\,dx)/(u(1+x^2))$ 收敛到 $B_\ell\,dx/[\pi(1+x^2)]$ 的推前。$(1+x^2)f(x)$ 正好给连续测试。第二行第一式由首行对角化，论证同 (494)。末式用 (430) 重复加权测度的论证，这次 $u=1/(Rn)$，因此 $A_n(tu)$ 的极限常数为 $c_\ell$。由于 $\epsilon^2n\to\ell$，用固定参数 $t/(R\ell)$ 乘 $\epsilon^2$ 的相对宽度误差为 $o_n(1)$，(428) 中的 Poisson 核也只有同阶相对误差。

于是对每个 $\eta>0$，存在与 $n$ 无关的 $0<d<L<\infty$ 和一个光滑权 $0\le g\le1$，支撑在 $[d,L]$，满足
$$
 \boxed{\begin{aligned}
 \limsup_n\left|\int_{dn}^{Ln}g(t/n)\,C_n^Y(t)\,dt
                     +(B_\ell-c_\ell)\right|&\le\eta,\\
 \liminf_n\int_{dn}^{Ln}[C_n^Y(t)]_-\,dt
     &\ge B_\ell-c_\ell-\eta
      \ \ge\ \frac{B_\ell^2}{C_{\rm free}+B_\ell}-\eta .
 \end{aligned}}                                                   \tag{497}
$$
取充分大的固定 $R,b$，$g(r)=\psi(r/R)-\psi(br)$，$d=1/b,\ L=2R$。两式由 (496) 相减及 $[x]_-=\max(-x,0)$ 得到。因此对充分大的每块板，原同浴相关在某些穿板时刻为负。没有主张整个区间同号，也没有把这里的四次相关当成浴净热自身的逐时相关。

最后可以从原式中完整删去任意固定倍数的穿板时间，将带号误差放在严格晚于该时间的部分，
$$
 \boxed{\displaystyle
 \limsup_n|G_n^{\rm prep}-G_\ell^{\rm kin}(0+)|
 =\lim_{R\to\infty}\limsup_n
 \left|\int_{Rn}^\infty[1-\psi(t/(Rn))]\,C_n^Y(t)\,dt\right| .
 }                                                               \tag{498}
$$
这是逐板用 $A_n(0)=\int_0^\infty C_n^Y(t)\,dt$ 减去 (496) 末式，再用 (430)。上限可改为 $\exp(C N\log(2N))$，充分大的固定 $C$ 即可。由 (309) 取四次时间衰减，配合 (458) 前对 $Y$ 的四范数界，删去的绝对尾一致趋零。这里保留 $[Rn,2Rn]$ 中明确的过渡权，未证明任意尖锐截断的等价性。

## 10. 数值核对与证明范围

[核对脚本](../scripts/check_resonant_source.py)和[逐组数据](../scripts/round40_resonant_source.json)检验 (480) 中完整四腿和与只取对角平方的差别。计算每单位 $\ell$ 的无限晶格表达式，用三维周期网格和时间权 $\exp[-(\sigma t)^2/2]$ 近似。FFT 计算对角和交叉项。另在每轴 3、4 点的小网格直接枚举全部动量三元组，解析积分十六种余弦符号，再独立按 $9\pi/16$ 算二入二出。两个小网格的全符号结果与 FFT 差均低于 $10^{-14}$，二入二出系数单独相符。程序为确定性求积，需 NumPy。

每轴 80 点、时间步长 0.4、$\sigma=0.05$ 时，对角约 $0.000706178$，交叉约 $-0.000139963$，总量约 $0.000566214$。从 64 点增至 80 点，总量改动小于 $5\,10^{-11}$。48 点网格另用步长 0.32 复核。相同的 80 点网格将 $\sigma$ 从 0.1 降至 0.05，总量改变约 $1.72\,10^{-6}$。这些是有限平滑宽度的辅助数值，没有据此认证零宽度常数或给出 (489) 的数值阈值。由 $\langle v,h_{\rm bal}\rangle=C_{\rm free}$ 和 (254) 的 Cauchy 界，$\ell>K_{3,11}/C_{\rm free}$ 已是 (489) 严格为负的一个解析充分条件。

在固定参数的 $n$ 上，数值部分没有重跑原链长轨道。这里要判别的是共振表达式中交叉项的系数和符号，直接枚举符号与 Fourier 求积可独立核对这两项。

**正确性核对。** (472)、(481)、(490)、(492)、(496)–(498) 使用完整真实动力学。辅助传播只用于构造试探和估计代回真实方程的残差，未使用全局 Gibbs 密度转移。任意 $s\to0,ns\to\infty$ 的结论包括非常慢的尺度分离。零处使用的 (483) 保留整个余项，(484) 的范数近似只在有独立费用估计处使用。数值计算只核对共振表达式。未运行 Lean 或 CI。

**对主线的作用。** 已区分穿板前的精确单碰撞值和穿板后必须收到的负返回，并在真实时间中给负相关积分下界。以原源工作时，(498) 只需控制任意多个穿板时间之后的带号尾。若需穿板归一化下一致有界的源，可以改用 (495)。负返回本身不能再被整体估成零。两种读法尚未排除更晚的额外贡献。[异温稳态的深层控制](ROUND30_HIGH_ENERGY.md) (299) 仍独立开放。
