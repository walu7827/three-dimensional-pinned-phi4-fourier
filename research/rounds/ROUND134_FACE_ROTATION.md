# R134　浴面动能产生的四次传递与真实法向电流

仍取原三维确定性四次晶格、真实 Gibbs、两张 Langevin 浴面与横向周期，单位参数。$b=\sigma/M$，$\|b\|=1$，$T=-L$，$\partial$ 为两面动量梯度。先取温差导数、逐板零频，再令 $M\asymp n,\ n\epsilon^2\to\ell$，最后才考虑厚板极限。本轮直接比较原热响应中由对角动能激发四次涨落的所有往返。原模型的力、平衡及观测量始终不变。

## 1. 立方力回归的精确系数

写 $\Sigma=\mu[qq^\top]$，$H_1=\mu[q^{\circ3}q^\top]\Sigma^{-1}$，$\xi=q^{\circ3}-H_1q$，$\Gamma_{ij}=\mu[\xi_i\xi_j]$。全场变号对称使 $\xi_i=O_3[q_i^3]$ 成为真实纯三次。$C_H=K_H^{-1}$ 是同浴自洽 Hartree 的协方差，逐元素立方用 $\circ3$ 表示。对真实力 $F=K_0q+\epsilon q^{\circ3}$ 作一次位置分部，
$$
 H_1=3\operatorname{diag}(\Sigma_{ii})-\epsilon\Gamma,\qquad
 \|\Gamma-6C_H^{\circ3}\|_{\rm op}\le C\epsilon .                 \tag{3024}
$$
事实上 $\mu[\xi_i F_j]=\mu[\partial_j\xi_i]=3\Sigma_{ii}\delta_{ij}-(H_1)_{ij}$，左端与线性位置正交，恰为 $\epsilon\Gamma_{ij}$。第二式将 [R20 式 (173)](ROUND20_TRUE_ENDPOINT.md) 的真实三阶 Gram 限制到同点三槽。映射 $d\mapsto\sum_i d_i(C_H^{1/2}e_i)^{\otimes3}$ 一致有界，因为在三个槽上施有界变换之前各同点张量正交。谐 Gram 即 $3!C_H^{\circ3}$。去掉两矩阵对角不改变误差的阶。这里得到的是沿整列板统一的算子范数界，不需微扰有限板的无限时间半群。

## 2. 全板逐点动能到四次的耦合可以转到二次块

在任意选定格点集上定义等距嵌入 $D d=\sum_i d_i(p_i^2-1)/\sqrt2$；也可在其系数空间再取任一实正交子空间。取 $W=\Pi_4 T DD^*$，只选这部分二至四次耦合。对位置势减其真实均值，以 $d$ 在未选站点延零，定义
$$
 \begin{split}
 \Phi d&=-\sqrt2\epsilon\sum_i d_i(q_i^4/4-H_{1,ii}q_i^2/2)^\circ,\qquad
 K=\Phi D^*,\\
 E_0 d&=\sqrt2\epsilon^2\sum_i d_i p_i\sum_{j\ne i}\Gamma_{ij}q_j,\qquad E=E_0D^*,\\
 W&=TK+E,\quad K^2=0,\quad \|K\|\le C\epsilon,\quad\|E\|\le C\epsilon^2 .
 \end{split}                                                       \tag{3025}
$$
作用于 $Dd$ 的真实四次部分是 $\sqrt2\epsilon\sum_i d_i p_i\xi_i$。代入 (3024) 并对 $\Phi$ 求导给等式。独立的 $p_i$、强凸位置 Poincaré 及一致六阶单站矩给 $\|\Phi d\|\le\|\nabla_q\Phi d\|\le C\epsilon\|d\|$。$E_0$ 的界用各行的平方和、$\|\Sigma\|\le1$ 和 (3024)。不同格点动量正交，没有多付体积。若由 $\Gamma_{ij}$ 改用 $6(C_H)_{ij}^3$，所得 $E_H$ 与 $E$ 的范数差至多 $C\epsilon^3$。$E$ 和 $E_H$ 的两端都是真实二次。

用 $[X]_{\rm sk}=X-X^*$，$V=I-K$，定义 $B_{\rm cut}=B-[W]_{\rm sk}$。基线 $B$ 首先取原 $T$。也可以直接取 [R133 式 (3016)](ROUND133_SYMMETRIC_RETURN.md) 所用的比较算子。该算子在不超过四次的纯位置函数上仍与 $T$ 相同，在对角纯二次动能上也未改动生成元的作用。具体地，R132 (3000) 的 $W^*$ 只读六次，$W$ 在这些位置函数上为零；R133 的梯度投影只读单动量，所选两个输入都与它正交，原四至六次反对称块也湮灭它们。于是 $BK=TK,\ B^*K=-BK$。有
$$
 B_{\rm cut}+[E]_{\rm sk}=V^*BV,\qquad
 B_{\rm cut}=V^*(B-[E]_{\rm sk})V,\qquad V^{-1}=I+K .               \tag{3026}
$$
由 $K^*BK=0$、$K^*B=-(BK)^*$ 展开即得，第二式另用 $E,E^*$ 均湮灭位置函数。有限秩变换保持生成元域，耗散仍为 $\partial^*\partial$。右端修正后的算子删净了选定对角动能的原二至四次顶点及其回程，仅在二次块增加 (3025)。两端面散度源对 $V^{-*}$ 不变。以 $H=V^{-*}V^{-1}$ 在预解中插入 $zH$，同 R133 (3013) 得修正后逐板热直流与 $B$ **完全相等**。逐板收敛先在原 $T$ 的多项式热源上用 R31 (309)；若用 R133 的基线，先经 R132 的有限秩延拓，再经 R133 的合同变换。正实宽时，若某端原解有界，加质量后仍有界，由预解恒等式和 $z\|(B+zH)^{-1}\|\le C$ 即得。结论覆盖全板所有对角动能，不涉及异点 $p_i p_j$ 的发射，也没有按普通范数删去深处的 $E$。

## 3. 浴面上可完全删去，穿越时间与零频各付多少

现在只选两浴面上的对角动能，可同时取全部 $2M^2$ 个方向。写 $m_B(z)=\langle b,(B+z)^{-1}b\rangle$，$\mathcal J_t$ 为 R133 的三角时间积分。由于 $E_0 d$ 仍只含原站点 $i$ 的动量，真实分部给
$$
 \|D^*y\|\le C\|\partial y\|,\qquad
 \|E_0^*y\|\le C\epsilon^2\|\partial y\|,\qquad
 |\langle v,[E]_{\rm sk}y\rangle|\le C\epsilon^2\|\partial v\|\,\|\partial y\| .
                                                                    \tag{3027}
$$
对 $D$ 的面散度原像用 $d_i p_i/\sqrt2$，对 $E_0$ 用 $\sqrt2\epsilon^2d_i\sum_{j\ne i}\Gamma_{ij}q_j$。两组原像的行平方和一致受控。相同论证对 $E-E_H$ 给 $C\epsilon^3$。两侧面耗散能量式与一次预解恒等式遂给 $B-[E]_{\rm sk}$ 与 $B$ 的热差在整个右半平面至多 $C\epsilon^2$。逐板零宽也成立，存在性可由面散度端的有限秩预解式得到：去掉 $\epsilon^2$ 的小系数后两类面端的全部压缩预解一致有界，零宽逐板存在，有限秩分母对小 $\epsilon$ 可逆。未使用全板统一谱隙。

原面散度解还满足 $\|\partial y\|\le C,\ \|y\|\le C/\sqrt{\Re z}$，质量为 $H$ 时也成立。因为 $H-I=K+K^*+K^*K$，前两项各有一个面端 $D^*$，最后一项有两个。将 (3026) 的质量差夹在两个解之间，并与热预解本身的一致界取较小者，得对 $\Re z>0$
$$
 |m_{B_{\rm cut}}(z)-m_B(z)|
 \le C\epsilon^2+C\min\{1,\ |z|(\epsilon/\sqrt{\Re z}+\epsilon^2)\}.
                                                                    \tag{3028}
$$
因此 $|m_{B_{\rm cut}}(0)-m_B(0)|\le C\epsilon^2$。在 $\Re z=1/t$ 的竖线上逆变换 $m(z)/z^2$，除以 $t$。依 (3014) 的可积核，若 $a_t=\epsilon/\sqrt t+\epsilon^2/t\le1$，则
$$
 |\mathcal J_t^{B_{\rm cut}}(b,b)-\mathcal J_t^{B}(b,b)|
 \le C[\epsilon^2+a_t\log(e/a_t)] .                                 \tag{3029}
$$
对 $t\ge c n$，这是 $O_{\ell,c}(n^{-1}\log n)$，在真正逐板 DC 为 $O_\ell(n^{-1})$。它估的是删掉整个面上这类发射及接收后净热的带号变化，传播中可有任意次返回。相同 Hartree 参考保持原样。于是 (3016) 的早窗与逐板零宽两处均可改用 $B_{\rm cut}$，保持同一 $o(1)$。若要计算浴面这一部分更精细的 DC，可先在 $B_{\rm cut}$ 中加回 $[E_H]_{\rm sk}$，与 $B$ 的逐板热差至多 $C\epsilon^3$：将第二式 (3026) 用于剩下的 $E-E_H$ 即可。全板 (3026) 的精确修正与浴面上 (3027) 的小量用途不同。

## 4. 原始带号面源所留下的真实电流

为单独确定刚由热源发出的部分，取 $B=T$，$DD^*=|b\rangle\langle b|$。记 $R=(T+0)^{-1}$ 表示所需逐板解，$m=\langle b,Rb\rangle=1/2-G_n$，$e_b=Eb$，$x=\langle e_b,Rb\rangle$，$v=\langle e_b,R e_b\rangle$。$e_b$ 对动量为奇，$b$ 为偶，故 $\langle b,R e_b\rangle=-x$。(3026) 和秩二预解恒等式给
$$
 G_n^{\rm cut}-G_n
 =m-\frac{m}{(1+x)^2+mv}=2mx+O(\epsilon^4),\qquad
 |x|\le C\epsilon^2,\quad 0\le v\le C\epsilon^4 .                    \tag{3030}
$$
为核对符号，$[E]_{\rm sk}=|e_b\rangle\langle b|-|b\rangle\langle e_b|$。设 $m',x'$ 是 $(T-[E]_{\rm sk})^{-1}b$ 的两项读数，满足 $(1+x)m'=m(1-x')$，$(1+x)x'=x+vm'$。这给出上式。$G_n^{\rm cut}$ 是辅助算子的热读数，未另赋一个微观热浴。

置 $\eta_i=+1,-1$ 为左、右面符号，$a_{ij}=\langle p_i q_j,Rb\rangle$。由 (3024)、(3027)，对原动力学、沿整列板，
$$
 x=\frac{6\epsilon^2}{M}\sum_{i\in F}\eta_i\sum_{j\ne i}
                (C_H)_{ij}^3 a_{ij}+O(\epsilon^3),\qquad
 a_{ij}=-a_{ji}.                                                     \tag{3031}
$$
反对称性来自 $T^*(q_iq_j)=p_iq_j+p_jq_i$ 与 $\langle q_iq_j,b\rangle=0$。因此同一面上的两个格点相互抵消。设 $i^+$ 是浴面站 $i$ 正向入板的法向最近邻，$c_\perp=(C_H)_{i,i^+}$ 与面和横向点无关。对这部分有
$$
 M\eta_i a_{i,i^+}=G_n,\qquad
 x=12\epsilon^2 c_\perp^3 G_n+
   \frac{6\epsilon^2}{M}\sum_{i\in F}\eta_i
          \sum_{j\text{ 不在同面},\ j\ne i^+}(C_H)_{ij}^3a_{ij}
       +O(\epsilon^3).                                               \tag{3032}
$$
证明从左面整层能量 $h_L$ 出发，将跨层弹簧能均分，层内能量全部计入。$T^*h_L=-\sum_{i\in L}J_{i,i^+}+\sum_{i\in L}(p_i^2-1)$，其中 $J_{ij}=-(p_i+p_j)(q_j-q_i)/2$；横向流在层上求和为零。$\langle h_L,b\rangle=M/2$，镜像奇性给 $\langle\sum_{i\in L}(p_i^2-1),Rb\rangle=Mm$，且 $\langle J_{ij},Rb\rangle=-a_{ij}$。用横向平移对称逐点分配，再反射到右面得式。这里保留的长距离权重乘的仍是**真实**稳态矩；不能把它们默认为同浴谐值或全部同号。邻项的系数是原电导的显式倍数，不据此反解完整电导。

## 5. 数值核对与关口

* [真实 Gibbs 有限次数矩阵](../scripts/check_diagonal_heat.py)分别用位置积分构造立方力协方差和原生成元。三、四层单柱，四次与六次截断的[数据](../scripts/round134_diagonal_heat.json)核对 (3024)–(3026)、复原后的零宽、未修正的正宽及 (3030) 的符号。三层 $\epsilon=.1$ 的六次矩阵中，删去 $b$ 发射的电导变化约 $0.00007741852$，一次近似 $2mx$ 约 $0.00007741904$。有限矩阵只验证相应截断。
* [四块三维谐板](../scripts/check_face_current_weight.py) 独立求解双浴 Lyapunov 方程。[$(n,M)=(9,5)$](../scripts/round134_face_current_weight.json) 的全加权电流读数为 $3.6836\,10^{-5}$，首条法向键给 $3.5394\,10^{-5}$，其它站点合计非零。这是把动力学也取为 Hartree 的对照。
* [原三维双浴轨道](../scripts/check_nonlinear_face_rotation.py) 用真实 Gibbs 拒绝采样，两块板各 4096 个独立初态，同一 OU 创新耦合 $1/32,1/16$ 两步长。以时间反演测 (3031) 去掉 $\epsilon^2$ 后的三角窗读数。[$(n,M)=(5,3)$、$t=10$](../scripts/round134_nonlinear_face_rotation.json) 的总量为 $(1.01\pm1.37)10^{-5}$，最近邻为 $(2.00\pm0.63)10^{-5}$，总量配对步长差为 $(0.030\pm0.027)10^{-5}$。误差为独立轨道一个标准误，未分辨完整总量的符号，不外推到 DC。

**主线状态。** 原热差 (3016) 中，浴面上所有单站对角动能进入四次层的往返现已可以一并略去，或以 (3024) 的二次修正保留其更精细读数。未动的异点动能、位置动量混合输入以及它们在 (3019)、(3023) 中的带外返回仍可传热。下一步须由这些剩余输入在同一带号热差中的合计判定固定厚度电导。三维 Fourier 定律仍开放。以上为纸面推导与有限检查，未作全链独立复核，未运行 Lean 或 CI。
## 6. 三条位置腿重用横波数时，真实浴面修正的维数增益

式 (3024) 保留了一个可直接标记的真实三次协方差。令 $D_\perp=M^2$，$\mathsf A e_i=(C_H^{1/2}e_i)^{\otimes3}$，用 Hartree 标准坐标表示真实纯三次最高张量，真实相对 Gram 记 $\mathsf G$。由 (173)，$\Gamma=6\mathsf A^*\mathsf G\mathsf A$ 且 $\|\mathsf G-I\|\le C\epsilon$。对三个横向波数取对实结构、槽排列和热对称均不变的正交标记 $P$。给定总横波数 $k$，三元组 $(r,s,k-r-s)$ 中仅保留至多 $\rho D_\perp^2$ 个有序对。则
$$
 \|\mathsf A\|\le C,\qquad \|P\mathsf A\|\le C\sqrt\rho .            \tag{3033}
$$
证明先不对称化。对 $k$ 的单块，每个有序对独占一个正交输出块，系数是 $1/D_\perp$ 乘轴向同层三槽的等距嵌入，再分别在三个槽上施相应横波数的轴向协方差平方根，范数一致有界。对正交块作平方和再对 $k$ 取上确界即可。若三腿之一等于总波数至正负号，或两腿相等至正负号，$\rho\le C/M^2$，包括偶数横长上的自反波数。

记 $Q=1-P$。只取两端同时命中时的协方差为 $\Gamma_{PP}=6\mathsf A^*P\mathsf G P\mathsf A$。要删除任一端命中的全部贡献则用 $\Delta\Gamma=\Gamma-6\mathsf A^*Q\mathsf G Q\mathsf A$。在实际 Gibbs 空间，
$$
 \|\Gamma_{PP}\|\le C\rho,\quad
 \|\Delta\Gamma-\Gamma_{PP}\|\le C\epsilon\sqrt\rho,\quad
 \|\Delta\Gamma\|\le C(\rho+\epsilon\sqrt\rho).                      \tag{3034}
$$
交叉项是 $P(\mathsf G-I)Q$ 和其伴随，因为 $PIQ=0$。没有把真实三次矩近似为三条独立的谐传播。将 $\Delta\Gamma$ 去掉其对角后乘入 (3025)，再用 (3027)，两浴面上因丢弃这些修正而产生的逐板 DC 误差至多
$$
 C\epsilon^2(\rho+\epsilon\sqrt\rho)
 =O_\ell(n^{-5/2})\quad(\rho\le C/M^2);
 \qquad \text{仅两端同时命中为 }O_\ell(n^{-3}).                    \tag{3035}
$$
具体比较 (3026) 中保留完整 $[E]_{\rm sk}$ 的算子和只从该二次修正中扣掉相应部分的算子。二者仍有同一面耗散，(3027) 的两端估计对所有正实部复宽成立，经可积核 $1/z^2$ 逆变换，两者**相互之间**的任意三角时窗也有相同界。前者与原物理读数在逐板 DC 精确相等；比较原物理的有限时间与合同后的三角窗时另有质量差 (3028)。这个增益只用于 (3025) 所含的真实立方力协方差，未将任意动态再碰撞或其它动能输入删掉。

[横波数枚举和独立 Gibbs 留出样本](../scripts/check_marked_face_cubic.py) 取左面、总波数零、至少一只波数为零；每板恰有 $3M^2-2$ 个标记对。先在 16384 个独立初态上分别将两个三次部分对各层零模线性回归，再在另 16384 个初态上求交叉。对 $M=2,3,4$ 的[数据](../scripts/round134_marked_face_cubic.json)，原 Gibbs 交叉分别为 $-0.00119\pm0.00030,-0.00081\pm0.00029,-0.00040\pm0.00023$，谐对照与零相容。标准误为固定训练系数后的留出样本误差，不包含训练系数的不确定度。没有用三个尺寸拟合极限幂次。
