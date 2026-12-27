# 第一百一十一轮　真实稳态差中的速度应力与非梯度流

本轮从 [R110 (2697)–(2698)](ROUND110_SHORT_RETURNS.md) 的低频带号积分出发。

保持单位浴温的真实 Gibbs、两面 Langevin 浴和原确定性晶格动力学。

目标是逐板先取直流的单位面积热通量。

在已消去的构型与速度梯度之外，区分可由端点估计的应力和需要真实传播的部分。

所有正宽比较均保留实际的面耗散。

## 1. 两个端点能共同消去哪些方向

记 $T=-L,\ b=\sigma/M=\partial^*h,\ \|h\|^2=1/2$，$\partial$ 是两端面的动量梯度。仍在法向镜像奇的真实 Gibbs 热空间。把 [R99 (2460)–(2461)](ROUND99_DELAYED_HEAT.md) 放回物理时钟，得到显式试探 $\pi=\sqrt n\,p$ 及余力 $r$，
$$
 T\pi=b+r,\quad \|\pi\|\le C\sqrt n,\quad
 \|r\|\le C_\ell\delta/\sqrt n,\quad P_2r=0,\quad
 g_p=1/2-\langle b,\pi\rangle .
 \tag{2699}
$$
$P_2$ 取真正的全体二次量。设 $s_*=1/a=2k\delta^2/n$。真实解 $x_s=(T+s)^{-1}b$ 满足 $\sqrt{s}\|x_s\|\le C$，并且
$$
 \sqrt{s}\|x_s\|\le C_\ell\left(\sqrt{ns}+\delta/\sqrt{ns}\right)
       =:\Gamma(s),\qquad \Gamma(s_*)=o(1).
 \tag{2700}
$$
这是用 $x_s=\pi-(T+s)^{-1}(r+s\pi)$ 和收缩预解界，适用于所有正宽；趋零只在所指的端点使用。逐板原 Poisson 解 $x_0$ 对 $b$ 存在于生成元域，由 [R31 (309)](ROUND31_LOW_FREQUENCY.md) 的可积衰减给出；没有使用尺寸一致的零宽逆。

先取任意有限维实测试空间 $F\subset\ker\partial$，测试及其 $T$ 像在 $T,T^*$ 域内，且 $F$ 保持动量反演。此节假定 $F\perp TF$，例如取单一动量奇偶。设 $G=TF,\ R=P_{(F\oplus G)^\perp},\ D_R=RT|_{\operatorname{ran}R}$。由于 $f\in F$ 不依赖面动量，$Tf$ 至多一次依赖面动量，故 $b\perp F,G$。固定板有限维分块的非对角项均有界，压缩 $D_R$ 极大增生，$\Re\langle y,D_Ry\rangle=\|\partial y\|^2$ 且 $D_R^*=\Theta D_R\Theta$。$T^*f=-Tf$ 给 $x_0\perp G$，$RTF=0$，因而
$$
 D_R R x_0=b,\qquad
 m_R(0+):=\lim_{s\downarrow0}\langle b,(D_R+s)^{-1}b\rangle
              =\langle b,x_0\rangle .                              \tag{2701}
$$
这不要求压缩没有零模。实际 $y_s=(D_R+s)^{-1}b=Rx_0-s(D_R+s)^{-1}Rx_0$，故 $\|y_s\|\le2\|x_0\|$ **对同一板的一切有限选取一致**。标量等式还用 $\sqrt s\,\|(D_R^*+s)^{-1}b\|\le C$，因对该伴随解取实部即得面耗散界。

在正端若 $F\perp r$，则 $\langle Tf,\pi\rangle=-\langle f,b+r\rangle=0$，同一压缩也保留试探及其精度，
$$
 D_R R\pi=b+Rr,\qquad
 |m_R(s)-\langle b,\pi\rangle|\le C_\ell(\sqrt{ns}+\delta/\sqrt{ns}).
 \tag{2702}
$$
对伴随解以 $\|\partial\|$ 支付浴源，得到 $\|(D_R^*+s)^{-1}b\|\le C/\sqrt{s}$；同 $Rr+sR\pi$ 配对即证。结合 (2701)–(2702)，整个原稳态差可由**普通物理宽度**的压缩读取，
$$
 G_n(0)-g_p=-[m_R(0+)-m_R(s_*)]+O_\ell(\Gamma(s_*)).
 \tag{2703}
$$
无需向余空间的宽度额外加权。删除的是两个端点之差中的整组往返；(2702) 没有逐频宽复制真实解。

## 2. 压去构型和真实力驱动的非梯度流

首先用 [R110 (2693)–(2695)](ROUND110_SHORT_RETURNS.md) 的所有有限构型谱组 $F_q$。不必强求它与 $r$ 正交。下一计算还允许同时去掉数量随板增长的实际非梯度流。

写 $K_b$ 为裸三维弹性刚度，$F_0(q)=K_bq+\epsilon q^{\circ3}$ 为真实力梯度。取任意实反对称矩阵 $A$，两面行列为零，按原热对称性选取。令 $f_A=p\cdot A F_0$。由于构型场 $A F_0$ 满足 $D_q^*(A F_0)=0$（$F_0^\top A F_0=\operatorname{tr}(A\nabla^2 U)=0$），这些流和所有构型梯度速度正交。它们的时间导数全为真实应力，
$$
 V f_A=T f_A=-p^\top S_A p,\qquad
 S_A=\tfrac12[A,K_b]+\tfrac{3\epsilon}{2}
                       [A,\operatorname{diag}(q_i^2)],\quad
 \operatorname{tr}S_A=0 .                                          \tag{2704}
$$
取所有这类流的任意子空间 $F_o$；$F=F_q\oplus F_o$ 满足 $F\perp G=TF$。$TF_q$ 是一次速度，$TF_o$ 是居中的二次速度，二者正交。设 $V=T|_F$，$J=V(V^*V)^{-1}$。它按两类输入分块，$V^*J=I$。在 $F_q$ 上 $\|TJ\|\le C$ 见 (2693)–(2694)。在 $F_o$ 上，无论两条法向腿的频率有多接近，都有
$$
 \|f_A\|\asymp\|A\|_{\rm HS},\quad
 \|V f_A\|\asymp\|[A,K_b]\|_{\rm HS}+\epsilon\|A\|_{\rm HS},\quad
 \|T V f_A\|\le C\|V f_A\|,\qquad
 \|TJ|_{F_o}\|\le C/\epsilon .                                    \tag{2705}
$$
第一式来自 $\mu[F_0F_0^\top]=\mu[\nabla^2U]$ 的一致上下界。第二式用条件高斯等距 $\|V f_A\|^2=2\mu_q\|S_A\|_{\rm HS}^2$。对每个 $i\ne j$，$\operatorname{Var}(q_j^2-q_i^2)\ge c$，由 [R20 (173)](ROUND20_TRUE_ENDPOINT.md) 的二次 Gram 下界；减去均值的应力先给 $c\epsilon\|A\|_{\rm HS}$，再由三角式给固定交换子的界。上界只用单点四矩。

具体对第三式，面 OU 作用于二阶速度的范数至多 $2\|V f_A\|$。Hamilton 作用包含三次速度乘 $\nabla S_A$，以及一次速度乘 $S_A F_0$。$\|\nabla S_A\|_{L^2({\rm HS})}$ 和将其收缩两条指标所得向量范数均为 $O(\epsilon\|A\|_{\rm HS})$；这是逐项求导 $A_{ij}(q_j^2-q_i^2)$，迹导数为零，散度只含 $Aq$。固定部分 $\|[A,K_b]F_0\|\le C\|[A,K_b]\|_{\rm HS}$。变动部分用 $\|A\operatorname{diag}(q^2) F_0\|+\|\operatorname{diag}(q^2) A F_0\|\le C\|A\|_{\rm HS}$。前项对 $q_j^2 F_{0,j}$ 的任意线性组合作强凸 Poincaré，导数为同点多项式及有限邻点多项式，各点各阶矩一致有界，均值为零。后项用 Cauchy 和 $\|v^\top F_0\|_4\le C|v|$，后者可对 $v^\top F_0$ 及其平方作 Poincaré、Cauchy，利用 $\||(\nabla^2 U)v|\|_4\le C|v|$。这些界不含总体积或最大随机刚度。最后 $\|TV(V^*V)^{-1}u\|\le C\|V(V^*V)^{-1}u\|\le C\epsilon^{-1}\|u\|$，不要求 $F_o$ 对任何正规模旋转是封闭的。

$1/\epsilon$ 在转移试探时可由真实二次正交性付清。若 $\|f_A\|=1$，则 $p\cdot A K_bq$ 为二次式，且 $\|f_A-p\cdot A K_bq\|\le C\epsilon$，这里 $\operatorname{Cov}(q^{\circ3})\le CI$ 来自同一强凸分部。故 $\|P_{F_o}r\|\le C\epsilon\|r\|$。一般 $\pi$ 的 $G$ 分量由有限块直接读出 $P_G\pi=-J P_F r$。于是
$$
 D_R R\pi=b+Rr+RTJ P_F r,\qquad
 \|Rr+RTJ P_F r\|\le C_\ell\delta/\sqrt n .                       \tag{2706}
$$
在 $F_q$ 上用 $\|TJ\|\le C$，在 $F_o$ 上用 (2705) 及刚才的投影界。$b$ 的读数未变。故 (2703) 对**联合**空间 $F_q\oplus F_o$ 成立，余空间只用单位频宽权重。特别 (2698) 的正应力质量不必继续留在这个两端点差中，所有选入的真实环流及其应力也可一同消去，包括极小频差。两个端点分别证明了这件事。没有从一个小的裸反馈范数推断长时间贡献小。

## 3. 按偏差的符号，消去任意次数的无面动量分量

下面不再限于一次速度、构型或二次式。记 $B_\tau$ 为不依赖面动量、动量反演奇偶为 $\tau=\pm1$ 的真实热空间，$P_\tau^0$ 为其投影。面位置和所有内部变量均保留。取 $F_j\subset B_\tau$ 为递增有限维多项式空间，$G_j=TF_j,\ R_j=P_{(F_j\oplus G_j)^\perp}$。两槽奇偶相反，$T^*f=-Tf$。记 $D_j=R_jT|_{R_j},\ y_j=(D_j+s)^{-1}b,\ m_j(s)=\langle b,y_j\rangle$。$s>0$ 时有
$$
 (T+s)y_j=b+g_j,\quad g_j\in G_j,\qquad
 s\|y_j-y_i\|^2+\|\partial(y_j-y_i)\|^2
       =-\tau[m_i(s)-m_j(s)]\quad (j\ge i).                        \tag{2707}
$$
第一式可能多出的 $F_j$ 槽对任意 $f\in F_j$ 测试为 $-\langle Tf,y_j\rangle=0$。由 $\Theta g_i=-\tau g_i$，把 $(T^*+s)\Theta y_i$ 与 $y_j$ 配对得 $\langle y_i,g_j\rangle=-\tau(m_j-m_i)$。对差方程取实部即得第二式。因此消去奇测试时 $m_j$ 递减，消去偶测试时递增。$0\le m_j\le\|h\|^2$，故 $y_j$ 对每个正宽度在能量范数中强收敛，不会把范数藏在逃向高次数的弱极限里。

先取中性测试，即额外满足 $F_j\perp r$，穷尽 $B_\tau\cap r^\perp$。再取不加此限制的另一列穷尽 $B_\tau$。两列可以只差一维，若 $P_\tau^0r\ne0$ 就用
$$
 v_\tau=P_\tau^0r/\|P_\tau^0r\| .                                  \tag{2708}
$$
它是已知多项式。镜像、横向及动量高斯投影都保持多项式；有限板 Gibbs 有指数矩，故多项式稠密，投影后仍稠密。中性列只需再减去在 $v_\tau$ 上的分量。对两列用 (2707)；将各自空间合并比较可知极限不依赖穷尽顺序。记不加限制时解的极限为 $y^{\rm all}_{\tau,s}$，热读数为 $m^{\rm all}_\tau(s)$。由于 $P_\tau^0 y^{\rm all}_{\tau,s}=0$，条件 Gaussian Poincaré 与面耗散给
$$
 \|P_{\Theta=\tau} y^{\rm all}_{\tau,s}\|^2
 \le\|\partial y^{\rm all}_{\tau,s}\|^2\le \|h\|^2.               \tag{2709}
$$
保留中性列时，同一界只须在左端另外扣去 $v_\tau$ 的分量。两种奇偶须分别计算，未把非对易压缩同时用于同一轨道。

对每个有限 $j$，$-m_j'(s)=\langle\Theta y_j,y_j\rangle$。依 (2701)，它们在同一板有相同的零点 $m(0)=\langle b,x_0\rangle$，且 $\|y_j(s)\|\le2\|x_0\|$ 对所有 $j,s>0$ 成立。因此可先固定板，在 $[0,s]$ 上用有界控制、(2707) 的强收敛通过带号积分；无需用固定板的支配常数取跨尺寸极限。由 (2709)，
$$
 m^{\rm all}_{-}(s)-s\|h\|^2\le m(0)
       \le m^{\rm all}_{+}(s)+s\|h\|^2 .                           \tag{2710}
$$
这里奇、偶两种辅助读数各给原直流的一边。对中性列 (2702) 则给两个正端读数均接到 $\langle b,\pi\rangle$。这说明任意次数的无面动量测试中，只有一个显式余力方向可能使本侧的稳态偏差避开 (2709)。

## 4. 在已识别的一个正频宽上直接检查两侧费用

写 $\mathcal R_s=(T+s)^{-1}$ 为**原**预解。在 $G_j$ 的单一奇偶空间内 $P_{G_j}\mathcal R_s|_{G_j}$ 实对称正定，由动量反演及实部能量式可见。从 (2707) 解出 $g_j$，便可直接用原动力学算出不加限制的两侧读数。令 $m(s)=\langle b,\mathcal R_s b\rangle$，定义
$$
 \begin{split}
 c_\tau(s)&=\sup_{f\in B_\tau}
   \frac{s\,|\langle f,\mathcal R_s b\rangle|^2}
        {\|f\|^2-s\langle f,\mathcal R_s f\rangle},\\
 m^{\rm all}_\tau(s)&=m(s)+\tau c_\tau(s).
 \end{split}                                                       \tag{2711}
$$
比值只在非零分母上取；没有方向时取零。具体在有限 $G_j$ 中，以原 $\mathcal R_s b$ 对 $Tf$ 的配对为输入、上述正定矩阵为 Gram，消元改变量的绝对值为同一 Rayleigh 上确界。$\langle Tf,\mathcal R_s b\rangle=s\langle f,\mathcal R_s b\rangle$，且 $\mathcal R_s Tf=f-s\mathcal R_s f$，给分母 $\langle Tf,\mathcal R_s Tf\rangle=s(\|f\|^2-s\langle f,\mathcal R_s f\rangle)$。动量反演给改变量的号 $\tau$。再取稠密极限。分母在热空间中除零向量外为正，否则 $f=s\mathcal R_s f$、$Tf=0$，与固定板热空间的衰减矛盾（先由 (309) 在稠密多项式上得强稳定，再延拓）。本式不要求正定矩阵的最小特征值有跨尺寸下界。

现在选 $s_0=\delta/n$，这仍在 (2463) 已识别的正宽度范围内。由 (2700)、(2702) 在空空间的情形，$\sqrt{s_0}\|\mathcal R_{s_0}b\|\le C_\ell\sqrt\delta$ 且 $m(s_0)=\langle b,\pi\rangle+O_\ell(\sqrt\delta)$。代入 (2710) 给
$$
 -c_+(s_0)-O_\ell(\sqrt\delta+s_0)
   \ \le\ G_n(0)-g_p\ \le\
    c_-(s_0)+O_\ell(\sqrt\delta+s_0).                              \tag{2712}
$$
这把充分检验移到了**单个已知正宽度**。费用在中性子空间 $B_\tau\cap r^\perp$ 上的部分至多 $C_\ell\sqrt\delta$，因为 (2702) 对其所有有限选取一致，而空空间有相同正端读数。故不应把任意多无关测试的分别回归求和。

费用的实物读法如下。令 $E_s$ 是独立均值 $1/s$ 的指数时刻，过程按原 Gibbs 起步，$f$ 已居中。则
$$
 d_s(f)=\|f\|^2-s\langle f,\mathcal R_s f\rangle
      =\tfrac12\mathbb E[(f(X_{E_s})-f(X_0))^2],\qquad
 s\langle f,\mathcal R_s b\rangle=\mathbb E[f(X_0)b(X_{E_s})].
                                                                    \tag{2713}
$$
中性部分扣去后可只用一个变分量。以 (2713) 的极化 $d_s(f,g)$ 为内积，记已选有限中性空间为 $F_j$，取 $v=v_\tau$ 如 (2708)。在此内积中将 $v$ 对 $F_j$ 作正交残差得到 $v_j$。有限矩阵逆或配方都给
$$
 c_\tau(s)-c_\tau^{\,{\rm neutral}}(s)
     =\lim_j \frac{s|\langle v_j,\mathcal R_s b\rangle|^2}{d_s(v_j)} .
                                                                    \tag{2714}
$$
这是两个递增上确界之差的极限。中性读数和 (2714) 都来自同一个原时间配对，不能改为普通 Gibbs 内积的去相关。等价地，$v_j$ 在 $v+F_j$ 上使 $d_s$ 最小；即在给定 $\langle f,v\rangle=1$ 的有限族内，找随机等待后改变量最小的测试。归一化后的系数可能很大，不把小的 $\|r\|$ 当作分母下界。

若沿子列 $G_n(0)-g_p\ge d_0>0$，则奇侧 (2714) 必至少为 $d_0-o(1)$；偏差 $\le-d_0$ 时换偶侧。因此在相应侧可取有限多项式 $f$、$\|f\|=1$，有
$$
 d_{s_0}(f)\le C_{\ell,d_0}\delta,\qquad
 \frac{s_0|\langle f,\mathcal R_{s_0} b\rangle|^2}{d_{s_0}(f)}
       \ge d_0/2 .                                                  \tag{2715}
$$
用 (2712)–(2714) 选取归一化的 $v_j$，再用 (2700) 于分子即可。所需的是**很慢且仍与真实热源相关**的指定奇偶测试，不是单纯存在很慢状态。$h_s=s\mathcal R_s f$ 满足 $\|h_s-f\|^2+s\|\partial\mathcal R_s f\|^2=d_s(f)$ 及 $\|Th_s\|\le s\sqrt{d_s(f)}$。故在上述子列，原半群对该单位测试有 $\|P_t f-f\|\le C(2+s_0t)\sqrt\delta$；例如对所有 $t=o(n\delta^{-3/2})$ 趋零。这个必要条件直接作用在真实动力学，未从辅助压缩半群推回轨道。

再令 $J_{\tau,s}=s P_\tau^0\mathcal R_s|_{B_\tau}$，$v_b=P_\tau^0\mathcal R_s b$。在真实 Hilbert 空间内有 $0\le J_{\tau,s}\le I$。实部由预解能量式非负，动量反演给自伴，收缩给上界。(2711) 给实际非负表示
$$
 c_\tau(s)=s\sum_{j=0}^{\infty}\langle v_b,J_{\tau,s}^{\,j}v_b\rangle,
 \qquad s_0\sum_{j<J}\langle v_b,J_{\tau,s_0}^{\,j}v_b\rangle
                 \le C_\ell J\delta .                              \tag{2716}
$$
这是正谱定理在 $1-\alpha J_{\tau,s}$ 上先取 $\alpha\uparrow1$ 的结果；(2711) 与热源能量已给有限上界。每次 $s\mathcal R_s$ 对应一次独立指数等待，投影则平均两面动量并取指定反演分量。故可删去任意 $J=o(1/\delta)$ 个早项。余下许多次等待的非负尾或 (2714) 的单个剩余方向，才可能妨碍相应侧的直流结论。这给上界检验；没有证明两个费用必须都趋零才有 Fourier 定律。

## 5. 连热源的双时相关也可撤去，只保留已知余力的随机等待

(2711) 的分子还可以一致地换成**单时静态** Gibbs 配对。对任意 $f\in B_\tau$，预解能量给 $\|(I-s\mathcal R_s^*)f\|\le\sqrt{d_s(f)}$。在 $\mathcal R_s b=(I-s\mathcal R_s)\pi-\mathcal R_s r$ 中两次使用该界，可得
$$
 \left|\frac{\sqrt{s}\,\langle f,\mathcal R_s b\rangle}{\sqrt{d_s(f)}}
       +\frac{\langle f,r\rangle}{\sqrt{s\,d_s(f)}}\right|
      \le\sqrt{s}\|\pi\|+\|r\|/\sqrt{s} .                          \tag{2717}
$$
此式对分母极小的测试也成立，因误差在除法之前即含同一个 $\sqrt{d_s(f)}$。取上确界，设 $r_\tau=P_\tau^0r$，则
$$
 \begin{aligned}
 q_\tau(s)&=\frac1s\sum_{j=0}^\infty
                      \langle r_\tau,J_{\tau,s}^{\,j}r_\tau\rangle
       =\frac{\|r_\tau\|^2}{s\inf_{\langle f,v_\tau\rangle=1,\ f\in B_\tau}d_s(f)},\\
 |\sqrt{q_\tau(s_0)}-\sqrt{c_\tau(s_0)}|&\le C_\ell\sqrt\delta .
 \end{aligned}                                                       \tag{2718}
$$
若 $r_\tau=0$ 约定 $q_\tau=0$。否则上确界对 $f$ 的缩放不变，故等于带一个指定重叠的最小位移成本的倒数；(2717) 及 $c_\tau\le\|h\|^2$ 保证每一固定板在 $s_0$ 的下确界严格为正。非负级数的定义与 (2716) 同证。不需要 $I-J_{\tau,s}$ 的全空间有界逆。由此 (2712) 可将两项 $c_\tau$ 都改为 $q_\tau$，仍只付 $O_\ell(\sqrt\delta+s_0)$。这次**同一个真实、显式余力**直接出现在每个非负项的两端。两符号分别以自身的静态质量为准，$r_\tau$ 很小时并不把它归一后当成单位热源。

例如令 $\mu_{\tau,n}$ 为 $J_{\tau,s_0}$ 对 $r_\tau$ 的正谱测度，$0<\eta<1$。有
$$
 \frac1{s_0}\int_{[0,1-\eta]}\frac{d\mu_{\tau,n}(x)}{1-x}
       \le C_\ell\delta/\eta,\qquad
 \frac1{s_0}\sum_{j<J}\langle r_\tau,J_{\tau,s_0}^{\,j}r_\tau\rangle
       \le C_\ell J\delta .                                        \tag{2719}
$$
在 $\eta=\sqrt\delta$ 时可绝对排除整段低谱。若该侧确有与零分开的直流偏差，剩余近一谱必须留下正的逆矩；(2715) 给其对应的真实平稳观测。只控制近一段的未加权质量不能控制逆矩。证明它在相应余力上的一致可积性并消去尾部，才足以由 (2712) 接合直流。

## 6. 把检验移回原模型的穿板时间中窗

上述费用不必用均值 $n/\delta$ 的长段来控制。写 $P_0$ 为给定面位置和一切内点坐标、只平均浴面动量的投影。在其像上定义一个共同的可逆 Markov 转移
$$
 K_s=P_0\,\tfrac s2(\mathcal R_s+\mathcal R_s^*)\,P_0,\qquad
 K_s|_{B_\tau}=J_{\tau,s}.                                         \tag{2720}
$$
转移时从真实平衡重抽两面动量，等概率选原动力学或其平衡时间反演，经过一次独立指数等待，记录除两面动量外的全态。时间反演可由出发和结束时同时反转动量实现。每段内部仍是原非线性板，反复拼段定义的是辅助可逆链。正自伴性见 (2716)。对任一真实平稳态函数，偶延拓的自协方差有正谱测度 $\nu_f$（可在双边平稳轨道上用时间平移的酉群）。于是
$$
 \langle f,(I-K_s)f\rangle
   =\int\frac{\omega^2}{s^2+\omega^2}\,d\nu_f(\omega)
   \ \ge\ \langle f,(I-K_{1/n})f\rangle\quad(0<s\le1/n).          \tag{2721}
$$
只在 $f=P_0 f$ 上使用，未假定不同宽度的算子可交换。

还能限制**每个运动段**都在 $[n,2n]$。设 $W_n$ 以概率 $1/2$ 原地不动，否则按 (2720) 的两种方向之一跑真实板、时长独立均匀分布在 $[n,2n]$，仍重抽面动量并只记录其余坐标。它非负自伴，保持动量奇偶和真实边缘。其位移能量的标量乘子是 $\tfrac12\int_1^2(1-\cos(t n\omega))dt$，在所有实频上与 $(n\omega)^2/(1+(n\omega)^2)$ 上下可比。确实原点的二阶系数严格为正、远处平均余弦趋零、非零紧区间上不可能整段余弦都为一。因此
$$
 I-W_n\asymp I-K_{1/n},\qquad
 H_{\tau,n}=\sum_{j\ge0}\langle \sqrt n\,r_\tau,W_n^j\sqrt n\,r_\tau\rangle
 \asymp n\sup_{f\in B_\tau}\frac{|\langle f,r\rangle|^2}{d_{1/n}(f)} .
                                                                    \tag{2722}
$$
范数逆只用变分意义；无须整链有谱隙。固定板费用有限，且对大板一致有界，由 (2717) 在 $s=1/n$ 使用 $\Gamma(1/n)\le C$ 即得。

由此得到直接针对原目标的两侧估计
$$
 \boxed{\quad -C_\ell(\delta+\sqrt{H_{+,n}})
  \ \le\ G_n(0)-g_p\ \le\
   C_\ell(\delta+\sqrt{H_{-,n}}) .\quad}                            \tag{2723}
$$
具体令 $s=t/n,\ 0<t\le1$。由 (2463) 对三角窗的 $C(R^{-1}+\delta+R\delta^2)$ 误差按 $t^2R e^{-tR}dR$ 积分，得 $|1/2-m(s)-g_p|\le C_\ell(t+\delta+\delta^2/t)$。由 (2717)、(2721)–(2722)，$c_\tau(t/n)\le C_\ell(t+(\delta^2+H_{\tau,n})/t)$。在 (2710)–(2711) 中分别取 $t=\min(1,\sqrt{\delta^2+H_{\tau,n}})$，利用 $H_{\tau,n}$ 一致有界即得 (2723)。两侧各可独立选取 $t$，不交换目标中的极限。

在 (2722) 的可逆链中，累计读数方差的每步极限是 $2H_{\tau,n}-n\|r_\tau\|^2$，由平稳增量和非负级数逐板得到。前 $J$ 项合计至多 $C J\delta^2$。因此要区分有限直流偏差，需看远超过固定步数的累计读数；任取 $J=o(\delta^{-2})$ 的这些前项合计也趋零。更精确地，若某侧偏差固定不消失，则该侧的 $W_n$ 对 $\sqrt n\,r_\tau$ 在 $x>1-\eta_n$ 的逆矩必须不消失，只要 $\delta^2/\eta_n\to0$。新的待估量是由**每次都在原穿板中窗内的实轨道**构造的非负方差。只验证某一步的 Hartree 系数或任意固定步的匹配，不能保证整个逆矩趋零。

## 7. 数值核对及范围

[有限矩阵和真实力环流程序](../scripts/check_stress_at_zero.py)及[输出](../scripts/round111_stress_at_zero.json)包括以下检查。

* $M=1,\ N=4,5,\ \epsilon=0.2$，真实 Gibbs 位置用 96、128 点转移求积，动量精确，生成元 Galerkin 保留到四次。去掉 20 或 38 个位置模及 1 或 2 个力驱动环流时，$J^*HJ$ 的跨奇偶块范数分别为 $0.844,1.330$；联合块不能按两套互不耦合的静态逆计算。保留跨块后与原矩阵的最大热读数差 $7\,10^{-16}$ 以下。最初的 80 点求积在无面空间的耗散检查约 $1.6\,10^{-10}$，未达程序的 $10^{-10}$ 精度；提高求积后重新核对了整批数据。
* 在同一原矩阵另做有限多项式最小二乘，强制二次残差严格为零，再限制四次系数，未用逐板 DC 解定义试探。对两种奇偶、三种宽度分别递增无面测试并加回唯一余力方向。用原预解 Gram 与直接压缩求解的最大解误差 $2.3\,10^{-12}$ 以下；另核对 (2707) 的能量差、中性试探转移、(2713) 位移 Gram、单方向加回和 (2718) 对偶式。例如 $N=5,s=0.03$ 时，奇侧单方向加回的费用约 $3.1\,10^{-6}$，偶侧约 $1.37\,10^{-5}$。对这个五层有限模型，(2722) 紧时间窗链的完整奇、偶费用分别为 $0.0005722,0.01700$，十二项之后的尾部分别为 $1.41\,10^{-7},4.31\,10^{-6}$。这些具体数字对应有限模型的试探残差，不是 (2461) 在增长三维板上的费率。
* 直接取 $M=3,\ n=5,8,12$、每板 2,048 个独立真实 Gibbs 状态，测量 (2704) 两个内点反对称法向模对（横向取恒等）。每个状态另用原 Hamilton 向量场的中心差分核对符号。近频对的 $\sqrt{\mu[(Tf_A)^2]/\mu[f_A^2]}$ 的条件动量积分估计依次为 $0.417,0.232,0.150$，对应远频对为 $0.899,0.865,0.990$。这区分了交换子较小与较大的实际力流。

[指数等待原轨道程序](../scripts/check_random_wait_heat.py)及[逐板结果](../scripts/round111_random_wait_heat.json)在 $n=3,5,\ M=3$、均值 $n,2n$ 的指数时刻估计 (2713)。每种设置有 1,536 个独立真实 Gibbs 起点，512 个拟合有限测试组合，两个各 512 个的独立留出组估计热相关的乘积。奇侧六个、偶侧八个只读构型和内点动量的测试，共用两档步长的浴噪声。$n=5$、均值 $2n$ 时，细步偶侧留出费用估计为 $0.0717\pm0.0235$，奇侧为 $-0.0052\pm0.0161$。误差为以独立轨道为单位、固定拟合方向后的 jackknife 标准误。交叉乘积允许有限样本负数；不把它当作负的精确费用。有限的测试字典也不能给 (2711) 全上确界的上界。

[穿板时长拼段程序](../scripts/check_crossing_walk.py)及[原始统计](../scripts/round111_crossing_walk.json)在 $n=3,5,\ M=3$ 各跑 384 条独立辅助链，12 次更新，每次运动以 64 和 128 步的同噪声积分核对。读数选 [R106 (2617)](ROUND106_INTERIOR_HEAT.md) 已指定的 $P_0 Z$ 的偶、奇部分，以检验真实三维运动段、反演和面重抽。第 12 步的两种相关在两板均未从零分辨出来。此实验没有把 $Z$ 当作 (2699) 的 $r$；(2723) 对增长板试探残差的长串上界仍须证明。三支程序均完整复跑，输出逐字节一致。

**第⑥行的变化。** (2703)、(2706) 实际扣去了构型、速度梯度、内点力环流和相应应力的往返；(2712)–(2718) 用指定奇偶余力在单个正宽的位移给出上下界。现在可以直接以 (2723) 检验原微观直流：每次运动仅用同一三维板在 $[n,2n]$ 的真实轨道，但须估计许多段之后的非负相关尾。下一步对 $\sqrt n\,r_\tau$ 在 $W_n$ 的近一谱上估计加权质量，或构造可在 (2722) 变分式中支付的穿板时间校正。未证明该逆矩趋零，未独立复核全链，未运行 Lean 或 CI。
