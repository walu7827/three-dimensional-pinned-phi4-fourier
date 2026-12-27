# R126　一维晚时结果在三维原板上能用到哪里

仍取真实三维 pinned $\phi^4$，机械常数、两面摩擦及平衡温度均为一。横向周期、法向自由，$M\asymp n$，热流除以面积 $M^2$。先对温差求导并取每块板的直流 $G_n$，随后 $n\epsilon^2\to\ell\in(0,\infty)$，最后才讨论大 $\ell$。本轮用[一维 R174](https://github.com/walu7827/hilbert-sixth-fourier/blob/167a27e880c93e1cabe761785d5f48e1b08d775c/kinetic_memory_wall/reviews/20261127/OPEN_CHAIN_QUARTIC_DC_BOUND.md) 的对称时间平均，在三维两张真实热浴面上估计它的费用。早窗内整个碰撞系数可以由一个最终直流贡献消失的分量给出。

## 1. 已经可以引用的末端

[一维 R214 (1)](https://github.com/walu7827/hilbert-sixth-fourier/blob/167a27e880c93e1cabe761785d5f48e1b08d775c/kinetic_memory_wall/reviews/20261127/OPEN_CHAIN_SHEAR_DC_BOUND.md) 对每条固定的真实非线性链把居中光滑源的半群范数界到任意负幂，常数依赖链长、耦合和观测量。[三维 R94 (2360)–(2361)](ROUND94_RETURN.md) 已对**原净热**证明 $T_{\rm dc}=[C n^{1/3}(\log n)^{2/3}]^n$ 以后，三角记录与本板 $G_n$ 的误差是任意固定负幂小量。另有更大的绝对可截时间。[R99 (2468)–(2470)](ROUND99_DELAYED_HEAT.md) 已将两端之间可能留下的电导差写成有限的带号热记录和。固定 $z>0$ 时还有 [R1 (1)](ROUND1_CROSSING.md) 的 $0\le V_t\le1/2$，故 $zt>u$ 的净热 Abel 记录至多 $(1+u)e^{-u}/2$。这个估计在 $z\downarrow0$ 时不能按同一物理时长截尾。对一维原链也应区分[正宽边窗](https://github.com/walu7827/hilbert-sixth-fourier/blob/167a27e880c93e1cabe761785d5f48e1b08d775c/kinetic_memory_wall/reviews/20261127/OPEN_CHAIN_SIGNED_RETURN_BUDGET.md)与[撤宽后仍开放的部分](https://github.com/walu7827/hilbert-sixth-fourier/blob/167a27e880c93e1cabe761785d5f48e1b08d775c/kinetic_memory_wall/reviews/20261127/OPEN_CHAIN_SIGNED_RECEIVER_FLOOR.md)。

[一维 R170 (5)–(6)](https://github.com/walu7827/hilbert-sixth-fourier/blob/167a27e880c93e1cabe761785d5f48e1b08d775c/kinetic_memory_wall/reviews/20261127/OPEN_CHAIN_TIME_BLOCKS.md) 另给**谐跨面累计传递**的尖锐尾。对裸三维谐板，令 $k_\perp=(k_2,k_3)$、$m=5-2\cos k_2-2\cos k_3$，横向积分均为归一化 Haar 积分。$u=t/n$。先取板列极限，每个横模的轴向链钉扎刚度为 $m$，横向求和得到
$$
 G_{\rm free}-B_{\rm 3D}(u)\sim c_3 u^{-3/2},\qquad
 c_3=\frac{1}{32\sqrt\pi}\int_{\mathbb T^2}
     \{\sqrt m+\sqrt{m+8}\}\,dk_\perp .                              \tag{2920}
$$
这里 $G_{\rm free}=C_{\rm free}$，$B_{\rm 3D}$ 是两浴之间的累计脉冲平方，不能换作原非线性净热方差。说明横模极限的理由如下。$1\le m\le9$，对任意收敛的刚度序列 $m_n\to m$，R170 的带内相位差论证可保留同一 $m_n$。在离两轴向带端固定角距时反射模严格小于一，群速和传播系数在该紧集一致光滑。带端所删的质量由全频归一减去紧带质量控制。全质量也随 $m_n\to m$ 收敛，方式是 R170 §3 的自由链总传输式，或对其有界透射系数在带内积分、带外作指数衰减，删除带端宽度后再恢复。因而对随尺寸变化的横模仍得相同的通道公式。逆横变换的面迹给所有通道的算术平均。固定 $u$ 的门槛集合在轴向角上为零测，可用紧性及横模 Riemann 和通过。

具体地，$\Omega^2=m+2-2\cos k_1,\ v=\sin k_1/\Omega$，一端吸收率 $\alpha=4\Omega\sin k_1/[(1-\cos k_1)^2+(\Omega+\sin k_1)^2]$。余下通道权重为 $v\alpha(1-\alpha)^{2j}/[2\pi(2-\alpha)]$，$j=\lfloor(uv+1)/2\rfloor$。带端 $e=0,\pi$ 处 $v\sim b_e|k_1-e|$，$\alpha\sim a_ev$，$b_e=1/\Omega(e),\ a_e=4\Omega(e)^2/[(1-\cos e)^2+\Omega(e)^2]$。令 $v=y/\sqrt u$，端点贡献是 $1/(16\sqrt\pi b_e\sqrt{a_e})$。在 $m\in[1,9]$ 上统一由 $C y^2e^{-c y^2}$ 支配，带内其余部分指数小，得到 (2920)。一维只取 $m=1$，系数 $1/(8\sqrt\pi)$。这个降维只用于线性参考。

## 2. 对三维纯位置力在增长短窗识别碰撞量

$f=\Phi_V$ 完全按 [R124 (2897)–(2899)](ROUND124_LOCAL_RESISTANCE.md) 取 $V=S^\circ$，$S$ 为穿过自由面的延伸截断 Neumann 核，$W$ 是真实 Gibbs 截面矩阵所选的最近邻核。$K_0$ 是裸刚度，$F=K_0q+\epsilon q^{\circ3}$。用 $\mathcal V_t(g)=(2t)^{-1}\mathbb E(\int_0^t g(X_s)ds)^2$ 表示**真实双浴**下居中状态函数的方差率，与净浴热记录 $V_t$ 区别。令 $Y_*$ 为 [R37 (408), (422)](ROUND37_GIBBS_RETURN.md) 的真实正交四次位置源。则
$$
 \|f-Y_*\|_2\le C_\ell\sqrt\epsilon,\qquad
 \mathcal V_t(f)\longrightarrow B_\ell=\ell\langle h_{\rm bal},A_3 h_{\rm bal}\rangle>0
 \quad(1\ll t\ll\epsilon^{-1}).                                    \tag{2921}
$$
给出真实静态比较。先与 $\tilde Y=\epsilon F^\top S(q^{\circ3}-3cq)/(2M)$ 比较，$c$ 同 R37 为体标量。$V-S$ 仅在面行或面列非零，行列绝对和有界，故其 Hilbert–Schmidt 范数至多 $CM$。$D_0=3cS-W$ 满足 $\|D_0\|_{\rm HS}\le CM\sqrt{n+1}$、$\|[K_0,D_0]\|_{\rm HS}\le CM$。对 $S$ 用 [R102 (2545)](ROUND102_ANGULAR_RETURN.md) 的面行列支撑。对 $W$，由 [R125 (2911) 后](ROUND125_POSITION_RETURN.md) 的 $|\lambda_j-\lambda_{\rm per}|\le Ce^{-cd(j)}$，先用常量的轴向最近邻反对称核（仅面附近不对易），余下矩阵的平方行和求和至多 $CM^2$。这是在全板真实 $\epsilon$ 上作比较。

现在 $2M(f-\tilde Y)/\epsilon=(K_0q)^\top(V-S)q^{\circ3}+F^\top D_0q$，两个表观六次项各自由反对称消失。$F^\top D_0q=q^\top[K_0,D_0]q/2+\epsilon(q^{\circ3})^\top D_0q$。各合计以镜像奇性居中。对任意实矩阵 $U$，居中三次乘一次多项式 $(q^{\circ3})^\top Uq$ 的 $L^2$ 范数至多 $C\|U\|_{\rm HS}$。对其两项梯度用真实强凸 Poincaré，$\operatorname{Cov}(q^{\circ3})\le CI$ 与线性形式的一致四矩，见 R37 (419) 的证明。居中二次式同理。因此 $\|f-\tilde Y\|\le C\epsilon(1+\epsilon\sqrt n)$。R37 (419) 再给 $\|\tilde Y-Y_*\|\le C\epsilon\sqrt n[(n+1)^{-1/2}+\sqrt\epsilon]$。在同一平稳过程中，两个方差率的平方根相差至多 $\sqrt{t/2}\|f-Y_*\|$。代入 [R40 (471), (492)](ROUND40_RESONANT_SOURCE.md) 即得 (2921)。没有把这个比较放到 $t\sim n$ 或无限时间。

## 3. 用三维整张面支付快分量的实际直流费用

$U_t^0=e^{t\mathcal A}$ 只在定义观测量时使用无浴的同一非线性有限板 Hamilton 流。内积始终取其保持的真实 Gibbs。实际测量始终由双面浴 $P_t$ 推进。对 $D\ge1$ 置
$$
 F_D=D^{-1}\int_{-D/2}^{D/2}U_t^0 f\,dt,\quad
 h_D=D^{-1}\int_{-D/2}^{D/2}\int_0^t U_s^0 f\,ds\,dt,\quad
 R_D=f-F_D=-\mathcal A h_D .                                       \tag{2922}
$$
$F_D$ 动量偶，$h_D$ 奇，均居中。$\|h_D\|\le D\|f\|/4$。令 $N_s=(n+1)M^2$ 为总站数，$\partial$ 读两整面动量。对 $\epsilon D\log(2N_s)\le c_0$ 有
$$
 \|\partial U_t^0 f\|_2\le C_\ell\epsilon\sqrt{1+|t|}\,[\log(2N_s)]^{3/2}
 \quad(|t|\le D),\qquad
 \eta_D:=\|\partial h_D\|_2\le C_\ell\epsilon D\sqrt{1+D}[\log(2N_s)]^{3/2}.
                                                                       \tag{2923}
$$
证明时不逐个面点估计后再乘面积。沿孤立轨道令 $m_t=1+\max_i(q_i(t)^2+p_i(t)^2)$。由 $f$ 的六次项精确抵消和 $V,W,K_0$ 的行列绝对和界，$\|\nabla f(X_t)\|_\infty\le C\epsilon m_t^{3/2}/M$。对任意单位 $\ell^2$ 浴面初动量取线性变分 $(Q,P)$，其刚度是 $K_0+3\epsilon\operatorname{diag}(q(t)^2)$。令 $\rho_i=e^{\lambda d(i)}$，$d(i)$ 为到两面的最短法向距离。用能量 $\|K_0^{1/2}\rho Q\|^2+\|\rho P\|^2$，常系数反对称部分抵消。相邻权比至多 $e^\lambda$，有界度数给 $\|\rho K_0\rho^{-1}-K_0\|\le C\lambda$（$0<\lambda\le1$）。Gronwall 给加权变分范数至多 $C\exp(C\lambda |t|+C\epsilon\int_0^{|t|}m_{\pm s}ds)$，对所有面向量同时成立。取 $\lambda=(1+|t|)^{-1}$，$\sum_i\rho_i^{-2}\le C M^2(1+|t|)$。将终点梯度除以 $\rho$ 再与加权变分配对。对全部单位初动量取上确界，$M$ 因子恰好消失。真实强凸 Gibbs 给 $\Pr(m_s>C\log(2N_s)+y)\le C e^{-cy}$。在上述时间范围，用平稳性、时间 Jensen 与 Cauchy–Schwarz 控制随机指数的四阶矩及 $m_t$ 的六阶矩，得到 (2923)。逐板流微分可先截断能量再恢复，$\epsilon>0$ 固定时任一有限时长的变分至多为能量多项式乘 $\exp(C_{D,n,\epsilon}\sqrt{1+\mathcal H})$，在 Gibbs 下可积。

写 $T=-L=-\mathcal A+\partial^*\partial$，$N_{ab}(z)=\langle a,(T+z)^{-1}b\rangle$。双浴全过程满足
$$
 0\le N_{R_D R_D}(z)\le\eta_D^2+z\|h_D\|^2,\qquad
 |N_{R_D b}(0)|\le\eta_D\sqrt{G_n},\qquad b=\sigma/M.               \tag{2924}
$$
对 $z>0$，$X_z=(\partial,\sqrt z I)$，$K_z=X_z(T+z)^{-1}X_z^*$。能量恒等式给 $\|K_zv\|^2=\Re\langle v,K_zv\rangle$，故 $\|I-K_z\|\le1$。由 (2922)，$X_z(T+z)^{-1}R_D=(I-K_z)X_z h_D$。在零点用 [R31 (309)](ROUND31_LOW_FREQUENCY.md)，$F_D,h_D\in L^4$ 由孤立流保测。对混合量，写 $b=\partial^*h_{\rm bath}$、$x=(T+0)^{-1}b$。反对称性给 $N_{R_D b}=\langle\partial h_D,\partial x-h_{\rm bath}\rangle$，而 $\|\partial x-h_{\rm bath}\|^2=G_n$。这里只使用真实浴源。对于 $D=\epsilon^{-1/3}$，$\eta_D=O_\ell(\epsilon^{1/2}\log^{3/2}(2N_s))$。

由 R125 (2909) 和 R102 (2547)，取同一个完整 Neumann 核，逐板先取 DC 得
$$
 |G_n-d_n-N_{F_D b}(0)|\le(\xi_n+\eta_D)\sqrt{G_n},\qquad
 G_n=C_{\rm free}-N_{F_D F_D}(0)+o(1).                             \tag{2925}
$$
$d_n\to C_{\rm free},\ \xi_n=o(1)$ 继承 R125。第二式先用 R124 (2899) 的全空间恒等式 $f-B(V)=TY,\ \partial Y=0$，在固定板零点两源的能量差精确为零；$B(V)=H_n$ 是 R102 (2542) 的同一源。再用 (2924) 在能量范数中替换 $f$，其原范数在 (2547) 一致有界。这一步控制全部交叉项。它不声称可在 R125 (2919) 中把 $f$ 换掉而保留原静态项不动。

## 4. 这个快分量在短记录中带有全部正碰撞信号

取 $D=\epsilon^{-1/3},\ a=\sqrt D$。写 $\mathcal V_t^0$ 为仅在本节比较中使用的孤立流方差率。弱 Duhamel、Gibbs 分部及双浴能量耗散给
$$
 |\langle f,(P_t-U_t^0)f\rangle|
 \le \left(\int_0^t\|\partial P_r^*f\|^2 dr\right)^{1/2}
      \left(\int_0^t\|\partial U_r^0 f\|^2 dr\right)^{1/2}
 \le C_\ell\epsilon(1+t)[\log(2N_s)]^{3/2}\quad(0\le t\le C D).   \tag{2926}
$$
第一因子至多 $\|f\|/\sqrt2$。积分后三角方差误差为 $O_\ell(\epsilon t(1+t)\log^{3/2}(2N_s))=o(1)$（$t\le CD$），所以任意固定 $x>0$ 有 $\mathcal V_{xD}^0(f)\to B_\ell$。孤立流的平稳增量直接给
$$
 D\|F_D\|^2=2\mathcal V_D^0(f)\to2B_\ell,\qquad
 \mathcal V_a(F_D)\to0,\qquad
 \mathcal V_a(R_D)\to B_\ell,\qquad \mathcal V_\infty(R_D)=o(1).     \tag{2927}
$$
第二项至多 $a\|F_D\|^2/2$；用方差平方根的三角式及 (2921) 得第三项。最后一项每板先令记录时长趋无穷，由 (309) 等于 $N_{R_D R_D}(0)$。故从 $a$ 长记录到最终直流，显式快分量的方差率改变了 $-B_\ell+o(1)$；这不把补偿定位在 $t>n$，也不给慢分量的 DC 指定数值。

同一比较还给出真实双面浴上的慢分量在 $D$ 尺度的形状。记 $b_x=x\mathcal V_{xD}^0(f)$，$b_0=0$。对相隔 $xD$ 的两段长 $D$ 时间积分作极化，其孤立协方差乘 $D$（两个观测均除 $D$）恰为 $b_{x+1}+b_{|x-1|}-2b_x$。将 (2926) 的两个输入换成 $F_D$，第一因子 $O(D^{-1/2})$，第二因子由 (2923) 对平均中的每个时刻使用，至多 $C_\ell\epsilon D\log^{3/2}(2N_s)$。故在 $0\le t\le C D$，协方差之差乘 $D$ 仍为 $o(1)$。于是固定 $x\ge0$ 有
$$
 D\langle F_D,P_{xD}F_D\rangle\longrightarrow2B_\ell(1-x)_+,\qquad
 \mathcal V_{xD}(F_D)\longrightarrow
 B_\ell\begin{cases}x-x^2/3,&0<x\le1,\\1-1/(3x),&x\ge1.\end{cases} \tag{2928}
$$
第二式用平稳三角积分及 $D\|F_D\|^2=O(1)$ 作支配。每个固定 $x$ 对应穿板以前的时间。随后取 $x\to\infty$ 也不能交换成板列之前的逐板 DC。

## 5. 有限复算与仍待证明的配对

[谐通道积分](../scripts/check_harmonic_face_tail.py)直接求未到达的几何尾，避免用两个接近的数相减。[$M=12,24,32$ 与一维对照](../scripts/round126_harmonic_face_tail.json) 中，$M=32$ 时 $c_3=0.10189333$，$u=128,2048,8192$ 的缩放尾为 $0.10307626,0.10195574,0.10192278$。系数积分的数值是浮点近似；(2920) 给解析结论。

[真实 Gibbs 初值检验](../scripts/check_nonlinear_time_average.py)使用两个 Neumann 项与独立训练得到的 $W$。在 $n,M=(6,3),(8,3),(8,4)$ 的每个板用 512 个训练初态，另用 112 个独立验证初态；同一初态作反时并在实际传播段耦合两种步长的浴噪声。[$D=1$ 的结果](../scripts/round126_nonlinear_time_average.json)验证 $F_D$ 动量偶、$h_D$ 奇；将步长从 $1/16$ 减至 $1/32$，(2922) 生成元恒等式的均方根残差从 $0.000358$–$0.000368$ 降至 $0.000089$–$0.0000915$。$(8,4)$ 板在时差 $D/2,2D$ 的慢协方差分别是 $0.0002533\pm0.0000448$、$0.0000059\pm0.0000265$（独立初态一个标准误）。该数据不覆盖增长 $D$、极晚时间或逐板无限等待；没有从其估计电导。

**当前关口。** 真实 $f$ 的整个 $B_\ell$ 在早窗可以由直流贡献趋零的 $R_D$ 产生。剩下所需的一个实际值为 $\lim N_{F_D F_D}(0)=C_{\rm free}-G_\ell$，等价的带号测量见 (2925)。下一步直接界定这个慢观测与原浴热在已识别穿板窗和 R94 末端之间的累计响应。在此之前不宣称得到跨尺寸直流匹配、厚板 Fourier 系数或完整的非线性极晚衰减率。本轮为纸面推导，未独立重审上游证明，未运行 Lean 或 CI。
