# R142　真实板的分层热交换与极晚截断以前的净热

固定 R140 的三维原板、原 Gibbs 和单位面浴。$N=n+1$，$D=M^2$，$M\asymp n$，$n\epsilon^2\to\ell>0$。两侧浴温为 $1\pm\Delta/2$，初态固定为等温平衡。$\delta$ 表示在零点的温差导数。浴热向内为正，$Q_{L,m}$ 按 $M$ 归一，与 [R140 (3099)–(3102)](ROUND140_TRANSVERSE_HEAT_TRANSFER.md) 相同。

## 1. 哪一段晚时已经可以直接使用

一维 [R214 (1)](https://github.com/walu7827/hilbert-sixth-fourier/blob/7d8439d10402209ac7707a9a7cf1eb263a925c6f/kinetic_memory_wall/reviews/20261127/OPEN_CHAIN_SHEAR_DC_BOUND.md) 给每条固定非线性链上居中光滑观测的任意负幂衰减。其常数依赖链长、耦合及观测。[一维 P2、P4](https://github.com/walu7827/hilbert-sixth-fourier/blob/7d8439d10402209ac7707a9a7cf1eb263a925c6f/kinetic_memory_wall/GOAL_STATUS.json) 区分了正宽晚尾与撤宽后直流。一维谐跨面脉冲的 $u^{-3/2}$ 累计尾已逐横模用于[三维 R126 (2920)](ROUND126_BULK_HEAT_RETURN.md)，先取板列再令 $u=t/n$ 增长。

对本题的**真实非线性净热**，直接用[三维 R94 (2360)](ROUND94_RETURN.md)。当 $t\ge T_{\rm dc}=[C n^{1/3}(\log n)^{2/3}]^n$，三角净热 $V_t$ 到逐板电导 $G_n$ 的误差对每个固定 $a>0$ 为 $O_a(n^{-a})$。这给充分截断时间，不主张它是实际弛豫时间。[R99 (2463)](ROUND99_DELAYED_HEAT.md) 在另一端给 $V_{t_0}=G_\ell+o(1)$，其中 $t_0=nR_n$，$R_n\to\infty$，$R_n\delta_{99}^2\to0$。因此总热仍需估的量是 $V_{T_{\rm dc}}-V_{t_0}$。这里没有把 R94 的标量估计扩张给任意角权。

## 2. 每一层有哪些热能真正换到别的横模

取实自伴横 Fourier 乘子 $P_m$，$\bar m=D^{-1}\mathrm{tr}\,P_m$，$\|m\|_D^2=D^{-1}\mathrm{tr}\,P_m^2$。$c_j=\mu(q_{j,y}^2)$ 与横坐标 $y$ 无关。记 $\chi_j=q_j^{\circ3}-3c_jq_j$，$d_j=q_{j+1}-q_j$，定义未归一的截面及交换率
$$
 I_{j,m}=-\tfrac12(p_j+p_{j+1})^T P_m d_j,\qquad
 C_{j,m}=\epsilon\,\chi_j^T(P_m-\bar m I)p_j.                 \tag{3125}
$$
分层能量 $e_{j,m}$ 的二次部分包括 $p_j^TP_mp_j/2$、$(1+3\epsilon c_j)q_j^TP_mq_j/2$、每个横向正向键的二次差按 $P_m/2$ 计，以及与本层相邻的各法向键 $d^TP_md/4$。再加入 $\epsilon\bar m\sum_y(q_{j,y}^4-6c_j q_{j,y}^2)/4$。$m=1$ 时正好恢复原层能量。对 $0\le b<n$ 逐路径有
$$
 M Q_{L,m}[0,t]=\Delta_t\sum_{j=0}^b e_{j,m}
             +\int_0^t \left(I_{b,m}+\sum_{j=0}^b C_{j,m}\right)ds . \tag{3126}
$$
这里 $\Delta_t$ 是观测的首尾差。对动能作 Itô 微分，横向线性刚度与乘子对易，法向键的两半相加给 $I_{j,m}$。来自四次力及加入的势能项的差正是 $-C_{j,m}$。端面动能接受的 OU 热保留其迹修正。这也证明逐层公式，无需各模单独守恒。

两浴驱动保持同时变号对称。一点均值始终为零，等温 Gibbs 中所有 $q,p$ 的二点配对均为零。因此对准备过程的每一时刻以及有限板的稳态导数都有
$$
 \delta\mathbb E C_{j,m}
 =\epsilon\sum_{y,z}(P_m-\bar m I)_{yz}\,
   \delta\,{\rm cum}(q_{j,y},q_{j,y},q_{j,y},p_{j,z}).              \tag{3127}
$$
这是对四点累积量定义中的三项配对求导。每项只剩 $c_j\,\delta\mathbb E(q_{j,y}p_{j,z})$。$c_j$ 取真正的等温方差，并未把动力学或静态分布改成谐模型。

## 3. 穿板窗和逐板直流可把浴面读数移向板内多远

用 $\mathcal I_{b,t}(m)=(Dt)^{-1}\delta\int_0^t\mathbb E I_{b,m}\,ds$，以及 $\Gamma_t(m)=(Mt)^{-1}\delta\mathbb E Q_{L,m}$。$\Gamma_t$ 的另一个定义见 R140。若 $2b+2<n$，则在所有 $t>0$ 上
$$
 |\Gamma_t(m)-\mathcal I_{b,t}(m)|\le
 C\sqrt{(b+1)/t}\,\|m\|_D+
 C\epsilon L_b\sqrt{b+1}\,\|m-\bar m\|_D,\quad
 L_b=e^{C(b+1)\log(b+2)+C\epsilon(b+1)^2}.                         \tag{3128}
$$
证明中 $B=(b_{L,1}-b_{R,1})/2=\partial^*h$，其中 $b_{a,1}=(|p_a|^2-D)/M$，$h=(p_L,-p_R)/(2M)$。这是物理时钟。$Y_s^*=\int_0^sP_r^*B\,dr$，则 $\|Y_t^*\|\le C\sqrt t$，$t^{-1}\int_0^t\|\partial Y_s^*\|^2ds\le C$，$\|T^*Y_s^*\|\le2\|B\|$，由 $\partial_sY_s^*+T^*Y_s^*=B$ 的能量等式及收缩得到。温差导数的源是 $M B$。真实 Gibbs 的强凸方差界给 $\mathrm{Var}(\sum_{j\le b}e_{j,m})\le C D(b+1)\|m\|_D^2$。具体地动量二次用独立高斯，位置梯度包含有限个相邻层的 $P_m q$ 及横移，还含 $\epsilon\bar m\,q^{\circ3}$。$\mathrm{Cov}(q)\preceq I$ 与单点六阶矩分别支付，故无算子最大值费用。储能项配 $Y_t^*/(Mt)$ 得第一项。

令 $F=M^{-1}\sum_{j\le b} C_{j,m}$。动量独立给 $\|F\|\le C\epsilon\sqrt{b+1}\|m-\bar m\|_D$，因为 $\mathrm{Cov}(\chi_j)\preceq C I$（对线性组合用强凸方差界及单点四阶矩）。$F$ 为至多四次的多项式，每个动量项在左薄层。用 [R129 (2960)–(2963)](ROUND129_SIXTH_DC_RETURN.md) 的伴随弱导数估计测试 $Y_s^*$，均时后界为 $C L_b\|F\|$。因此这一项不随读时累积。上式对尺寸依赖的整个角权族齐次成立。

逐板取直流后还可保留 $G_n$ 的大小。对各层任取实权 $m_j$，有
$$
 \left|D^{-1}\delta\pi_\Delta\left[\sum_{j\le b} C_{j,m_j}\right]\right|
 \le C\epsilon L_b\sqrt{G_n}
        \left(\sum_{j\le b}\|m_j-\bar m_j\|_D^2\right)^{1/2}.       \tag{3129}
$$
$\pi_\Delta$ 表示同一板的真实两浴稳态。在固定板由 [R50 (865)–(867)](ROUND50_RESONANT_ACTIONS.md) 和逐板混合，导数为 $M\langle x^*,\cdot\rangle$，$T^*x^*=B$。令 $H=T-\partial^*\partial$ 是反对称 Hamilton 部分，$r=\partial x^*-h$。动量反演与浴热方差公式给 $\|r\|^2=G_n$，也可展开平方并用 $\|\partial x^*\|^2=\langle x^*,B\rangle$ 验证。取 $y=x^*-H_{\rm tot}/(2M)$，则 $Hy=\partial^*r$ 且左浴动量梯度为 $r_L$。以下仅从左面递推。

为说明右端散度不会引入未知费用，在 [R129 (2961)](ROUND129_SIXTH_DC_RETURN.md) 的两次导数交换中用 $H$ 代替 $T$，相应略去摩擦项。每个源项对次数 $d$ 的测试行族 $u$ 弱配时等于 $\langle r,\partial\sum_i\partial_i^*u_i\rangle$（按位置或动量选 $i$），绝对值由 (2958) 两次至多给 $B_{d+3}^2\|r\|\|\mathbf u\|$。其它项由 (2959) 控制 $H$ 在测试上的范数和同层 Hessian 的费用。向内每层的未知相邻层系数为 $-1$，最多增加四个次数，按 (2960) 同样的有限分支求和得到左侧所有动量的至多三次弱导数范数 $\le L_b\|r\|$。以行族 $M^{-1}\epsilon(P_{m_j}-\bar m_j I)\chi_j$ 测试；减去的 $H_{\rm tot}/(2M)$ 在此配对为零，由动量均值为零得证。没有断言右面梯度也小。

例如 $b=\lfloor\sqrt{\log n}\rfloor$ 时 $\epsilon L_b\sqrt{b+1}=n^{-1/2+o(1)}$。在 $t=t_0$ 与逐板直流，带权浴热的差都可移到**同一内层截面**再比较，$L^2$ 单位角权的总误差为 $o(1)$。对总热 $m=1$，交换严格为零，储能估计可对所有 $b<n$ 直接使用，不需要薄层递推。两次读数间的截面净流变化仍无小量证明。

## 4. 用真实连通四点热交换读出穿板窗内的碰撞

取固定光滑横向偶权 $m$（逐轴反射不变），$\varphi\in C^1[0,1]$ 且两端为零，$\varphi_j=\varphi(j/n)$。写 $\bar H_R=(\ell R)^{-1}\int_0^{\ell R}H(\tau)\,d\tau$，$H$ 为预定 $A_3$ 的零初值两浴输运解，$v$ 为法向群速。固定 $R>0$ 时
$$
 \lim_n {1\over D nR}\delta\int_0^{nR}\sum_j\varphi_j\,\mathbb E C_{j,m}\,ds
 =\int_0^\ell\varphi(x/\ell)
     \langle m-\bar m,A_3\bar H_R(x)\rangle_{k}\,dx .               \tag{3130}
$$
按 (3126) 的逐层式，左边精确等于加权键流项减终点储能项。离散权分别为 $\varphi_{j+1}-\varphi_j$ 和 $\varphi_j$。由 [R41 (502)](ROUND41_CROSSING_TAIL.md) 和 [R25 的键流与储能符号](ROUND25_POSITIVE_WIDTH.md)，其极限为
$\int_0^1\varphi'(X)\langle mv,\bar H_R(\ell X)\rangle\,dX
-R^{-1}\int_0^1\varphi(X)\langle m,H(\ell R,\ell X)\rangle\,dX$。两项的二次符号分别是 $mv$ 与 $m$；横乘子与谐刚度对易，法向键两端各半的定位误差对固定光滑权趋零。层系数 $c_j$ 有界，储能中的 $\epsilon$ 修正的居中范数为 $O(\epsilon\sqrt{ND})$，按上节的末点估计除 $Mt$ 后为 $O(\epsilon/\sqrt R)$。镜像对称性只让实际非零的测试奇部分进入 R41。将输运方程 $\partial_\tau H+v\partial_x H=-A_3H$ 对时间和空间分部，由 $A_3 1=0$ 即得 (3130)。

对 $R_n\to\infty$、$R_n\delta_{99}^2\to0$，同一原板量还有
$$
 \lim_n {1\over D nR_n}\delta\int_0^{nR_n}\sum_j\varphi_j\,\mathbb E C_{j,m}\,ds
 =\int_0^\ell\varphi(x/\ell)
     \langle m-\bar m,A_3H^{\rm ss}(x)\rangle_k\,dx .               \tag{3131}
$$
这里 $H^{\rm ss}$ 是动力学板的稳态。给出扩窗的理由。储能项由上节估计为 $O(R_n^{-1/2})$。对键流取穿板时钟的居中源 $J_n=(\sqrt n/M)\sum_j(\varphi_{j+1}-\varphi_j)I_{j,m}$，准确取其镜像奇部分，其范数一致有界。用动量独立和有界位置协方差，对相邻键重叠只付固定倍数即得。归一后的键流响应为 $\langle J_n,\mathcal R_R^*B_c\rangle$，$B_c=\sqrt n B$，$\mathcal R_R=\int_0^R(1-r/R)e^{-rK}\,dr$，$K=nT$。

对 $J_n$ 与 $B_c$ 分别用 [R56 (1036)–(1037)](ROUND56_CROSS.md) 和 [R99 (2460)–(2463)](ROUND99_DELAYED_HEAT.md) 的试探。前者是范数有界的真实二次右端，(556) 给有效逆的一致界，(1037) 中将 $B_c$ 换成 $J_n$ 即得 $Kp_J=J_n+w_J$，$\|p_J\|\le C$、$\|w_J\|\le C\delta_{99}$。后者按动量反演取伴随试探 $K^*p_B=B_c+w_B$，同样有界并有同阶余项。实际配对写为 $\langle B_c,\mathcal R_R J_n\rangle$。用 $K\mathcal R_R=I-\bar P_R$、$\bar P_R=R^{-1}\int_0^R e^{-sK}ds$，先代入 $J_n=Kp_J-w_J$，再用 $B_c=K^*p_B-w_B$ 估计另外两项。它与随板而定、与时长无关的 $\langle B_c,p_J\rangle$ 的差为 $O(R^{-1}+\delta_{99}+R\delta_{99}^2)$，常数与 $R$ 无关。先比较固定大 $R$ 和 $R_n$，再由 (3130) 及输运稳态收敛令 $R\to\infty$。该论证只把真正连通热交换识别到指定增长窗，并未将 $R_n$ 取到逐板直流。

## 5. 原板测量与动力学核对

[非线性轨道脚本](../scripts/check_layer_collision_balance.py) 与[原板结果](../scripts/round142_layer_collision_balance.json) 采用两块板，每块 768 个独立平衡初态，另用两批各 4096 个独立样本估计 $c_j$。原势 Gibbs 用谐提议拒绝采样。两浴同时按相反方向升降温，共噪声比较 BAOAB 步长 $1/24$ 与 $1/12$，测量 $n,3n,6n$。取 $m=1_{k_2=0}-1/M$ 和 $\varphi(X)=\sin(2\pi X)$。细步 $6n$ 的层加权交换为 $(1.65\pm3.04)10^{-5}$ 与 $(-5.69\pm1.97)10^{-5}$，分别对应 $(n,M)=(4,3),(5,4)$；误差为独立轨道的一倍标准误。两板的体内平衡式离散残差分别为 $3.08\,10^{-6},2.41\,10^{-6}$，前两层与浴面的残差为 $-5.67\,10^{-6},-3.96\,10^{-6}$。能量和电流用连续公式在离散轨道上求积，残差不精确为零。两板不足以判定无限尺寸的符号或真正直流。

[独立的动力学脚本](../scripts/check_angular_kinetic_flux.py) 与[四组有限格结果](../scripts/round142_angular_kinetic_flux.json) 对边界热流、体内流散度及带权碰撞分别求积。高斯共振展宽后在离散矩阵上显式投影掉能量及数目两个不变量。$6^3$ 格、$\ell=3$、展宽 $.12$ 的平均电导为 $.06213$，此次带权局部碰撞约为 $-9.14\,10^{-7}$。不同格与厚度上后者可以变号；未作格距或展宽外推。这组结果检验有效方程中的归一与符号，原模型证据限于上一段的轨道与前文的纸面推导。

**尚待证明。** 总净热中 $t\ge T_{\rm dc}$ 的部分已由 R94 排除。新的 (3128)–(3129) 排除了薄层内部横模交换作为两个读数间有限差额的来源，(3130)–(3131) 给已识别时段内真正的体内四点交换。未证明后来穿过该内层截面的带号热流仍取 $G_\ell$。下一步直接处理这个截面的两次读数之差。未独立复核上游全链，未运行 Lean 或 CI。
