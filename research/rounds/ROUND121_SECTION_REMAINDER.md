# R121　从所有内截面提取一个通量，测量电阻的零频力谱

[第六阶段](../PROJECT_LOG.md#stage-6-progress)比较固定厚度的穿板电导 $G_\ell$ 与真实逐板稳态 $G_n^{\rm dc}$。沿用 [R120](ROUND120_ROTATION_CONTACT.md) 的物理时钟 $T=-L$、$U_z=(T+z)^{-1}$、$b=\sigma/M=\partial_F^*h$，$\|h\|^2=1/2$。$\Theta$ 反转动量。下文 $M$ 是横边长。按 R99 取 $\delta\to0$，固定 $\epsilon^2n\to\ell\in(0,\infty)$。从同一原方程改选能量和截面子空间，不假设新投影与 (2853) 的投影可交换。

## 1. 一次消去所有内截面间的储能

编号 $i=0,\dots,n$，记 $E_i=M^{-1}\sum_y(e_{i,y}-\mu e_{i,y})$，每键势在两端各占一半，$J_i=M^{-1}\sum_y I_{(i,y),(i+1,y)}$。取 $\mathcal I=\{1,\ldots,n-2\}$。令 $\mathcal F=\operatorname{span}\{E_i:2\le i\le n-2\}$、$\mathcal D=T\mathcal F$，$R$ 投到两者的正交补，$T_R=RT|_{\operatorname{ran}R}$。原逐层守恒给
$$
 TE_i=J_i-J_{i-1},\quad
 \mathcal D=\left\{\sum_{i\in\mathcal I}c_iJ_i:\sum_i c_i=0\right\}.
                                                                     \tag{2854}
$$
$\mathcal F$ 偶、$\mathcal D$ 奇，两者均不含面动量。未移除外面的浴键。令 $H_{ij}=\langle J_i,J_j\rangle$。在同一横向点记 $d_i=q_{i+1}-q_i$。精确地
$$
 H_{ii}=\tfrac12\mu d_i^2,\quad H_{i,i+1}=\tfrac14\mu(d_i d_{i+1}),
 \quad H_{ij}=0\ (|i-j|>1),\qquad cI\le H\le CI .                 \tag{2855}
$$
独立高斯动量强制同一格点，横向平移消去恰好 $M^2$ 个副本。真实位置协方差 $\Sigma$ 有一致上下界：上界用强凸 Poincaré，下界由 $\mu[q(\nabla U)^\top]=I$、$\mu[(\nabla U)(\nabla U)^\top]=\mu\nabla^2 U\le CI$。任意 $\sum c_iJ_i=p^\top A q$ 的范数平方与 $\|A\|_{\rm HS}^2$ 可比；每个相邻 $p_{i,y}q_{i+1,y}$ 系数属于唯一一个 $c_i$，给下界，上界由有界近邻数给出。静态矩阵确定唯一共同通量
$$
 t=H^{-1}{\bf1},\quad a=({\bf1}^\top t)^{-1}\asymp n^{-1},
 \quad u=a\sum_{i\in\mathcal I}t_iJ_i,\qquad
 RJ_i=u\ (i\in\mathcal I),\quad \|u\|^2=a .                        \tag{2856}
$$
每个 $J_i-u$ 的系数和为零，且 $u$ 对所有零和流正交。没有用均匀权代替真实权重。

对第 $i$ 个截面，把左侧各层赋权 $1/2$、右侧赋权 $-1/2$ 得储能 $e_i$，满足 $Te_i=b+J_i$。不同 $e_i$ 的差已在 $\mathcal F$ 内。故
$$
 e=Re_i=\tfrac12R(E_0+E_1-E_{n-1}-E_n),\quad
 \|e\|\le C,\quad T_R e=b+u,\quad \partial_F e=h,\quad T_R^*e=b-u .
                                                                     \tag{2857}
$$
各层中心能量范数一致有界，对位置用 Poincaré 与局部六矩，对动量用独立性。$e_i$ 是偶量，去掉的分量仅为内层能量，其生成元像已在 $\mathcal D$ 内。且 $D e=b$，$D=\partial_F^*\partial_F$，由两个端面的动量二次式直接得到。原储能范数可达 $C\sqrt n$，投影后只需四个外层，在物理单位是一致常数。

## 2. 投掉能量剖面后，逐板零频不变，穿板端也有一致精度

令 $m_R(z)=\langle b,(T_R+z)^{-1}b\rangle$、$m(z)=\langle b,U_zb\rangle$，$\beta=nz$。$T_R$ 的逐板最大增生由有限维测试及其双向有界耦合得到。充分小 $\beta$ 和充分大板上，
$$
 0\le m_R(z)-m(z)\le C_\ell[\beta+(\delta+\epsilon)^2],
 \qquad m_R(0+)=m(0+) .                                            \tag{2858}
$$
$\|\sum c_iE_i\|\ge c\|c\|_2$ 只用动量平方的独立涨落。减去能量的中心四次位置部分即得中心二次式，所减部分范数至多 $C\epsilon\|c\|_2$，由位置 Poincaré 及单点六矩。$b$ 为法向镜像奇，(2858) 仅需该热扇区，正交的镜像偶扇区仍可一同投掉。二次部分满足 [R104 (2583)](ROUND104_CONDITIONAL_HEAT.md) 的实际源试探，应用 [R120 (2844)–(2845)](ROUND120_ROTATION_CONTACT.md) 的耗散证明得 $0\le zP_{\mathcal F}U_z|_{\mathcal F}\le\eta I$ 在热扇区成立，$\eta=C_\ell[\beta+(\delta+\epsilon)^2]$。对偶储能组，[R111 (2707)、(2711)](ROUND111_STRESS_AT_ZERO.md) 的有限空间公式给 $m_R-m=z\langle f,(I-zP_{\mathcal F}U_z|_{\mathcal F})^{-1}f\rangle$，$f=P_{\mathcal F}U_z b$。伴随面耗散给 $z\|f\|^2\le\eta\|h\|^2$。符号与 R120 的奇转动组相反。零端使用原固定板解 $x_0=T^{-1}b$：$x_0\perp T\mathcal F$，$T_R R x_0=b$，测试伴随方程得标量零宽极限。没有要求 $x_0$ 的跨尺寸范数界。

令 $R_z=(T_R+z)^{-1}$，$g(z)=\langle u,R_z u\rangle$。由 (2857)，$R_z u=e-R_z b-zR_z e$，且 $R_z^*u=-\Theta R_z u$。在原规范中，
$$
 \begin{split}
 g(z)&=\tfrac12-m_R(z)+z\|e\|^2-2z\langle e,R_z b\rangle-z^2\langle e,R_z e\rangle,\\
 g(0+)&=G_n^{\rm dc},\qquad
 |g(z)-(\tfrac12-m_R(z))|\le C\sqrt z \quad(0<z\le1).
 \end{split}                                                       \tag{2859}
$$
用 $\langle e,b\rangle=1/2$、$\|R_z b\|\le\|h\|/\sqrt z$ 和 $\|R_z\|\le1/z$。固定板先到零，真实 $G_n^{\rm dc}>0$ 用 [R50 (830)](ROUND50_RESONANT_ACTIONS.md)。由 [R99 (2461)](ROUND99_DELAYED_HEAT.md) 的试探和伴随反演，
$$
 |g(\beta/n)-g_p|\le C_\ell[\beta+\delta+\delta^2/\beta+
                         (\delta+\epsilon)^2+\sqrt{\beta/n}]
 \quad (0<\beta\le\beta_0).                                        \tag{2860}
$$
物理单位 $T\pi=b+r$，$\|\pi\|\le C\sqrt n$、$\|r\|\le C\delta/\sqrt n$。故 $\|U_z^*b\|=\|U_zb\|\le C\sqrt n(1+\delta/\beta)$，与 $r+z\pi$ 配对，再用 (2858)–(2859)。$g_p\to G_\ell>0$，正性亦见 [R27 (256)–(259)](ROUND27_KINETIC_DC.md)：零能量的极小元须有相同的两端值，与两个指定浴值不符。

## 3. 电阻的输入只有一个显式的真实力

令 $Q=R-P_u$，$P_u$ 投到 $u$ 的一维张成，$A_Q=QT|_{\operatorname{ran}Q}$。它同时去掉了所有选中的内层储能以及每一个 $J_i,\ i\in\mathcal I$。因为 $u$ 不含面动量，$T^*u=-Tu$；$Tu$ 为偶，对 $\mathcal F$ 的配对为 $-\langle u,T\mathcal F\rangle=0$。故 $\psi=Tu/a$ 本身已在 $Q$ 内。对 $u$ 单独作一次分块消去，得
$$
 \begin{split}
 {\cal M}_n(z)&=\langle\psi,(A_Q+z)^{-1}\psi\rangle,\qquad
 \frac1{g(z)}=\frac z a+{\cal M}_n(z),\\
 {\cal M}_n(0+)&=\frac1{G_n^{\rm dc}},\qquad
 {\cal M}_n(\beta/n)\longrightarrow \frac1{G_\ell}
 \quad\text{若}\quad \delta^2\ll\beta\ll1 .
 \end{split}                                                       \tag{2861}
$$
在单位向量 $u/\sqrt a$ 上对角生成元为零，非对角是 $\pm Tu/\sqrt a$ 的互伴，所以取逆后为正记忆加 $z$，再按 $\|u\|^2=a$ 恢复。$z/a=O(\beta)$。传播在真实生成元的指定压缩中；未经投影的力自相关不能代替记忆。

令 $B_\perp=I+\Delta_\perp$（$\Delta_\perp$ 为正图 Laplacian），$q_i,p_i$ 表示一整层横向向量，$d_i=q_{i+1}-q_i$，幂和乘积按分量。写
$$
 Z_i=\frac{\|p_i\|^2-q_i^\top B_\perp q_i+d_{i-1}^\top d_i-
                      (\epsilon/2)\sum_y q_{i,y}^4}{2M},\quad
 U_i=-\frac{\epsilon}{4M}\sum_y(q_{i,y}+q_{i+1,y})d_{i,y}^3 .
$$
在内层，原 Hamilton 方程逐项给
$$
 TJ_i= Z_{i+1}-Z_i+U_i,\qquad
 \psi=\sum_{i\in\mathcal I}t_i (Z_{i+1}-Z_i+U_i).                 \tag{2862}
$$
法向弹簧给 $d_i^\top(d_{i+1}-d_{i-1})$，横向刚度自伴。四次项只用 $(x^3+y^3)(y-x)=[y^4-x^4+(x+y)(y-x)^3]/2$。面 OU 在这些截面上为零。各 $Z_i,U_i$ 可一起改为各自的 Gibbs 中心量，下文加上圈标示中心化。

设 $t_{\rm per}$ 为在同尺寸三维法向也封成周期、保留真实四次势时，由一个平面的协方差所得的 $(H^{\rm per}_{ii}+2H^{\rm per}_{i,i+1})^{-1}$。这个数只用于静态估计。记 $d(i)$ 为 $i$ 到 $\mathcal I$ 两端的距离。则
$$
 |t_i-t_{\rm per}|\le C e^{-c d(i)},\quad
 \psi=t_{\rm per}\sum_{i\in\mathcal I} U_i^\circ+\psi_{\rm end},
 \qquad \|\psi\|\le C(1+\epsilon\sqrt n)\le C_\ell .               \tag{2863}
$$
$\psi_{\rm end}$ 可用距端面 $L+O(1)$ 层以内的中心多项式逼近，二范数误差 $C e^{-cL}$。这是静态范数界，未将此误差放进无界零频逆中。

给出细节以说明没有使用全局 Gibbs 密度比较。将两端之间的闭合弹簧强度由零增至一。局部二次量的期望导数为负的该量与边界弹簧总势的协方差。在任一插值下使用位置可逆生成元 $\Delta-\nabla U\cdot\nabla$ 的积分分部：$\operatorname{Cov}(f,B)=\int_0^\infty\mu[\nabla P_s f\cdot\nabla B]\,ds$。强凸给收敛。沿位置辅助流，导数传播由 $-\nabla^2U$ 生成；非对角为非负、度数有界的弹簧率，对角另有至少一的衰减。逐项比较给每个导数核分量的确定上界，为固定弹簧图热核乘 $e^{-s}$。按图距作指数加权，每行和至多 $\exp[-s+C(e^\gamma-1)s]$，取小 $\gamma>0$ 后可积。局部二次梯度每点二范数有界，边界总势梯度各面点二范数也有界；逐点 Cauchy 后对所有面坐标求和已由此核支付，没有 $M^2$ 因子。因此 (2855) 的非零元与周期板相应元相差 $O(e^{-c d(i)})$。三对角一致谱界使 $H^{-1}$ 的元指数衰减：用 $\Lambda\ge\|H\|$ 展开 $(I-H/\Lambda)^k/\Lambda$，有限步支撑且范数按几何级数下降。将 $H(t-t_{\rm per}{\bf1})$ 的边缘误差同此核卷积即得权重界；周期的常数行和有一致正下界也由 (2855) 的同一速度证明。

常权应力差只剩两个端点。其余带 $t_i-t_{\rm per}$ 的项指数靠面；各中心 $Z_i$ 范数一致有界、$\|U_i^\circ\|\le C\epsilon$。整个体内和另由位置 Poincaré 得 $\|\sum U_i^\circ\|^2\le C\epsilon^2 n$：每个位置导数只碰两个相邻截面的至多三次多项式，横向求和正好抵消归一。故 (2863) 成立。物理时钟下无需对范数随体积增长的力另假设谱紧性。

## 4. 已确定的频谱窗口和剩余的零频条件

设 $\nu_n$ 为 $\langle\psi,e^{-|s|A_Q}\psi\rangle$ 的偶正谱测度，采用 $\cos(\omega s)$ 约定。这一压缩半群不必是 Markov 半群。对递增的有限时间点，构造算子核，上三角取正向收缩，下三角取伴随。逐次添最后一点时，新列等于前一末列乘该段收缩 $C$，对角所需余量为 $I-C^*C\ge0$；于是核正定。实自相关的 Bochner 表示给
$$
 {\cal M}_n(z)=\int_\mathbb R\frac{z}{z^2+\omega^2}\,d\nu_n(\omega),
 \qquad \nu_n(\mathbb R)=\|\psi\|^2\le C_\ell .                    \tag{2864}
$$
取任意 $r_n=\beta_n/n$，$\delta^2\ll\beta_n\ll1$，这里的 $\ll$ 指比值趋零。在每个有界区间上，
$$
 \frac{\nu_n(r_n\,dx)}{r_n}\ \longrightarrow\
 \frac{dx}{\pi G_\ell}\quad\text{对紧支连续测试},\qquad
 \frac{\pi\,\nu_n([-r_n,r_n])}{2r_n}\ \longrightarrow\ 1/G_\ell .
                                                                     \tag{2865}
$$
对每个固定 $t>0$，新测度的 Poisson 配对为 $\mathcal M_n(tr_n)\to1/G_\ell$，由 (2861)。每个紧区间质量一致有界；在 $|x|>L\ge t$，该配对的尾部至多 $(2t/L)\mathcal M_n(Lr_n)$。故沿任何子列的局部弱极限有同一组完整 Poisson 配对，没有逃到无穷的常数项。偶测度经 $x\mapsto x^2$ 推送后，这些配对除以 $t$ 即所有正参数的 Stieltjes 变换，它们唯一确定测度（先乘 $(1+x^2)^{-1}$ 化为有限测度）。常密度 $1/(\pi G_\ell)$ 满足全部配对。区间边界无原子，得第二式。也因此，对任意固定 $0<\alpha<1$，在 $\delta^{2-\alpha}\le nr\le\delta^\alpha$ 上第二式一致成立，否则可取违反的一列半宽。

逐板固定 $n$，另令 $r\downarrow0$。使用 (2861) 的**零端**和同一个正测度论证，得独立的恒等式
$$
 \lim_{r\downarrow0}\frac{\pi\nu_n([-r,r])}{2r}
    =\frac1{G_n^{\rm dc}} .
 \qquad
 \frac2t\int_{\mathbb R}\frac{1-\cos(t\omega)}{\omega^2}\,d\nu_n
    \longrightarrow\begin{cases}2/G_n^{\rm dc}&t\to\infty\ \text{逐板},\\
                        2/G_\ell&t=1/r_n\ \text{如 (2865)}.
                       \end{cases}                                 \tag{2866}
$$
后一式由同一缩放极限；$(1-\cos x)/x^2$ 连续延拓、积分为 $\pi$，远尾用 (2865) 证明中的 $t=1$ Poisson 核比较。在所有已控制窗口，力谱的常密度已确定；仍须判定各板原点处的密度在跨尺寸时是否保持这个值。这里给对称区间密度，不要求谱在每个固定板零点附近有连续的密度函数。只估计 $\nu_n([-r,r])$ 而不除以 $r$，不足以得出 (2866) 两种读数相等。

## 5. 检查与下一步

[单列板计算](../scripts/check_section_resistance.py)及[输出](../scripts/round121_section_resistance.json)从原 Gibbs 转移求积、精确动量矩、分别构造的截面及加速度组装有限 Galerkin 矩阵。$n=6,\epsilon=.2$ 比较 96 与 128 点位置求积，另用 $n=8,\epsilon=.35$。检查投影后各截面相同、四外层储能、(2858) 的有限空间公式、(2859) 两端和 (2861) 的电阻，最大误差低于 $6.2\,10^{-11}$。初始仅含二次、多项式储能及一组指定力的低块使零频伪逆不稳定，$n=6$ 的电阻乘积误差达到 $.90$；保留全部 $p_iq_j^3$ 通道后按原等式重新核验。此时两个有限矩阵电阻为 7.76927、8.07965，半宽 $10^{-5}$ 的区间密度乘 $\pi$ 与之分别相差低于 $9\,10^{-8}$、$2\,10^{-8}$，谱读数另有 $10^{-9}$ 的 Poisson 平滑。未用矩阵的有限 DC 认证原板 DC。

[静态权重程序](../scripts/check_static_section_weights.py)及[输出](../scripts/round121_static_weights.json)另在单列 $n=8,16,24,40$ 以两种求积比较真实开板权重与同参数周期行和的逆。$n=40$ 时二者的差在边缘约 1.012，向内五层为 $1.74\times10^{-4}$，十层为 $2.30\times10^{-8}$。这是对 (2863) 的有限静态检查。

[三维原轨道程序](../scripts/check_layer_force_paths.py)及[输出](../scripts/round121_force_paths.json)在 $(n,M)=(6,3),(8,3),(9,4)$ 各以 512 个独立 Gibbs 样本训练 (2855) 的静态权重，另以 256 个新起点验证。三个留出矩阵的 $\|H_{\rm hold}t-{\bf1}\|_\infty$ 为 .045、.077、.078。逐步核对应力差和纯位置四次源相加等于实际加速度，并在物理时间 $n$ 以共用两面噪声比较步长。积分加速度和初末通量的路径恒等式均方根误差由约 .295–.382 降为 .073–.095。输出保留四次项、应力项及交叉；普通轨道的力自相关未使用 $Q$ 投影，不能当作 (2864) 的测量。三项程序均重跑并逐字节核对。

**当前关口。** 尚需控制 (2866) 中最细区间的归一化质量。下一步在 (2862) 的显式源上区分面附近应力与体内纯位置四次力，在同一 $Q$ 传播中保留二者交叉，判断哪部分可能改变趋于零频的区间密度。未改变固定板先取 DC 的次序或预定碰撞算子。完整上游推导未独立复核，未运行 Lean 或 CI。
