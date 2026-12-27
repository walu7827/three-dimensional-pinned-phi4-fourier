# 第一百一十九轮　四次慢方向的越界力与稳态电导中的转动项

[R118 (2814)–(2819)](ROUND118_SIXTH_DEGREE_SOURCE.md) 把两个真实截面上的低阶热源分成慢投影和六次越界源。本轮确定四次状态在什么条件下能避开这个越界力，直接计算其中一族在原稳态电导内的全部往返。下文 $T=-L$ 用物理时间，$K=nT$ 用穿板时间；$F=\nabla U=K_0q+\epsilon q^{\circ3}$ 是实际力梯度，$K_0$ 含自由端面的原钉扎弹簧。物理时钟的面源 $b=B/\sqrt n=\sigma/M$，$\|b\|=O(1)$，$b=\partial_F^*h$，$\|h\|^2=1/2$。原面积归一电导为 $1/2-\langle b,T^{-1}b\rangle$，零宽只指逐板已构造的热读数。

## 1. 四次至六次的精确核与经过它的慢向量

$U_4=\Pi_6 K\Pi_4$，各阶均按真实 Gibbs 正交。写 $O_4$ 为从最高系数作真实四次正交实现，$f\in{\rm ran}\,\Pi_4$。定义 $\mathcal N$ 为下式多项式经 $O_4$ 实现后的空间，并取所用热对称分量：
$$
 \ker U_4=\mathcal N=
 \{\,O_4[\,Q_4(q)+p^\top\Omega q^{\circ3}\,]\;:\;
 Q_4\text{ 齐次四次},\ \Omega^\top=-\Omega\,\},\qquad
 c n\epsilon\,{\rm dist}(f,\mathcal N)\le\|U_4 f\|
                 \le C n\epsilon\,{\rm dist}(f,\mathcal N).         \tag{2827}
$$
只须对最高系数考察 $\sum_iq_i^3\partial_{p_i}$。输入有至少两个动量时，剩下至多两个位置因素，输出中达到三次的格点唯一，连同输出单项式可还原原输入和被求导的指标。单个输入可以产生多个输出，但不同输入的这些输出互不重合。输入只有一个动量时也如此，唯一例外是 $p_iq_j^3,p_jq_i^3,\ i\ne j$ 都产生 $q_i^3q_j^3$。这些成对列互不相交，各自的差恰给上式的斜对称部分。纯位置列为零。用归一化的对称单项式基，一列的非零系数及配对列的非零奇异值均介于只依次数的正常数之间。由 [R20 (173)](ROUND20_TRUE_ENDPOINT.md) 和物理坐标的有界椭圆变换，真实四、六次范数分别与最高系数的 Hilbert–Schmidt 范数一致等价；对核取距离亦然。对称投影用群平均保持上述分解。

若 $y$ 属于 R118 的真实 $J_4=(P_{\le4}K P_{\le4}+s)\Theta$ 的 $[-\lambda,\lambda]$ 谱子空间，令 $f=\Theta y$，$P_q^{(4)}$ 投到纯位置的真实四次空间，则
$$
 \|(1-P_q^{(4)})\Pi_4 f\|
 \le C\left[\frac{\lambda+s}{n}\|y\|
                    +\frac{\|U_4 f\|}{n\epsilon}\right].           \tag{2828}
$$
具体将 $\Pi_4 f$ 分成 (2827) 中的核与余项，余项的真实范数受第二项控制。将 $P_{\le4}T f$ 测到二次动量 Hermite 乘真实位置二次的分量，范数至多 $(\lambda+s)\|y\|/n$。任意二次输入、纯位置四次均不给这个输出。斜对称部分的真实实现为 $p^\top\Omega(q^{\circ3}-H_1q)$，$H_1$ 是立方位置的真实线性投影；线性校正不会产生上述输出。两个不同动量 $p_i p_j$ 的二次位置系数为常数倍的 $\Omega_{ij}$ 乘 $q_j^2-q_i^2$ 的居中式。不同无序动量对正交，且 $\operatorname{Var}_\mu(q_j^2-q_i^2)\ge c$，由真实二次 Gram 下界和两个不同坐标的最高张量即得。余项在此测试的误差至多 $C$ 乘其范数，因为物理生成元在固定次数到相邻次数间一致有界，见 R20 (173)–(176)。这给 $\|\Omega\|_{\rm HS}$ 的界，再用 (2827)。因此有非消失四次动量分量的单位慢向量，向六次的力须达到 $n\epsilon$ 的相应比例。不能由此断定真传播一定耗散掉该六次输入。

## 2. 用真实力构造转动及其应力

为计算 (2827) 中的斜对称四次项如何与原热流耦合，取实斜对称格点矩阵 $\Omega$，行与列只用距浴面至少两层的点，按原热的横移、横向反射、法向镜像奇性选取。允许任意线性组合。补上明确的二次项，取
$$
 f_\Omega=p^\top\Omega F,\qquad
 g_\Omega=T f_\Omega=-\tfrac12(pp^\top-I):[\Omega,H(q)],
 \qquad H(q)=K_0+3\epsilon\,{\rm diag}(q_i^2).                    \tag{2829}
$$
补二次项的目的在于 $\Omega F$ 对真实位置 Gibbs 密度散度为零：$\operatorname{tr}(\Omega H)=0$、$F^\top\Omega F=0$。故 $f_\Omega$ 与每个 $p\cdot\nabla\phi(q)$ 正交。$g_\Omega$ 的条件动量均值为零。$\partial_F f_\Omega=\partial_F g_\Omega=0$，后者用到 $K_0$ 只跨一层。于是 $T^*f_\Omega=-Tf_\Omega$、$T^*g_\Omega=-Tg_\Omega$。换成 $p^\top\Omega q^{\circ3}$ 一般不再有这个位置散度性质。

置 $\bar H=\mu H$。两次 Gibbs 分部及高斯动量矩给出
$$
 \begin{split}
 \|f_\Omega\|^2&=\operatorname{tr}(\Omega^\top\Omega\,\bar H),\\
 \|g_\Omega\|^2&=\tfrac12\|[\Omega,\bar H]\|_{\rm HS}^2+
 \tfrac92\epsilon^2\!\sum_{ij}|\Omega_{ij}|^2
                        \operatorname{Var}_\mu(q_j^2-q_i^2).
 \end{split}                                                       \tag{2830}
$$
第一式用 $\mu[FF^\top]=\bar H$，第二式用真实 $q$ 条件下中心二次动量的等距公式，再把 $H-\bar H$ 的对角波动分出。$\bar H$ 的谱上下界一致，方差对 $i\ne j$ 有一致的正上下界。因此 $c\epsilon\|f_\Omega\|\le\|Tf_\Omega\|\le C\|f_\Omega\|$，甚至当 $\Omega$ 与平均刚度几乎对易时，真实四次势的曲率涨落仍给出下界。没有把它替换为固定的平均质量。

下一次实际生成元作用包含一个真正的六次量。对镜像奇组合，取 $O_6$ 的真实正交实现，有
$$
 \Pi_6 T g_\Omega=-3\epsilon^2 O_6
     \left[\sum_{ij}p_i\Omega_{ij}q_j^3(q_j^2-q_i^2)\right],
 \qquad c\epsilon^2\|\Omega\|_{\rm HS}\le\|\Pi_6Tg_\Omega\|
                   \le C\epsilon^2\|\Omega\|_{\rm HS}.             \tag{2831}
$$
由 (2829) 中四次最高项再用 $\epsilon q_i^3\partial_{p_i}$ 得出。$p_iq_j^5$ 对不同 $i\ne j$ 是不同的最高单项式，不能由第二个单项式抵消；其余上界仍用固定次数 Gram。六次热源与 $Tg_\Omega$ 的低次项在原动力学中有确定的关系。

对真实半群 $P_t$，取 $b_a=b$ 或单位面积涨落归一的原截面流 $b_a=j_a/\sqrt n$（单截面或其热对称分量）。令 $C_a(t)=\langle f_\Omega,P_t b_a\rangle$。有
$$
 \int_0^t(1-v/t)\langle T g_\Omega,P_v b_a\rangle\,dv
       =\frac{C_a(t)-C_a(0)}{t},\qquad
 \langle T g_\Omega,T^{-1}b_a\rangle=0 .                           \tag{2832}
$$
$C'_a=\langle g_\Omega,P_t b_a\rangle$，$C''_a=\langle Tg_\Omega,P_t b_a\rangle$，且 $\langle g_\Omega,b_a\rangle=0$（面热由独立面动量给出，截面流动量奇）。分部得第一式，固定板在生成元域内读出得第二式。对原有向键 $I_{ij}=-(p_i+p_j)(q_j-q_i)/2$，$\langle f_\Omega,I_{ij}\rangle=-\Omega_{ij}$，由 $\mu[F_iq_j]=\delta_{ij}$。故截面的 $C_a(0)$ 可直接由穿过它的矩阵元算出。面热和单截面流的物理范数一致有界，穿板时间 (2832) 的绝对费用至多 $C\|\Omega\|_{\rm HS}/n$。这是原起点和原传播中 (2831) 与它的低阶伴随项的**合计**，已包含进入更高阶后的返回。没有将六次相关单独置零。

## 3. 在同一个真实直流计算中消去转动和位置梯度

设 $F_p$ 为选定的 $f_\Omega$ 空间，$F_q$ 为 [R110 (2693)–(2694)](ROUND110_SHORT_RETURNS.md) 中真实位置算子 $-\Delta_q+F\cdot\nabla_q$ 的任意有限组同对称正交本征函数。均可随板选择；$F_q$ 也可为空。令 $\mathcal F=F_q\oplus F_p$，$\mathcal G=T\mathcal F$，$V=T|_{\mathcal F}$，$\mathcal R=(\mathcal F\oplus\mathcal G)^\perp$，用 $R$ 表示其正交投影。两组 $F$ 的像各自与原 $F$ 正交。交叉正交也成立：$TF_p$ 是纯二动量应力，$F_p$ 对 $TF_q$ 的正交性来自 (2829) 的真实无散度，两组像的动量奇偶相反。定义
$$
 W=V(V^*V)^{-1},\quad H_0=T-\partial_F^*\partial_F,\quad
 C=R H_0 W,\quad E=R\partial_F^*\partial_F W,\quad
 S=W^*T W,\quad M=W^*W,\quad T_R=RT|_{\mathcal R}.                \tag{2833}
$$
$V^*W=I$，$W$ 只在有限选择的系数空间上求逆，$W_q$ 范数至多一，$W_p$ 范数至多 $C/\epsilon$。$C_q,C_p$ 分别把位置、转动输入送到动量偶、奇空间，$E$ 只从位置侧来。二次型有以下一致界
$$
 \|C_q\|\le\sqrt2,\quad \|C_p\|\le C/\epsilon,\quad
 \|E^*y\|\le\|\partial_F y\|,\quad
 \|S\|\le C(1+\epsilon^{-1}),\qquad \|M\|\le C(1+\epsilon^{-2}).
                                                                    \tag{2834}
$$
位置侧使用 R110 的真实 Hessian 估计：$H_0 W_q u=-u+(pp^\top-I):\nabla^2 A_q^{-1}u$，第二项范数至多 $\sqrt2\|u\|$。多投影一次只会减小其范数。对转动侧，用 $TF_p$ 的次数至多四以及 R20 固定次数算子界。面动量耗散消去 $W_p$；$\partial_F W_q$ 范数至多一，且 $R$ 保持测试 $y\in\mathcal R$。$S$ 的两侧同奇偶保守对角为零，转动侧耗散为零。两组像之间的交叉至多 $\|W_p\|\,\|H_0 W_q\|$，反向用反对称；没有假设这个交叉为零。以上操作均限于逐板有限测试空间。R110 的图范数逼近适用于位置本征函数，转动及应力是有限多项式。它们与剩余空间间的双向耦合逐板有界，故 $T_R$ 最大增生，且 $T_R^*=\Theta T_R\Theta$。

$b=Rb$。对实物理宽 $z>0$，记 $x=(T+z)^{-1}b$，$y=Rx$。写 $x=f+Wa+y$，第一行给 $a=zf$，第二行左乘 $W^*$ 给 $D_z f=(C^*-E^*)y$。第三行于是精确为
$$
 D_z=I+zS+z^2M,\qquad
 [\,T_R+zI+z(C+E)D_z^{-1}(C^*-E^*)\,]y=b .
                                                                    \tag{2835}
$$
$D_z$ 的实部至少为一。这个消去包含经过两组空间的任意多次进出，保留真实高阶补。把当前的 $C_p$ 与旧的位置校正直接相加却忽略 $S$ 中的交叉，不能给出 (2835)。

令 $M_*=I+CC^*$。对 $z\le c\epsilon$ 且 $z\le c$，
$$
 |\langle b,(T+z)^{-1}b\rangle-
        \langle b,(T_R+zM_*)^{-1}b\rangle|
       \le C(\sqrt z+z/\epsilon),                                   \tag{2836}
$$
其中 $c$ 取足够小、耦合取小。用能量范数 $\|v\|_{z,*}^2=\|\partial_F v\|^2+z\|v\|^2+z\|C^*v\|^2$ 检验两算子差。由 (2834)，$\|D_z^{-1}-I\|\le C(z/\epsilon+z^2/\epsilon^2)$；交叉 $z\,\|E^*v\|\|C^*w\|$ 的相对费用至多 $\sqrt z$。故整个形式差不超过所示小量乘两能量范数，实部吸收后原方程和冻结方程的解与伴随解均有一致能量界，由 $\langle b,v\rangle=\langle h,\partial_F v\rangle$。两解之差在同一能量范数中亦为 $O(\sqrt z+z/\epsilon)$。这个证明容许 $C_p$ 的普通算子范数增长。

## 4. 逐板先取直流时，仅近等频转动需要保留额外的正项

用 R99 的 $\delta$ 取 $z_*=\delta/n$。正宽端为已识别的穿板读数，事实上
$$
 \|x_{z_*}\|\le C_\ell\sqrt n,\qquad
 \left|1/2-\langle b,x_{z_*}\rangle-g_p\right|\le C_\ell\delta,
 \qquad \|C^*(T_R+z_*M_*)^{-1}b\|\le C_\ell\sqrt n .
                                                                     \tag{2837}
$$
前两式用 $x_{z_*}=\sqrt n(K+\delta)^{-1}B$ 及 [R99 (2461)](ROUND99_DELAYED_HEAT.md)。把 $B=Kp-w$ 在源槽、用 $\Theta$ 在测试槽分别代入，余力二次项至多 $\|w\|^2/\delta$，其余为 $O(\delta)$，亦见 [R113 (2746)–(2747)](ROUND113_SLOW_GENERATOR.md)。第三式对实际 $y=Rx_{z_*}$ 先用 (2835)：$\|C^*y\|\le\|D_{z_*}\|\|f\|+\|E^*y\|$，$\|f\|\le\|x_{z_*}\|$，$\|D_{z_*}\|=O(1)$ 且 (2836) 的能量估计给 $\|E^*y\|\le C$。换成冻结解的代价至多 $C(1+\sqrt{z_*}/\epsilon)$，由两解差的能量界。$\epsilon^2 n\to\ell$ 保证这也是一致有界的。这里对 $C^*$ 作用后的解用原有限时间试探，比单用 $\|C_p\|\le C/\epsilon$ 更强。

在 $F_p$ 的真实范数中以 $V_p^*V_p$ 的平方根作谱投影，$L_\kappa$ 保留其奇异值至多 $\kappa$ 的方向，$0<\kappa<1$。写 $C_s=C_p L_\kappa$、$C_f=(C_q,\,C_p(1-L_\kappa))$。由于 $W=V(V^*V)^{-1}$，在快的转动上范数至多 $1/\kappa$，故 $\|C_f\|\le C/\kappa$，$M_*=I+C_s C_s^*+C_f C_f^*$。选 $\kappa=\delta^{1/4}$，记
$$
 m_0(z)=\langle b,(T_R+z)^{-1}b\rangle,\qquad
 m_s(z)=\langle b,[T_R+z(I+C_s C_s^*)]^{-1}b\rangle .
$$
对原模型的直流差得到
$$
 G_n^{\rm dc}-g_p=m_s(z_*)-m_0(0+)+O_\ell(\delta^{1/4}).           \tag{2838}
$$
在 $z_*$ 用实正宽预解恒等式比较是否保留 $C_fC_f^*$。冻结解的伴随为该解的动量反演，$\|C_f^*y^*\|\le C_\ell\sqrt n$ 来自 (2837) 和两输出的固定奇偶；另一条解 $\|y'\|\le C/\sqrt{z_*}$ 来自面源能量。差至多 $C_\ell\sqrt{nz_*}/\kappa$。加上 (2836) 的 $O(\sqrt{z_*}+z_*/\epsilon)$ 及 (2837)，得到 (2838) 的早端。特别，所有位置侧产生的额外质量以及较快转动的额外质量均可在该端删掉。$T_R$ 本身仍保留经其余真实状态的传播。

零端在每块固定板单独处理。令 $x_0=T^{-1}b$ 为原固定板热源解。因 $b\perp\mathcal F$，第一行仍给 $a=0$，故 $y_0=Rx_0$ 满足 $T_R y_0=b$，且 $\langle b,y_0\rangle=\langle b,x_0\rangle$。给任何上述固定板有界正质量 $M'\ge I$，解 $y_z'=(T_R+zM')^{-1}b=y_0-z(T_R+zM')^{-1}M'y_0$ 在该板有界，伴随方程对 $\Theta y_0$ 亦然。用 $T_R^*\Theta y_0=b$ 检验可得标量 $\langle b,y_z'\rangle\to\langle b,y_0\rangle$。该论证不要求 $\|y_0\|$ 随尺寸一致有界，也没有从单个固定正宽直接取跨尺寸零极限。

剩下的额外质量实际占多少方向，可以直接计数。$N=n+1,\ D=M^2$，设 $h_0=C(\kappa+\epsilon)\le1/2$（充分大板）。有
$$
 \operatorname{rank} C_s\le\dim{\rm ran}\,L_\kappa
 \le C D\,[\,N+N^2h_0(1+|\log h_0|)\,].                           \tag{2839}
$$
由 (2830)，小奇异空间内每个 $\Omega$ 均有 $\|[\Omega,K_0]\|_{\rm HS}\le C(\kappa+\epsilon)\|\Omega\|_{\rm HS}$；用 $\|\bar H-K_0\|_{\rm op}\le C\epsilon$ 即可。更具体地，在裸刚度本征基中，落在频差（以刚度本征值计）大于 $\rho$ 的矩阵元，其平方和至多 $C(\kappa+\epsilon)^2\|\Omega\|_{\rm HS}^2/\rho^2$。这里的“近等频”指这一集中界，并不声称每个远频系数严格为零。故投到裸刚度差不超过 $h_0$ 的本征指标对上是单射（按常数扩大窗口）。横移不变使矩阵对横模分块，各横模的刚度只差一个常数。法向自由链本征值为常数加 $4\sin^2(\pi j/(2N))$，$0\le j<N$。两不同本征值的差至少 $c|j-l|\min(j+l,2N-j-l)/N^2$。固定间距 $a=|j-l|\ge1$，至多 $C\min(N,1+h_0N^2/a)$ 个可选对，且 $a\le C N\sqrt{h_0}$；按 $a\lessgtr h_0N$ 求和得 (2839)。对角或可能的实横模重数以 $CDN$ 和固定常数支付。对称性和内点支撑只能再缩小维数。这个秩界专指新增转动质量；原剩余生成元没有被压成该秩。未处理的靠面矩阵元仍在剩余空间内，排除端部四层至多减少每个横模 $O(N)$ 个独立斜矩阵方向。

还能确定这个校正对真正电导差的符号。令 $R_0(z)=(T_R+z)^{-1}$，置 $v=C_s^*R_0(z)b$，$S_s=C_s^*R_0(z)C_s$。对于任意 $z>0$，
$$
 G_n^{\rm dc}-g_p=
    m_0(z_*)-m_0(0+)+
    \left.z\,\langle v,(I+z S_s)^{-1}v\rangle\right|_{z=z_*}
    +O_\ell(\delta^{1/4}),\qquad S_s=S_s^*\ge0 .                   \tag{2840}
$$
因为 $C_s$ 的输出全为动量奇，$R_0^*=\Theta R_0\Theta$ 给 $S_s=S_s^*$；增生给其非负。偶面热反向读出的是 $C_s^*R_0^* b=-v$。对增加 $z C_s C_s^*$ 作有限秩预解恒等式，两处负号相消，恰得 $m_s(z)-m_0(z)=z\langle v,(I+zS_s)^{-1}v\rangle\ge0$。因此比预测值低的真正电导偏差若能保持，就必须已在裸剩余方程的宽度差中出现；这些近等频转动的单列校正不能产生负偏差。上式既未令该正项趋零，也没有假定剩余宽度差非负。

## 5. 数值检查及未闭合项

[最高系数与法向计数](../scripts/check_fourth_leakage.py)及[输出](../scripts/round119_fourth_leakage.json)在 2、3、4、8、12 个格点枚举所有四次单项式，逐项还原非零六次列及唯一的碰撞列对；小维数另作稠密对角化。12 点的核维数为 1431，其中 66 维来自斜矩阵。以法向 $n=8,16,24,40$ 的内点斜矩阵再计算裸弹簧交换子的奇异值，与全部近频对数比较；后者是上界。此项只检验格点代数和裸矩阵计数。

[真实四次块和越界力](../scripts/check_quartic_slow_leakage.py)及[输出](../scripts/round119_quartic_slow_leakage.json)用原一列 Gibbs 板的二、四次完整热空间构造 $J_4$，先从 $Tf$ 中减去真实低阶投影，再测六次范数。$n=3,\epsilon=.35$ 有 160 个真实四次方向，16 个纯位置、4 个斜方向、140 个有六次输出；预测的核在三块板中的六次 Gram 残差至多 $1.6\,10^{-15}$。在该板，将 (2828) 右端换成两项平方和的平方根、把谱阈值项换成实际低块像的物理范数，对所有低块向量的最优有限维常数为 1.17。没有据此估计尺寸极限。

[真实转动与联合消元](../scripts/check_force_rotations.py)及[输出](../scripts/round119_force_rotations.json)在 $n=6,7$ 的单列板用原位置转移求积和精确高斯动量矩，构造含两组测试及其一次像、转动应力的再次像和原键读数的有限 Galerkin 矩阵。位置测试用两个显式多项式来核对一般分块代数；解析上一致的 Hessian 界用 R110 的位置本征函数。$n=7$ 时两种测试像之间的交叉矩阵范数为 1.12，面交叉亦非零。三个实频宽上完整解与 (2835)、未删转动质量的正校正与 (2840) 的有限秩代数均吻合，三个配置最大检查误差低于 $3\,10^{-10}$。该测试采用有限多项式投影，未计算整板真实 DC。

[原三维轨道](../scripts/check_rotation_trajectories.py)及[输出](../scripts/round119_rotation_trajectories.json)使用 $(n,M)=(5,3),(6,3),(7,4)$，每个尺寸 384 个独立真实 Gibbs 起点。选内部键的平移及镜像组合使 $\|\Omega\|_{\rm HS}=1$。原轨道上因 $f_\Omega,g_\Omega$ 都无面动量，逐路径有 $\int_0^t(1-s/t)Tg_\Omega(X_s)ds=g_\Omega(X_0)+(f_\Omega(X_t)-f_\Omega(X_0))/t$。在 $t=n$ 将步长从 $1/16$ 减至 $1/32$，三块板的路径恒等式均方根误差从 $0.0265$–$0.0291$ 降至 $0.00662$–$0.00727$。初始截面接触值的三个测量均在解析值的两个标准误内。输出亦保留普通六次最高单项式的测量，这一列没有单独作真实正交投影。轨道核对同一真实力的符号和守恒，未测出稳态极限。

**当前关口。** (2840) 从原电导差中去掉了两组明确的真实状态，额外转动质量只需保留近等频的部分，并有确定正号。要判断整体差是否消失，仍须控制 $m_0(z_*)-m_0(0+)$ 及近等频正项的合计。下一步直接在剩余方程中以原面热和两个分离截面的键流测量 $v$，利用 (2832) 的静态接触值约束近频放大，保留其它四、六及更高阶传播。未独立复核完整依赖，未运行 Lean 或 CI。
