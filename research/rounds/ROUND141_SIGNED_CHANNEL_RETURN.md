# R141　真实板的跨模热交换，以及相同刚度的返回能否影响直流

仍取 [R140](ROUND140_TRANSVERSE_HEAT_TRANSFER.md) 的原三维板、原 Gibbs、两整面单位 Langevin 浴，$N=n+1,\ D=M^2,\ M\asymp n,\ n\epsilon^2\to\ell>0$。浴热向板内为正并除以 $M$。先取温差导数与逐板直流，再作板列极限。下文先给全耦合的带号估计，再在同一原板的 Hartree 点计算直流散射系数。两者的量词不同。

## 1. 两组横模之间，真实热交换有严格的符号和下界

对实横 Fourier 权 $m$ 记 $P=P_m$，各法向层用同一乘子，$\bar m=\operatorname{tr}_{\perp}P/D$，$\operatorname{var}_D m=D^{-1}\operatorname{tr}_{\perp}(P-\bar m I)^2$。记 $U_m=Q_{L,m}+Q_{R,m}$。$K_0$ 为原裸刚度，张量乘法 $q^{\circ j}$ 是物理坐标逐点作幂。将每个势能四元组的能量平均分到其四条腿，具体取
$$
 E_m=\frac{p^TPp+q^TPK_0q}{2M}+
          \frac{\epsilon}{4M}(q^{\circ3})^TPq,\qquad
 J_m=\frac{3\epsilon}{4M}\big[(q^{\circ3})^TPp-
                          (q^{\circ2}\circ p)^TPq\big],
 \qquad U_m=\Delta E_m+\int_0^t J_m(X_s)\,ds .                     \tag{3111}
$$
取 $H=-\mathcal A$ 为负 Hamilton 生成元，$T=-L=H+\partial^*\partial$，$\partial$ 只读两面动量梯度。则 $HE_m=J_m$，$\partial E_m=(Pp)_F/M=h$，Itô 公式给末式。$J_1=0$，而一般 $m$ 的能量不守恒。写 $W_t(J)=\|\int_0^t J(X_s)ds\|^2/(2t)$。存在与 $n,M,\epsilon$ 无关的 $c>0$，对 $0<\epsilon\le1$ 有
$$
 W_t(J_m)\ \ge\ \frac{c\epsilon^2}{1+1/t}\operatorname{var}_D m
 \quad(t>0),\qquad
 c\epsilon^2\operatorname{var}_D m
 \ \le W_\infty(J_m)=\lim_{t\to\infty}\frac{\mathbb E U_m^2}{2t}
 \ \le 2\operatorname{var}_D m .                                    \tag{3112}
$$
特别地，令 $m=1_E$，$p_E=\operatorname{rank}P_E/D$，$E^c$ 是全部其余模。能量守恒 $U_E+U_{E^c}=\Delta H_{\rm tot}/M$ 给
$$
 -\lim_{t\to\infty}\frac{\mathbb E U_E U_{E^c}}{2t}
   =W_\infty(J_{1_E})\ge c\epsilon^2 p_E(1-p_E).                    \tag{3113}
$$
左边同时包括同面和异面两种传递。两组标签不交，各项的两点跨组配对均为零。对同面读数，直接浴鞅接触的迹 $\operatorname{tr}P_EP_{E^c}$ 也为零。因此 (3113) 给真实连通四点传递的一个有符号下界。[R140 (3107)](ROUND140_TRANSVERSE_HEAT_TRANSFER.md) 单独控制的是同轨道的非连通部分。单独的异面项不能由 (3113) 定号。

**证明。** 在一个真实浴面写 $W=P/M$，令 $W^o$ 去掉物理格点对角。设 $F=\nabla_q V$，$d_k^*=-\partial_{q_k}+F_k$，取下面的反对称矩阵场、面行及奇动量测试。所有 $j,k$ 在左浴面，$i$ 在全板：
$$
 S_{kj}=W^o_{kj}(q_k^2-q_j^2),\quad r_j=\sum_k d_k^*S_{kj},\qquad
 l=\sum_j p_jr_j,\quad u_j=-\sum_i p_i\partial_{q_i} r_j .
 \tag{3114}
$$
面外的行置零。$d_j^*,d_k^*$ 对易，故 $\sum_jd_j^*r_j=0$，直接微分给 $Hl=\partial^*u$。按真实 Gibbs 分部：
$$
 \langle J_m,l\rangle=-\langle h,u\rangle
 =\sum_{i,j,k}W_{ji}\,\mu[(\partial_{q_k}F_i)S_{kj}]
 =\frac{3\epsilon}{2}\sum_{j,k}(W^o_{kj})^2\,\mu[(q_k^2-q_j^2)^2].
 \tag{3115}
$$
这里与 $W$ 配对的 $i$ 只在所选面。裸 Hessian 的同面块与横卷积 $W$ 交换，其乘积对称，配 $S$ 完全消去；现场 Hessian 给最后一项。对 $k\ne j$，最后的矩在统一正数以上。确实将两点以外位置固定，两个外部线性场由有界个近邻位置相加，其二阶矩一致有界。两个场同时处在固定有界集的平衡概率至少一半。在这个事件内，两点条件势的二次型一致强凸、系数有界，四次系数在 $[0,1]$；在 $q_j\in[-1/4,1/4],\ q_k\in[1,5/4]$ 上条件密度有统一正下界。上界用单点四阶矩即可。又 $\sum(W^o_{kj})^2=\operatorname{var}_D m$。

为计测试费用，$\sum\|S_{kj}\|^2\le C\sum (W^o_{kj})^2$。[R129 (2958)](ROUND129_SIXTH_DC_RETURN.md) 的有限阶实际多项式散度界先对每列给 $\sum\|r_j\|^2$，再用同式的全梯度界给 $\sum_{ij}\|\partial_{q_i}r_j\|^2$。从而 $\|l\|^2+\|\partial l-u\|^2\le C\operatorname{var}_D m$，没有为远隔的两只面动量另付面积。令 $f_s=\int_0^sP_v J_m\,dv$，则 $\dot f_s+Tf_s=J_m$。按其强迫能量等式，
$$
 W_t(J_m)=\frac{\|f_t\|^2}{2t}+\frac1t\int_0^t\|\partial f_s\|^2ds,
 \quad
 |\langle J_m,l\rangle|^2\le W_t(J_m)
             \big(\|\partial l-u\|^2+2\|l\|^2/t\big).               \tag{3116}
$$
后式将方程与 $l$ 配对后积分，使用 $T^*l=\partial^*(\partial l-u)$。结合 (3115) 得有限时下界。逐板极限用 [R31 (309)](ROUND31_LOW_FREQUENCY.md)；(3111) 的储能在固定板范数有限。取 $m-\bar m$ 不改变 $J_m$，正反浴鞅界给 $\mathbb E U_{m-\bar m}^2/(2t)\le2\operatorname{var}_D m$，得到上界。

此测试也能排除两面任意横温谱中的虚假零电导。令 $\Phi_\infty(m_L,m_R)$ 是 $Q_{L,m_L}+Q_{R,m_R}$ 的逐板方差除以 $2t$，$s^2=\operatorname{var}_D m_L+\operatorname{var}_D m_R$，$\Delta=\bar m_L-\bar m_R$。用两面各自的 (3114) 并相加，$x=T^{-1}\partial^*h$，由浴热方差式 $\Phi_\infty=\|h-\partial x\|^2$。因 $Hx=\partial^*(h-\partial x)$，有 $\langle h,u\rangle=\langle h-\partial x,u-\partial l\rangle$，故 $\sqrt{\Phi_\infty}\ge c\epsilon s$。共同恒温扰动只给储能。三角不等式和浴鞅上界另给 $|\Delta|\sqrt{G_n}\le\sqrt{\Phi_\infty}+s$。于是
$$
 \Phi_\infty(m_L,m_R)\ge c'\epsilon^2(s^2+G_n\Delta^2).
 \tag{3117}
$$
实际 $G_n>0$ 见 [R26 (247)](ROUND26_FINITE_DC.md)。因此只剩两张面同时加同一个常数的零方向。(3117) 对给定两面平均温差的小耗散方向有约束；它本身未给 $G_n$ 跨尺寸的正下界。

## 2. 有多少不同横波数具有完全一样的法向刚度

记 $\mathfrak m(k)=5-2\cos k_2-2\cos k_3$，$k_i\in(2\pi/M)\mathbb Z$。这一步需要平均真正的重数。群的最大重数在偶数宽板上能到 $2M-2$，不能把每一组都按它计。记 $s(k)=\cos k_2+\cos k_3$，有
$$
 \sup_{s\ne0}\#\{k:s(k)=s\}\le16\gcd(M,210),\qquad
 \sum_s\#\{k:s(k)=s\}^2\le C D.                                     \tag{3118}
$$
短单位根关系所用的代数事实参见 [H. B. Mann, *On linear relations between roots of unity* (1965)](https://doi.org/10.1112/S0025579300005210)。给出在这里需要的证明。把长度 $j\le8$ 的非空极小有理零关系除以其中一个单位根，取所有比的阶的最小公倍数 $d$。若 $p^a\Vert d,\ a\ge2$，按各项中原始 $p^a$ 次根的指数模 $p$ 分组。由圆分域次数公式，$\mathbb Q(\zeta_d)$ 对 $\mathbb Q(\zeta_{d/p})$ 的次数为 $p$，前 $p$ 个幂线性无关。各组独立为零，极小性迫使只有一个非空组，这与某个比含满 $p^a$ 阶矛盾。若 $a=1$，同样分组后唯一可能的非零系数关系是 $1+x+\cdots+x^{p-1}$ 的倍数，因为域次数是 $p-1$。若有空组，所有组系数都为零，同样矛盾。故 $p\le j$。于是每个比的阶整除 $2\cdot3\cdot5\cdot7=210$。

固定输入 $(x,y)$。等式 $\cos x+\cos y=\cos u+\cos v\ne0$ 展成八项带正负号的单位根关系，按最小零子和分拆，重数照留。至少一块同时接触两侧，否则左四项也会自成零和。这样某个输出角 $\pm u$ 或 $\pm v$，相对某个 $\pm x,\pm y$ 只差 $\mu_M\cap\mu_{210}$ 的元素。先选哪条输出腿、其取向和所碰的输入角（对称的四个输入角已吸收输出的正负），另一角由余下余弦值至多两解。这给 (3118) 首式。$s=0$ 只可能 $v=\pi\pm u$，奇数 $M$ 无解，偶数 $M$ 有 $2M-2$ 个解。其平方单独支付，得第二式。这个计数只针对精确相等的刚度，不覆盖随 $n$ 缩窄的近等刚度窗。

## 3. 原参数的四次力在穿板窗中可删去整类同刚度碰撞

在 [R139 (3085)–(3086)](ROUND139_NONLINEAR_SCATTERING.md) 的总位置源 $u_e$ 上保留任两条横动量具有相同 $\mathfrak m$ 的四元组，记其真实纯四次投影为 $v$。这包含不同波数之间的碰撞。对全部动量守恒的有序四元组，指定两腿相等刚度共有 $O(D)$ 种所选有序对，再自由选一腿，末腿由守恒决定。对六对取并集，总计 $O(D^2)$ 个，完整四元组为 $D^3$。

这次标记在固定一条特殊旁观腿时的占比可能达到 $C/M$。说明为何仍能用 $C/D$ 的**平均**占比。无论用真实匹配协方差的谐二次试探，还是同浴 Hartree 二次试探，[R136 (3054)](ROUND136_ZERO_AGE.md) 给每一个旁观波数的系数块算子范数 $\le C/M$，故其 HS 范数平方 $\le CN/D$。R138 (3075)–(3077) 的起始系数、三线协方差及 R139 (3095) 的两线同点读数，在固定有序四元组上先独立估计；每项的平方费用均含 $\epsilon^2 D^{-2}$ 乘该块 HS 平方。两线读数时先只限法向层相同，横坐标仍独立，在求各有序块平方和后再限到同横点。总静态平方费用 $\le C\epsilon^2D^{-2}(N/D)D^2\le C_\ell/D$。原时间幂和同点限制保持不变。对称化及真实同最高项的正交还原费用见 [R138 (3075)](ROUND138_COLLISION_HEAT.md)。后续六次出生不再限制任何新腿。

所以 [R139 (3096)–(3097)](ROUND139_NONLINEAR_SCATTERING.md) 对这个更大的 $v$ 仍给 $\alpha=C_\ell/M$。在原模型参数有
$$
 \frac{\|\int_0^t v(X_s)ds\|}{\sqrt{2t}}\le
 \frac{C_{\ell,c}}M\left(\epsilon^{-2/5}
      +\epsilon^{-1}/\sqrt t+\sqrt t\,\epsilon^{1/5}\right),\quad t\ge cn.
 \tag{3119}
$$
在 $t\asymp n$，对含奇端点的原平方，扣去 $v$ 改变带号热读数至多 $O_\ell(n^{-3/5})$，自配对为 $O_\ell(n^{-6/5})$。从 $cn$ 到 $t=o(M^2\epsilon^{-2/5})=o(n^{11/5})$ 费用都趋零。在逐板直流，可按 (3096) 用真实二至八次残差 $r''$ 替代 $v$，$\|r''\|\le C_\ell\epsilon^{1/5}/M$，平方根热量的替换费用 $O_\ell(\epsilon^{-2/5}/M)$。无穷等待下没有删去 $r''$。这里处理的是原净热平方中四次输入的两端与全部交叉，没有在中央动力学中永久禁止同刚度碰撞。

## 4. 真实端面使 Hartree 谱可以一直分到最窄轴向带边

本节只算同浴 Hartree 参照。沿用 [R4 (28)](ROUND4_REFLECTED_PROPAGATION.md) 的同尺寸环面背景 $\bar c$ 及每横模自由轴向刚度 $K_k=d_k I+L_{\rm free}+V$。写 $b_j=\min(j,n-j)$。有一个比 $|V_j|\le C\epsilon e^{-\kappa b_j}$ 更有用的单侧界，
$$
 (V_j)^-\le C\epsilon^2e^{-\kappa' b_j}.                             \tag{3120}
$$
把全板 Hartree 平移先固定在 $3\epsilon\bar c$，令无端间弹簧的自由板对角协方差为 $c_j^\flat$。恢复两端间弹簧是加上正半定刚度，故 $c_j^\flat\ge\bar c$。从此自由板到实际自洽自由板的逆之差是两个正定逆夹 $V$。两侧逆的核各在图距离指数衰减（R4 (28) 的正钉扎界），故 $|c_j-c_j^\flat|\le C\epsilon e^{-\kappa'b_j}$。再乘 $3\epsilon$ 得 (3120)。

令 $B_a$ 为 $K_k$ 落在 $[d_k+2a^2,d_k+4-2a^2]$ 外的空间投影，$G_a=I-B_a$。将 [R138 (3080)–(3081)](ROUND138_COLLISION_HEAT.md) 的截止从 $N^{-1/2}$ 延伸到 $N^{-1}$。对 $N^{-1}\le a\le1/2$ 有
$$
 \sup_j (B_a)_{jj}\le C_\ell a,\qquad \operatorname{rank}B_a\le C_\ell Na,
 \qquad \sup_\omega\|G_a\mathsf S_k(\omega)G_a\|_{\rm op}
                           \le C_\ell N/a^2 .                         \tag{3121}
$$
$\mathsf S_k$ 是真实两面线性浴的平衡相空间谱密度，$G_a$ 对位置、动量都用。下带边单位向量 $z$ 满足 $\|\nabla z\|^2\le 2a^2+C\epsilon^2\|z\|_\infty^2$；由链上差分 $\|z\|_\infty^2\le N^{-1}+2\|\nabla z\|$ 得 $C(a+\epsilon^2+N^{-1})\le C_\ell a$。上边将符号隔点翻转，$4I-L_{\rm free}$ 化成 $L_{\rm free}+2\Gamma$，$\Gamma$ 取两端。由 $|z_j|\le|z_{\rm near\ end}|+\sqrt{b_j}\|\nabla z\|$，指数局部的上边势满足 $|\langle z,Vz\rangle|\le C\epsilon(\|\Gamma z\|^2+\|\nabla z\|^2)$，可吸收。再用同一差分给 $C(a+N^{-1})$。取对角及迹得前两界。

对单位面力 $f$，$y=(K_k-\omega^2+i\omega\Gamma)^{-1}\Gamma f$，有 $|\omega|\|\Gamma y\|\le1$。在 $d_k+a^2\le\omega^2\le d_k+4-a^2$，沿最近面解二阶递推，R138 (3081) 的证明给 $|y_j|\le C/a$，这一步只需真实层势加权一阶矩 $O(\epsilon)$，没有 $a\ge N^{-1/2}$ 的要求。在较低频时，对 $G_a$ 按离下边的距离 $\lambda-d_k\asymp b^2$ 作二进壳，$b\ge a$；离该边固定距离的剩余部分只付常数。壳投影作用于两端输入的算子范数平方 $\le C_\ell b$，由刚证的下带边对角界（有两个面）。壳内 $\lambda-\omega^2$ 的模 $\ge c b^2$。由 $(K_k-\omega^2)G_a y=G_a\Gamma(f-i\omega y)$ 和谱壳正交得 $\|G_a y\|^2\le C_\ell\sum_{b\ge a}b^{-3}\le C_\ell a^{-3}$。高边旁同证，大频率直接由正定实部得 $\|y\|\le C/\omega^2$。因 $a^{-3}\le N/a^2$，两类频段均满足相空间输出界。

在 [R138 (3083)–(3084)](ROUND138_COLLISION_HEAT.md) 的四线谱证明中令 $\rho$ 为标记四元组的**总**占比，每旁观块满足上述 $CN/D$ 的 HS 平方界及 $C/M$ 的算子界。四腿都落在 $B_a$ 时平方费用仍是 $C_\ell\rho a^3$，因为末槽每块的坏部 HS 平方 $\le C_\ell Na/D$。每个壳至少一条好线给 $C_\ell N\rho a$ 的谱密度，平方根在二进尺度上可求和。最内壳 $a\asymp1/N$ 的四坏腿由 R106 (2625) 的 $O(N^3)$ 时间积分支付，至多 $C_\ell\rho$。四次输入 $g$ 已含 $\epsilon$，可同时含位置、动量旁观腿。于是
$$
 \|d\nu_g/d\omega\|_\infty\le C_\ell N\rho,\qquad
 |\langle\Theta g,T_{H,4}^{-1}g\rangle_H|
                       \le C_\ell N\rho\log(2N).                       \tag{3122}
$$
单边积分的对数用 R138 (3084) 后的有限时间 Fourier 核与谐指数尾。对两个输入交叉以谱 Cauchy–Schwarz 改用各自平方费用的几何平均。对 R139 (3098) 的六线出生，$\beta=C\epsilon\|y_H\|$，六坏腿平方费用为 $C_\ell\beta^2a^2$。每壳谱密度 $\le C_\ell N\beta^2$，平方根求和后为 $C_\ell N\log^2(2N)\beta^2$，最内壳仅 $O_\ell(N\beta^2)$。这是同一出生的全频界；中央演化此处为谐板。

## 5. 整块板先取直流，哪些不同的出、入横模还贡献首项

取 [R136 (3060)–(3061)](ROUND136_ZERO_AGE.md) 的 $h=\lambda\epsilon$ 插值，$\chi=q^{\circ3}-3\operatorname{diag}(c)q$，$\lambda=1$ 为真实原板。对两权以协方差除以 $2t$ 定义 $\Gamma_t(m,l)$（净热 $Q_m,Q_l$）、$\Psi_t(m,l)$（共同加权热 $U_m,U_l$）。负的左面 $m$ 与右面 $l$ 的热协方差除以 $2t$ 定为 $S_t(m,l)$。镜像精确给 $S_t=\Gamma_t-\Psi_t/4$。只有一端取 $1$ 时，共同热在直流自动消失。令 $g_m=\epsilon w_m$ 为 (3060) 的谐 Wick 纯四次源，$P_m$ 加在旁观腿；另令 $z_m=\epsilon\chi^TP_m p/M$。用 $[\,\lambda^2\,]$ 表示零点右侧的二阶系数（无二倍因子）。有
$$
 [\lambda^2]\Gamma_\infty(m,l)
 =\epsilon^2 D_K\Gamma_H(m,l)[-6C_H^{\circ3}]
       -\langle\Theta g_m,T_{H,4}^{-1}g_l\rangle_H,\qquad
 [\lambda^2]\Psi_\infty(m,l)=\langle z_m,T_{H,4}^{-1}z_l\rangle_H.
 \tag{3123}
$$
首式以 (3054) 的面源线性替换及极化重复 (3061)，反演使右侧项对 $m,l$ 对称。次式直接对 $E_m^H=(p^TP_m p+q^TP_m K_H q)/(2M)$ 用真实插值动力学，得 $U_m=\Delta E_m^H+\lambda\int z_m$；每板先取直流。$z_m$ 动量奇，自洽减项使其在谐点纯四次。按 (3061) 的固定板 Poisson 残差证明将其 $h$ 扰动配对换至 $h=0$，误差 $O_n(h)$；[R31 (309)](ROUND31_LOW_FREQUENCY.md) 对中心化源不要求法向镜像奇。$z_1$ 是纯位置势的时间导数，因此第二个矩阵的常向量在核内，与 (3111) 一致。R127 (2938) 给有限穿板窗的一阶项；逐板直流的该一阶项为零。(3123) 没有把随尺寸变化的 Taylor 余项当成 $\lambda=1$ 的误差。

令 $\kappa,\lambda'$ 是不同的实横 Fourier 轨道，$e_\kappa=1_\kappa$。谐刚度导数横向平移不变，故 (3123) 的静态项在这两个槽精确为零。其余交叉只可能来自同时含两个轨道的横模多重集。$g_\kappa,z_\kappa$ 的旁观腿固定于 $\kappa$，其三出生腿中至少一条属于 $\lambda'$，剩下任取一条后末条由守恒决定。因此每端最多 $CD$ 个有序块，相对全 $D^3$ 的平方费用占比至多 $C/D^2$。两次谱估计均可在有序系数上施加这个限制再对称。由 (3122) 得
$$
 |[\lambda^2] S_\infty(e_\kappa,e_{\lambda'})|
 +|[\lambda^2]\Gamma_\infty(e_\kappa,e_{\lambda'})|
       \le C_\ell N\log(2N)/D^2,\qquad \kappa\ne\lambda' .             \tag{3124}
$$
各轨道实秩至多二。入、出不同且具有同一刚度，按 (3118) 共 $O(D)$ 对，即使每对任取模至多一的符号再求和，也只有 $O_\ell(\log(2n)/n)$ 的费用。任意不同轨道的稀疏图，每行最多 $b$ 对，则其单位权总和费用至多 $C_\ell b\log(2n)/n$。此外，对**全部**四次源标记任两腿同刚度，使用 $\rho\le C/D$ 直接代 (3122)，整类在逐板直流首个散射系数中的费用仍为 $O_\ell(\log(2n)/n)$。中央谐传播保持多重集，标记与补集的交叉严格为零。未标记项以及静态项须保留。

## 6. 计算、误差与仍待检验的极限

- [原板轨道与静态测试](../scripts/check_inter_mode_heat.py)和[原始读数](../scripts/round141_inter_mode_heat.json)用 $(n,M)=(3,2),(4,3)$，$\epsilon=n^{-1/2}$，种子 141032、141043。每板 8192 个原 Gibbs 静态样本，另取 768 个独立初态测两级共噪声 BAOAB，步长 $1/24,1/12$。取 $k_2=0$ 与其补集。$t=6n$ 时原体内交换方差除以 $2t$ 分别为 $0.00150\pm0.00009,\ 0.00179\pm0.00012$，另一读法“两张实际浴热减储能”给 $0.00151,\ 0.00180$。配对步长变化为 $-0.000012,+0.000001$。由静态矩估出的逐板下界分别为 $0.000111,\ 0.000073$。这些数字含采样误差；严格结论为 (3112)，没有用有限时记录估出真实直流值。单独异面切分的标准误较大，不判其符号。
- [原板的同刚度标记脚本](../scripts/check_same_mass_heat_paths.py)、[原力与真实投影的实现](../scripts/check_marked_heat_paths.py)及[留出路径](../scripts/round141_same_mass_heat_paths.json)使用 $n=3, M=4,5$，两次独立拟合各用 4096 个 Gibbs 位置估协方差、另 4096 个估四次投影；256 个独立初态测双步长原轨道。四条腿全属不同刚度的部分通过在物理坐标相乘四种互异刚度分组单独计算。两块板上有同刚度的四元组仍占 83.59%、76.65%。在 $t=n$ 删除后的带号变化（完整减删除）为 $-0.000385\pm0.000360,+0.000211\pm0.000290$，更换拟合改变这两项 $-0.000274,-0.000120$。小板支持分账核对，未分辨交叉的符号，也未检验渐近指数。
- [逐面逐模直流系数](../scripts/check_channel_dc_scattering.py)、[四条线的积分实现](../scripts/check_dc_heat_coefficient.py)和[矩阵结果](../scripts/round141_channel_dc_scattering.json)按整块有限谐板的实际阻尼谱精确积分到无穷，再乘 $\epsilon^2$。五块板均比较分模汇总与一次性计算；其中四块还复得 R136 已保存的标量。$(4,3)$ 的异面全矩阵合计 $-0.000350707$，其中不同轨道的合计为 $+0.00167251$，对角项承担相反符号。共同热矩阵非负且行和为零，不能将其直接认作异面热矩阵。
- [轴向带边与圆分计数](../scripts/check_face_band_edges.py)和[四个轴向尺寸、九个横宽的记录](../scripts/round141_face_band_edges.json)用同尺寸环面背景，对低至 $1/N$ 的角宽复算投影与实际谱密度；频率采样不证明连续谱上界。横动量等刚度用整数圆分多项式余类精确区分。$M=120$ 时零余弦和一组有 238 个标签，其它任何组至多 24 个，全部相等刚度有序对共 176902 个。

四份本轮计算复跑所得 JSON 与保存结果逐字节一致。两项沿用的程序在其原默认参数下也复得 R136、R138 的原始 JSON。

**主线变化。** 真实穿板窗里，返回同一法向刚度的整个四次输入（包括不同横波数）都可在 (3119) 所列时长内扣去。在逐板直流的首个散射系数中，这整类也趋零。原参数的跨模热交换有定号下界，但只测对面时须保留同面的分账，且 $n\epsilon^2\to\ell$ 时该下界单独趋零。仍须证明真实对面热从增长穿板窗到逐板直流的带号差平均为零。接下来用可测的同面及异面读数分别检验不同刚度间的传递，保留进入高阶后返回的真实余项。未运行 Lean 或 CI，未独立复核上游全链，未证明三维稳态 Fourier 定律。
