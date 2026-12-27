# R122　从真实零频电阻中分出两项接触成本

沿用 [R121 (2854)–(2866)](ROUND121_SECTION_REMAINDER.md)。$A=QT|_Q$ 是同时去掉内层储能和所有内截面流后的物理生成元，$S_t=e^{-tA}$，$R_z=(A+z)^{-1}$，$\psi=Tu/a$ 为归一通量的真实力。$\mathcal M_f(z)=\langle f,R_z f\rangle$，$\mathcal M_\psi(0+)=1/G_n^{\rm dc}$。工作在单位浴温，横边长 $M$、横截面积 $D=M^2$。以下构造使用原开板、两个面浴及真实 Gibbs 条件矩；计算半空间常数时才取弱耦合极限。

## 1. 两次使用边界守恒，得到两个有界的显式储能

从 (2857) 取 $e=\frac12Q(E_0+E_1-E_{n-1}-E_n)$。$Q$ 比那里的 $R$ 多去掉一个奇通量，所以偶量 $e$ 不变，且
$$
 Ae=A^*e=b,\quad \|\partial_F e\|^2=1/2,\quad
 \langle e,\psi\rangle=-1 .                                        \tag{2867}
$$
最后一式由 $\langle e,Tu/a\rangle=-\langle Te,u/a\rangle$ 和 (2857) 得到。先去掉 $u$ 才同时有两个相同的导数。下面用 $H=T-\partial_F^*\partial_F$ 表示原 Hamilton 作用。

每层 $q_i,p_i$ 为 $D$ 维向量。定义 $l_L=-p_0^\top q_1/M$、$l_R=p_n^\top q_{n-1}/M$，并取
$$
 K_L=\frac{-|q_0|^2+|q_1|^2-2q_0^\top q_1}{4M},\qquad
 K_R=\frac{-|q_{n-1}|^2+|q_n|^2+2q_{n-1}^\top q_n}{4M}.
$$
原端键满足 $J_0=l_L+T K_L,\ J_{n-1}=l_R+T K_R$。令 $v=(E_0-K_L-E_n-K_R)/2$，所有储能均中心化。于是 $D_F v=b,\ Hv=(l_L+l_R)/2$，其中 $D_F=\partial_F^*\partial_F$。$Qv$ 所去的偶分量仅为内层能量，对应 Hamilton 像均在被去掉的流空间。这一次端键代换把速度全部移到浴面。

分别只给定同侧的整面位置，置 $m_L(x)=\mu[q_1\mid q_0=x]$、$m_R(y)=\mu[q_{n-1}\mid q_n=y]$，并定义
$$
 \xi_L=-\frac{q_1-m_L(q_0)}{2M},\qquad
 \xi_R=\frac{q_{n-1}-m_R(q_n)}{2M},\quad
 l=p_0^\top\xi_L+p_n^\top\xi_R,\quad
 s_n=\frac1D\mu|q_1-m_L(q_0)|^2,\quad \|\xi\|^2=s_n/2 .          \tag{2868}
$$
两端相等用镜像。条件密度对 $q_0=x$ 的依赖在去掉纯浴面势后只通过 $\exp(x^\top q_1)$。故 $m_L=\nabla B_L$，其中 $B_L$ 是去掉纯面因子的条件配分函数之对数；右面亦同。令 $f=(B_L(q_0)-B_R(q_n))/(2M)$，则 $-Tf=(p_0^\top m_L-p_n^\top m_R)/(2M)$。$k=Q(v-f)-e$ 给
$$
 D_F k=0,\qquad Ak=l,\quad A^*k=-l,\quad
 \langle k,\psi\rangle=1,\quad D_F l=l,\quad l\in Q .              \tag{2869}
$$
确实 $\langle Q(v-f),Tu\rangle=-\langle l,u\rangle=0$，去掉内层能量的像是流的差，本来就与 $u$ 正交；$l$ 的每个动量位于浴面而 $u$ 没有面动量。$k$ 的无耗散也可直接从两个储能中的面动能恰好抵消看出。

各板有统一常数 $0<c\le s_n\le C$。下界由 $\mu[(q_{1,j}-m_{L,j})F_{1,j}]=1$ 及 $\mu F_{1,j}^2=\mu(\nabla^2U)_{1j,1j}\le C$ 逐点得到，上界用真实二矩。$e,k,l,f^\circ$ 的物理二范数均有界；对 $f$ 用强凸 Poincaré 和 $\mu|m_L|^2\le CD$。面原函数并不需要由轨道稳态拟合。

## 2. 两个静态接触电阻与剩余的正力谱

记 $v_m=H l$、$c_n=2/s_n$、$C_n=2+c_n$。注意 $Hl$ 是偶源且 $\langle Hl,E_i\rangle=-\langle l,HE_i\rangle=0$，故 $v_m$ 已在 $Q$ 中。置
$$
 X=2e+c_n(l-k),\quad w=AX=2b+c_n v_m,\quad \phi=\psi+w .
                                                                    \tag{2870}
$$
这里 $Al=l+Hl$，奇次的 $l$ 通过 $Ak$ 正好消掉。$w$ 和 $\phi$ 均为动量偶。面梯度的两项正交：$\partial_F e=h$ 含面动量，$\partial_F l=\xi$ 仅含位置。因此
$$
 \|X\|\le C,\quad \langle\psi,X\rangle=-C_n,\quad
 \langle w,X\rangle=\|\partial_F X\|^2=C_n,\quad
 \langle\phi,X\rangle=0 .                                         \tag{2871}
$$
将两个系数作为任意实数 $\lambda,\gamma$ 时，消去的成本为 $2(\lambda+\gamma)-\lambda^2/2-\gamma^2s_n/2$，极大点正是 $(2,2/s_n)$。对任意只在同侧面位置上加纯位置原函数的选择，(2868) 也使 $\|\xi\|$ 最小：条件均值是对该面所有可测向量的最优平方预测，并且本身确为梯度。因此这两个优化均在显式函数内取得。未声称已提取所有端面电阻。

$w,\phi$ 的静态范数也对固定厚度一致有界。(2863) 已约束 $\psi$。为估计 $Hl$，将 $\xi$ 延为全板上只占两面的向量。写 $Hl=\nabla_q^*\xi-(pp^\top-I):\nabla_q\xi$。条件强凸给 $\nabla m_L=\operatorname{Cov}(q_1\mid q_0)\le I$，右面同理，所以 $\mu\|\nabla_q\xi\|_{\rm HS}^2\le C$。位置分部给 $\|\nabla_q^*\xi\|^2=\mu[\xi^\top\nabla^2U\,\xi]+\mu\sum_{ij}(\partial_i\xi_j)(\partial_j\xi_i)$，第一项由每点四矩和条件 Jensen 在两面逐点求和后有界，第二项有上述梯度界。居中动量二次项用 Gaussian 等距即可。条件矩光滑；用带紧支的光滑截断在固定板逐次逼近，由强凸尾和上述导数、力的矩界可把分部及 $T,T^*$ 域恒等式延拓到这些函数。

同奇偶互易性和 $R_z w=X-zR_zX$ 给真实正宽恒等式
$$
 \mathcal M_\phi(z)=\mathcal M_\psi(z)-C_n
            -z\langle 2\psi+w,R_z X\rangle,\qquad
 \frac1{G_n^{\rm dc}}=C_n+\mathcal M_\phi(0+)\ \ge\ 2+\frac2{s_n}.
                                                                    \tag{2872}
$$
第二式先在各板取零。$z\|R_z^*\psi\|^2\le\mathcal M_\psi(z)$，且 $\|R_z^* w\|\le2\|X\|$ 由反演给出，所以误差至多 $C[\sqrt{z\mathcal M_\psi(z)}+z]$。更重要的是，令 $z_*=\delta/n$，对**全部** $0<z\le z_*$，
$$
 |\mathcal M_\psi(z)-C_n-\mathcal M_\phi(z)|\le C_\ell\sqrt{z_*},
 \qquad |\langle\phi,R_z w\rangle|\le C_\ell\sqrt{z_*}.
                                                                    \tag{2873}
$$
$z\mathcal M_\psi(z)=\int z^2/(z^2+\omega^2)\,d\nu_\psi$ 随 $z$ 递增，且 (2861) 给 $\mathcal M_\psi(z_*)=O_\ell(1)$。对 $\phi$ 也有 $z\mathcal M_\phi(z)\le C_\ell z_*$，由 (2872) 在早端和同一正谱单调性即可。使用 $\langle\phi,X\rangle=0$ 得第二式。因此即使一串板的真实电阻很大，交叉的上述误差仍受控。新余力 $\phi$ 具有 (2863) 中相同的体内纯位置四次项，只把端部改成 $\psi_{\rm end}+2b+c_n Hl$。$Hl$ 只涉及两面和各自的第一内层。其余端部与体力间的交叉继续保留。

## 3. 接触部分在任意更细谱窗中都保持常密度

以 $\nu_w,\nu_\phi$ 表示 (2864) 的两份偶正测度，$\nu_{\phi,w}$ 表示极化得到的实交叉测度。对 $0<r\le z_*$ 及任一实偶光滑紧支测试 $h_0$，
$$
 \begin{split}
 \frac1r\int h_0(\omega/r)\,d\nu_w
       &=\frac{C_n}{\pi}\int h_0(x)\,dx+O_{h_0}(r),\\
 \left|\frac1r\int h_0(\omega/r)\,d\nu_{\phi,w}\right|
       &\le C_{h_0,\ell}\sqrt{z_*}.
 \end{split}                                                       \tag{2874}
$$
令 $K(s)=(2\pi)^{-1}\int e^{-isx}h_0(x)\,dx$。对偶源 $\alpha=w,\phi$，对称时间相关在正时恰为 $\langle\alpha,S_t w\rangle$。因此左边未取绝对值的交叉测试等于
$$
 2K(0)\langle\alpha,X\rangle+
        2r\int_0^\infty K'(rt)\langle S_t^*\alpha,X\rangle\,dt .
$$
这里用 $w=AX$ 分部。再写 $\alpha=(r+A^*)R_r^*\alpha$，对最后积分分部，将导数移到测试核。余项绝对值至多 $2r\|R_r^*\alpha\|\|X\|(\|K'\|_1+|K'(0)|+\|K''\|_1)$。对 $w$ 用 $2\|X\|$ 界，对 $\phi$ 用 (2873) 后的 $r\mathcal M_\phi(r)$ 界，便得 (2874)。这一步不用余力在所考察频宽上的密度已知。

对半宽 $r$ 记 $d_f(r)=\pi\nu_f([-r,r])/(2r)$，$d_{\phi,w}$ 类同。对任意序列 $0<r_n\le z_*$，有
$$
 \begin{array}{ll}
 d_w(r_n)-C_n\to0, &\\
 d_{\phi,w}(r_n)\to0,\quad d_\psi(r_n)-d_\phi(r_n)-C_n\to0
      &\text{若 }d_\phi(r_n)\text{ 或 }d_\psi(r_n)\text{ 一致有界},\\
 d_\psi(r_n)/d_\phi(r_n)\to1
      &\text{若 }d_\phi(r_n)\to\infty .
 \end{array}                                                       \tag{2875}
$$
第一行用 $\nu_w\ge0$，在区间内外光滑夹逼，$C_n$ 一致有界。区间内宽 $\gamma$ 的缩放端带上，$\nu_w/r_n$ 的上极限至多 $C\gamma$。对交叉测度，在其中任意子集上其全变差至多两正质量之积的平方根，由正谱矩阵的极化得到。故在第二行用内侧光滑逼近，仅付 $O(\sqrt\gamma)$，再取 $\gamma\downarrow0$。若已知的是 $d_\psi$ 有界，则 $\sqrt{d_\phi}\le\sqrt{d_\psi}+\sqrt{d_w}$。若 $d_\phi$ 发散，同一三角式及其反向给最后一行。总谱为 $\nu_\phi+\nu_w-2\nu_{\phi,w}$。这在任意超细尺度上排除了单独由 $w$ 引起的有界偏移或发散；未假设不具正性的交叉谱本身也服从正测度定理。

## 4. 接触常数的三维极限及剩余谱必须达到的大小

给定左面后，内侧指标 $I$ 包含第一内层至右面。$K_I$ 取裸刚度相应主块。条件 Gibbs 分部在去条件平均后给
$$
 \left\|\mu\,\operatorname{Cov}(q_I\mid q_0)-K_I^{-1}\right\|_{\rm op}
       \le C\epsilon .
                                                                    \tag{2876}
$$
精确差为 $-\epsilon K_I^{-1}\mu\,\operatorname{Cov}(q_I^{\circ3},q_I\mid q_0)$。检验确定的两个单位向量，对条件协方差用条件 Poincaré、Cauchy，再平均。线性梯度范数为一，三次项的梯度平方平均至多 $9\sum v_j^2\mu q_j^4\le C$。未用体积增长的总密度作比较。

横模 $k=(k_2,k_3)$ 上写 $a(k)=3+4\sin^2(k_2/2)+4\sin^2(k_3/2)$、$\lambda(k)=2/(a+\sqrt{a^2-4})$。法向的 Dirichlet 侧第一层静态 Green 对角在半无限链等于 $\lambda$，由 $\lambda=1/(a-\lambda)$ 取小根。远端仍是自由端，逐步递推由 $1/(a-1)$ 开始，其与小根的差一致指数下降（$a\ge3$）。横模和再取 Riemann 极限，得
$$
 s_n\to s_*=\int_{\mathbb T^2}\lambda(k)\,dk,\qquad
 C_n\to C_*=2+2/s_*,\qquad
 \liminf_{n}\frac1{G_n^{\rm dc}}\ge C_* .
                                                                    \tag{2877}
$$
积分用归一 Haar 测度，$s_*\simeq0.16347723$，$C_*\simeq14.23412$。对应原模型 $\limsup_n G_n^{\rm dc}\le 1/C_*\simeq0.070254$。这是一条与厚度无关的上界，没有证明微观电导达到它。

同侧条件预测在静态成本上也几乎用尽了两面**共同位置**可给的改善。给定两面后，内层位置生成元的导数核被裸强凸弹簧热核乘 $e^{-t}$ 支配，和 [R121 (2863)](ROUND121_SECTION_REMAINDER.md) 的插值估计相同。远近两内层的条件协方差矩阵的行绝对和及列绝对和都至多 $Ce^{-cn}$，常数不依赖两面给定的值。这亦是 $m_L^{LR}=\mu[q_1\mid q_0,q_n]$ 对 $q_n$ 的导数矩阵。固定 $q_0$，对 $m_L^{LR}$ 用条件 Poincaré 后再平均，得到 $D^{-1}\mu|m_L^{LR}-m_L|^2\le Ce^{-cn}$，右面同理。于是即使准许两面任意位置预测，均方残差至多再减少 $Ce^{-cn}$。没有对此以外的一般动力学试探声称最优。

剩余力并非应当趋零。由 [R27 (255)–(259)](ROUND27_KINETIC_DC.md)，在动力学变分式中取与波数无关的仿射温度，允许两端各有同样大小的温度跃降。碰撞项为零，内部梯度代价为 $K_{3,11}/\ell$ 乘内部温差平方，两端各付 $W$ 乘本端温差平方，其中 $W=\int w$。在三个温差之和为一的条件下取最小，得到
$$
 \frac1{G_\ell}-C_*\ \ge\
 \frac{\ell}{K_{3,11}}+\Delta_{\rm wall},\qquad
 \Delta_{\rm wall}=\frac2W-C_*>0,\qquad
 W=\int_{\mathbb T^2}\frac{2}{a+2+\sqrt{(a+2)^2-16}}\,dk .
                                                                    \tag{2878}
$$
由 (255)，固定横模后 $w=2\sin^2\theta/(a+2-4\cos\theta)$。对法向角积分，用 $\int (b-4\cos\theta)^{-1}d\theta/(2\pi)=1/\sqrt{b^2-16}$，即得 (2878)。该横模积分严格小于 $\lambda/(1+\lambda)$，平方比较只需 $(a+2)^2-16>a^2-4$。再对凹函数 $s/(1+s)$ 用 Jensen，$W<s_* /(1+s_*)$。数值 $\Delta_{\rm wall}\simeq1.53923$。因此从 R121 的有效频宽撤去接触部分后，目标平均密度乘 $\pi$ 仍至少有 $\ell/K_{3,11}+1.5392$（小数向下取整）。(2878) 只用于已识别的动力学值。把它移到真实逐板 DC 还需要第六阶段的接合。

## 5. 条件接触方差的 Hartree 修正及其符号

(2876) 还能在实际耦合下给出精确的二阶余项。令 $c_j=\mu q_j^2$，$\chi_j=q_j^3-3c_jq_j$，$B=K_I+3\epsilon\operatorname{diag}(c_I)$，$\overline C=\mu\operatorname{Cov}(q_I\mid q_0)$。只在同一个真实 Gibbs 系综中做两次条件分部，有
$$
 \overline C=B^{-1}+\epsilon^2 B^{-1}
   \left[\mu\operatorname{Cov}(\chi_I,\chi_I\mid q_0)\right]B^{-1},
 \qquad 0\le\overline C-B^{-1}\le C\epsilon^2 I .                  \tag{2879}
$$
给定 $q_0$ 的内力是 $F_I=Bq_I+\epsilon\chi_I$ 加一个给定的常向量。首先 $\operatorname{Cov}(F_I,q_I\mid q_0)=I$。其次 $\mu\operatorname{Cov}(\chi_I,F_I\mid q_0)=\mu\nabla_I\chi_I=0$，这里必须在对条件期望再平均后才可置零。消去混合协方差即得等式。上界对任何确定的单位测试用条件 Poincaré 再平均，支付的是加权局部四矩。特别，以真实方差确定的 Hartree 条件刚度给 $s_n$ 下界、给接触电阻上界。若改用自洽 Hartree 方差，这个符号不直接沿用：不加条件的同一等式先给 $\|c-\operatorname{diag}(K+3\epsilon\operatorname{diag}c)^{-1}\|_\infty\le C\epsilon^2$，该静态映射对非负输入的 Lipschitz 常数至多 $3\epsilon$，故充分小耦合下自洽条件逆与 $B^{-1}$ 只差 $O(\epsilon^3)$。全部界对板尺寸一致。

在任一固定板再取 $\epsilon\downarrow0$，可写出 (2879) 中二阶系数。令 $G=(K^{-1})_{II}$、$G_D=K_I^{-1}$，$^{\circ3}$ 为逐元立方。则
$$
 \lim_{\epsilon\downarrow0}\epsilon^{-2}(\overline C-B^{-1})
   =6 G_D[\,G^{\circ3}-(G-G_D)^{\circ3}\,]G_D .                    \tag{2880}
$$
取给定同一面位置后条件独立的两份内侧样本，条件协方差平均等于同份两点矩减去跨份两点矩。固定板下，微弱耦合的条件 Gibbs 核在每个给定面位置收敛到条件高斯核；先限制面位置和内部变量在紧集，再用真实边缘一致的高阶矩控制尾部，跨份乘积用 Cauchy 及两份相同的边缘。高斯同份协方差为 $G$、跨份为共同条件均值的协方差 $G-G_D$。两个 Wick 立方间的配对都是相应协方差立方的六倍。这里没有交换取大板与取二阶系数的顺序，也没有用静态系数代替动力学再碰撞。

## 6. 有限计算与当前关口

[有限 Galerkin 检查](../scripts/check_contact_resistance.py)和[冻结结果](../scripts/round122_contact_resistance.json)使用单列 $n=6,\epsilon=.2$ 的 96、128 点真实转移求积，以及 $n=8,\epsilon=.35$。面条件均值取一次与三次的最佳拟合，另用同一求积直接计算真实条件方差。最优拟合与精确条件平均给出的接触电阻相差小于 $8\,10^{-8}$。将所需的储能、速度和力显式收入测试空间，分别核对 (2867)、(2869)、(2871)、(2872) 的零端和三个以上正宽，最大代数误差低于 $2\,10^{-11}$。$n=8$ 时半宽 $10^{-5}$ 的有限矩阵读数（另用 $10^{-9}$ 的 Poisson 平滑）给总电阻 8.53815、接触 8.07965、余量 .45849，剩余与接触的交叉约 $2.7\,10^{-9}$。该矩阵比 R121 的有限例多收入本轮的边界测试，逐板模拟值会变化；R121 的原程序默认输出已逐字节重验。没有把有限矩阵电阻当作原板稳态。

[原三维条件抽样和轨道](../scripts/check_bath_contact_paths.py)及[输出](../scripts/round122_bath_paths.json)在 $(n,M)=(6,3),(8,3),(9,4)$ 各使用 384 条独立原 Gibbs 起点。固定同一近面另独立抽一次未固定位置、或同时固定两面再抽，以两个条件独立值之差的平方的一半无偏估计条件方差。原轨道另用可显式计算的线性面预测，在时间 $n$ 核对未压缩的储能导数，保留两个内截面流；将步长从 $1/16$ 减为 $1/32$ 后，三板的路径均方根误差从 .00386–.00459 降为 .00096–.00115。样本未分辨远面条件造成的微小改善，这一部分依据解析协方差界。轨道不模拟正交半群。

[半空间静态与动力学端面常数](../scripts/check_contact_constants.py)及[输出](../scripts/round122_contact_constants.json)分别用离散法向积分和解析横模公式核对 $W$，并在独立的有限谐 Langevin 链求解稳态协方差。横向 $32^2$ 与 $64^2$ 的常数吻合到双精度。[条件 Hartree 检查](../scripts/check_conditional_hartree.py)和[输出](../scripts/round122_conditional_hartree.json)独立通过一列真实 Gibbs 转移递推计算整个加权立方力的条件方差。七组结果中 (2879) 的最大绝对误差低于 $3\,10^{-16}$；$n=16$ 时耦合从 .04、.01 降到零，二阶系数从 .08643、.10288 趋近零耦合 Wick 值 .10972。四项程序均以固定参数重跑并逐字节核对。

**当前关口。** (2873)–(2875) 排除了两项接触力及其与剩余力的交叉导致超细频宽偏差的可能。仍须对明确的 $\phi$ 证明逐板原点谱密度乘 $\pi$ 在大板上趋于 $1/G_\ell-C_*$。下一步处理 $\phi$ 中尚存的边缘应力与体内四次力，例如用真正的截面储能和法向波数分解检验端部余量能否进一步分离。未运行 Lean 或 CI，未独立复核所有上游推导。
