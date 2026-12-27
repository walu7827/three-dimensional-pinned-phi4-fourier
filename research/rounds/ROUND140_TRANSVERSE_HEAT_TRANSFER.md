# R140　用对面浴温测量分模热量，并估计极晚的动量传递

研究对象仍是 [R139](ROUND139_NONLINEAR_SCATTERING.md) 的真实三维板。令 $N=n+1$ 为层数，$D=M^2$ 为端面面积，$M\asymp n$，$n\epsilon^2\to\ell>0$。所有浴热向内为正。逐板先取温差导数及直流，随后才取板列。记 $t_0/n\to\infty$ 且 $(t_0/n)\delta_{99}^2\to0$，其中 $\delta_{99}$ 由 [R99 (2460)](ROUND99_DELAYED_HEAT.md) 给出。这样早端的总电导已识别为 $G_\ell+o(1)$。

## 1. 一维结果的适用范围与可测的三维剩余量

[一维 R214 (1)](https://github.com/walu7827/hilbert-sixth-fourier/blob/f1582e7a1c23615dd920c3aa592f593fe34fb46a/kinetic_memory_wall/reviews/20261127/OPEN_CHAIN_SHEAR_DC_BOUND.md) 给固定非线性链的任意负幂衰减，常数依赖链长、耦合与观测。[一维当前关口 P2、P4](https://github.com/walu7827/hilbert-sixth-fourier/blob/f1582e7a1c23615dd920c3aa592f593fe34fb46a/kinetic_memory_wall/GOAL_STATUS.json) 分别处理正频宽晚尾和撤宽直流。前者在 $Tn$ 后的费用为 $O((1+znT)e^{-znT})$，对固定 $T$ 令 $zn\downarrow0$ 就失去小量。[R126 (2920)](ROUND126_BULK_HEAT_RETURN.md) 已将一维谐脉冲累计量的 $u^{-3/2}$ 尾逐横模用于三维谐板。原非线性净热的极晚截断直接用[三维 R94 (2360)](ROUND94_RETURN.md)，无需重证。以下专攻从 $t_0$ 到逐板直流的整个差额。

令 $\kappa=\{k,-k\}$ 遍历实横 Fourier 轨道，$d_\kappa=|\kappa|$，$P_m$ 为实横向乘子，$\|m\|_D^2=D^{-1}\sum d_\kappa m_\kappa^2$。$Q_{a,m}$ 为面 $a$ 的带权浴热（从浴流入板），已除以 $M$。其漂移为 $-b_{a,m}$，$b_{a,m}=(p_a^TP_m p_a-\operatorname{tr}P_m)/M$。令 $Q_m=(Q_{L,m}-Q_{R,m})/2$，$Q_a=Q_{a,1}$，$\Delta H=H(X_t)-H(X_0)$。定义
$$
 \Gamma_t(m)=\mathbb E[Q_m Q_1]/(2t),\qquad
 S_t(m)=-\mathbb E[Q_{L,m}Q_R]/(2t).
 \tag{3099}
$$
对每个固定时长，左右镜像与逐路径能量守恒给出
$$
 \Gamma_t(m)-S_t(m)=\mathbb E[Q_{L,m}\Delta H/M]/(4t),
 \qquad |\Gamma_t(m)-S_t(m)|\le C\sqrt{N/t}\,\|m\|_D .
 \tag{3100}
$$
确实 $Q_L+Q_R=\Delta H/M$，展开两个因子即得。由 [R139 (3088) 的正反鞅关系](ROUND139_NONLINEAR_SCATTERING.md)，单面 $Q_{a,m}$ 等于两只单面鞅的半差，故 $\|Q_{a,m}\|_{L^2}\le\sqrt{2t}\|m\|_D$。独立高斯动量、真实位置 Gibbs 的强凸方差界及单点六阶矩给 $\operatorname{Var}H\le CND$，从而得到所列误差。这里没有假设每个横模单独守恒。

写 $P_s=e^{sL}$，$J_t=\int_0^t(1-s/t)P_s\,ds$。对面读数还有独立的温度响应公式
$$
 S_t(m)=\langle b_{R,1},J_t b_{L,m}\rangle_\mu
 =\left.\partial_{T_R}\frac1{Dt}\int_0^t
       \mathbb E_{T_R}[p_L(s)^TP_m p_L(s)]\,ds\right|_{T_R=1}.
 \tag{3101}
$$
右浴升温，左浴固定，初态固定为原等温 Gibbs。为核对第一式，用两面 Itô 热的漂移 $-b$ 和独立噪声。对 $u<s$，早端鞅与晚端漂移的收缩是 $-2\langle b_{\rm early},P_{s-u}b_{\rm late}\rangle$，由扩散鞅配对及高斯动量分部得出；两漂移项加回一个同样的正配对。反序的配对由动量反演等于正序，早晚两个三角形正好消去分母的二。对第二式，改变右浴温度的生成元导数是 $\sum_{i\in R}\partial_{p_i}^2$，其平衡伴随作用于常数为 $M b_{R,1}$。对左面动能作 Duhamel 并作时间平均即得。

若两面温度为 $1\pm\Delta/2$，$\pi_\Delta$ 是实际逐板稳态，令 $j_{n,t,\kappa}=D\Gamma_t(1_\kappa)/d_\kappa$。则
$$
 j_{n,\infty,\kappa}
 =\frac12-\left.\frac1{d_\kappa}\partial_\Delta
     \pi_\Delta[p_L^TP_{1_\kappa}p_L]\right|_0,\qquad
 G_n-G_\ell=S_\infty(1)-S_{t_0}(1)+o(1).
 \tag{3102}
$$
有限时间内，正负各半的标准温差作用在全模式，响应读出左面 $m$ 加权热。左浴噪声的直接导数为 $\operatorname{tr}P_m/(2D)$，漂移导数为 $\langle (b_{L,1}-b_{R,1})/2,J_t b_{L,m}\rangle$；这正是 $\Gamma_t(m)$ 的同浴鞅项减漂移项。对所考察的 $n\ge2$ 板列，该二次观测的稳态导数可用 [R50 (865)–(867)](ROUND50_RESONANT_ACTIONS.md) 的固定板带多项式权展开。再用 (3100) 及 R99 的早端。没有把右浴加温后得到的稳态当作尺寸一致输入。

## 2. 四次力的带号密度与原浴热密度

设 $C_t$ 是 [R139 (3086)–(3090)](ROUND139_NONLINEAR_SCATTERING.md) 的四次位置力加奇端点的协方差型。对任意 $c>0$，在 $\|m\|_\infty\le1,\ cn\le t\le\infty$ 上一致有
$$
 \Gamma_t(m)=H_n(m,1)-C_t(m,1)+o_{\ell,c}(1).
 \tag{3103}
$$
证明的难点是带权的奇四次力。对 R35 的真实非线性修正逐点作横 Fourier 乘法，未必仍满足原方程。改取 [R35 (370)–(373)](ROUND35_LAYER_REPAIR.md) 的二次试探 $g^{\rm lin}$（采用 [R123 (2883)](ROUND123_HARMONIC_RESISTANCE.md) 的两面符号与半因子），在二次系数的一条腿加 $P_m$ 得 $g_m^{\rm lin}$。设 $H$ 在本节表示 $T=-L$ 的 Hamilton 部分。裸刚度与乘子可交换，真实方程为
$$
 H g_m^{\rm lin}=\partial^*P_m j^{\rm lin}+e_m,\qquad
 \|e_m\|\le C\epsilon H_b,\quad
 H_b=\exp[C(b+2)\log(b+3)+C\epsilon(b+2)^2],\quad b=O(\sqrt{\log n}).
 \tag{3104}
$$
这里 $b$ 为试探所用层深，$j^{\rm lin}$ 为裸线性面行。余项是带符号的 $\epsilon(q^{\circ3})^T P_m Bp$，$B$ 为 (370) 的归一化近面动量矩阵。其 Hilbert–Schmidt 范数由面数 $D$ 的平方根与原归一 $1/M$ 抵消后至多 $H_b$。$\operatorname{Cov}(q^{\circ3})\preceq CI$ 由强凸方差界及单点四阶矩给出，动量独立，故得余项范数。所有动量均在薄层，位置腿可以跨越全横面。没有把乘子换到立方内部。

令 $E$ 为普通次数至多四且含薄层动量的真实正交投影。$Ee_m=e_m$。[R129 (2960)–(2962)](ROUND129_SIXTH_DC_RETURN.md) 的导数证明逐阶适用（此处只需二、四阶），给 $\|Ey\|\le L_b(\|\partial y\|+\|Ty\|)$，$L_b\le H_b$ 可扩大常数。为明确此界对时窗的用法，令 $F_s=\int_0^sP_r e_m\,dr$，$W_t(e)=\|\int_0^t e(X_s)ds\|^2/(2t)$。则 $\|TF_s\|\le2\|e_m\|$，能量式给 $\int_0^t\|\partial F_s\|^2ds\le tW_t(e_m)$。对 $W_t=t^{-1}\int_0^t\langle e_m,EF_s\rangle ds$ 应用上式，解平方根的二次不等式，得到 $\sqrt{W_t(e_m)}\le C L_b\|e_m\|=o(1)$，对所有时长一致。

最后由 [R137 (3062)](ROUND137_SIGNED_INTERIOR.md) 及 R35 (369)–(371)，无权面行误差 $\|\partial(x_e-g^{\rm lin})\|+\|\partial x_o+j^{\rm lin}\|=o(1)$。确实真实 $g,j$ 与其裸二次、线性部分的两个面误差至多 $C\epsilon H_b$。线性行的乘子算子范数至多一，各矩阵横向平移不变，动量和位置协方差也与乘子交换；上述面误差对带权 $x_{e,m},x_{o,m},g_m^{\rm lin},P_mj^{\rm lin}$ 仍一致成立。真实二次范数与居中系数平方和一致等价，故 $\|x_{e,m}\|=o(\sqrt n)$，$\|g_m^{\rm lin}\|\le CH_b$。取 $y=x_{e,m}-g_m^{\rm lin}$，有
$$
 u_{o,m}=Ty+\partial^*(P_mj^{\rm lin}+\partial x_{o,m}-\partial y)+e_m,
 \qquad
 \sup_{\|m\|_\infty\le1,\ t\ge cn}
 \frac{\|\Delta x_{e,m}+\int_0^t u_{o,m}(X_s)ds\|_2}{\sqrt{2t}}=o(1).
 \tag{3105}
$$
后一式用正向 Dynkin、面散度的正反鞅界以及 (3104) 后的薄层时间界。将它用于 R139 (3087) 的两个槽，Cauchy 误差一致趋零，得到 (3103)。逐板取直流时各配对存在，见 [R31 (309)](ROUND31_LOW_FREQUENCY.md)。因此 R139 的 $h_{n,\kappa}$ 有如下物理解释：
$$
 \frac1D\sum_\kappa d_\kappa
 \big|h_{n,\kappa}-(j_{n,\infty,\kappa}-j_{n,t_0,\kappa})\big|=o(1).
 \tag{3106}
$$
这是有界测试权取上确界的结果。不能据此要求真实稳态的每个横模分别匹配动力学值。原定理只要求面积平均。

## 3. 相同横模内的正贡献与跨横模的热

令 $B_{a,\kappa}$ 把该实横模的 $d_\kappa$ 个正交面动量嵌入真实 $L^2(\mu)$，$C_\kappa(s)=B_{R,\kappa}^*P_s B_{L,\kappa}$。由横向平移，对不同轨道的两点矩阵恒为零。在 (3101) 的两端都按轨道分开，把四动量矩拆成连通四点累积量与三种两点配对。同面的乘积由居中消去。两种相同的跨面配对贡献于同一轨道；不同轨道之间的传热全部来自连通四点项。这是原非线性过程的恒等式，未假设两时刻联合高斯。定义同轨道两点部分的密度
$$
 d_{n,t,\kappa}=\frac2{d_\kappa}\int_0^t(1-s/t)\|C_\kappa(s)\|_{\rm HS}^2ds,
 \quad 0\le d_{n,t,\kappa}\uparrow d_{n,\infty,\kappa}\le1 .
 \tag{3107}
$$
确实 $\|B_{a,\kappa}^*P_s f\|^2\le\|\partial_a P_s f\|^2$，由 Gaussian 动量分部和 Bessel 不等式即得。对 $s$ 积分，原浴能量恒等式将右端控制在 $\|f\|^2/2$；伴随同理。记 $c_{n,t}=S_t(1)-D^{-1}\sum d_\kappa d_{n,t,\kappa}$ 为原浴连通项。若某板列有 $G_n-G_\ell\le-\eta<0$，则同列必有 $c_{n,\infty}-c_{n,t_0}\le-\eta+o(1)$。此为单侧结论，未预设热导偏差方向。

在每个轨道内部可进一步剔除全部一次相空间坐标。设 $\Pi$ 是真实平衡内积下的有限秩正交投影，与横向平移交换，$r_\kappa$ 是它在总横波数轨道 $\kappa$ 内的秩。设 $w(s)=\min(1,s/t_0)$。将传播在 $u+v=s$ 均匀切开。令
$$
 L_\kappa(J)=\frac2{d_\kappa}\int_0^\infty\!\int_0^\infty
 \frac{w(u+v)}{u+v}
 \|B_{R,\kappa}^*P_u J P_v B_{L,\kappa}\|_{\rm HS}^2\,du\,dv .
 \tag{3108}
$$
$L_\kappa(I)=d_{n,\infty,\kappa}-d_{n,t_0,\kappa}$ 正是原直流减早端的三角权差。由两臂分别观测，及 $w(s)/s\le1/t_0$，有
$$
 \left|\sqrt{L_\kappa(I)}-\sqrt{L_\kappa(I-\Pi)}\right|
 \le\sqrt{L_\kappa(\Pi)}\le\sqrt{\frac{r_\kappa}{2d_\kappa t_0}} .
 \tag{3109}
$$
具体地先对 $u$ 积分使用 (3107) 后的能量不等式，余下 $\int\|\Pi P_v B_{L,\kappa}\|_{\rm HS}^2dv/2$。在 $\Pi$ 的该轨道像上取正交基，再对 $v$ 用伴随不等式，得到 $r_\kappa/4$。第一次不等式是时空矩阵二范数的三角不等式。取 $\Pi$ 为全板所有位置、动量的一次空间，则 $r_\kappa=2Nd_\kappa$。平方根误差对**每一个**轨道均至多 $\sqrt{N/t_0}$。因此平方密度的误差至多 $2\sqrt{N/t_0}+N/t_0$，对不同板上任意选择的单轨道也成立。原一次输入在全场同时变号下为奇；切去一次后尚可含三次及更高的真实涨落。与 [R103 (2576)–(2578)](ROUND103_LAST_FORCE.md) 的有限块估计相比，这里直接控制逐板直流中的跨面热及逐轨道误差，没有给连通四点函数套两点观测界。

## 4. 谐板上可直接跨尺寸使用的极晚界

谐板的传播保持一次空间，(3109) 给 $0\le d_{n,\infty,\kappa}-d_{n,t,\kappa}\le N/t$。两面等摩擦及镜像还将常数减半。固定轨道，用平衡能量坐标把谐漂移记为 $A$，两面动量的等距嵌入合记为 $B=(B_L,B_R)$。$A+A^*=-2BB^*$，$A$ 稳定（虚轴模态必在两面零动量，正钉扎和法向最近邻递推使它全零）。积分 Lyapunov 恒等式，两个 Gram 矩阵均为 $I/2$。在 $u+v=s$ 上展开并先后用这两个等式，得到精确时间矩
$$
 \sum_{a,b\in\{L,R\}}\int_0^\infty s\,
 \|B_a^* e^{sA} B_b\|_{\rm HS}^2 ds=\frac{2Nd_\kappa}{4},
 \qquad
 0\le d_{n,\infty,\kappa}-d_{n,t,\kappa}\le\frac{N}{2t}.
 \tag{3110}
$$
两项跨面矩由镜像相等；用 $w(s)\le s/t$ 即得。此式适用于每块谐板及所有横模，也适用于镜像对称、横向平移不变的同浴 Hartree 谐参照。它控制三角时间平均；R170 的 $u^{-3/2}$ 控制先作板列极限后的普通累计脉冲尾。两种读数的时间权不同。真实四次板中一次空间不封闭，不能把谐矩等式用于 $I-\Pi$ 的传播或连通传递。

## 5. 原模型检验与仍开放的直流差

[原板两面浴热与升温切向脚本](../scripts/check_cross_face_spectrum.py) 和[逐轨道读数及配对步长误差](../scripts/round140_cross_face_spectrum.json) 使用两块 $(n,M)=(3,2),(4,3)$ 的三维非线性板，$\epsilon=n^{-1/2}$，每板 1536 个独立的原 Gibbs 初态，种子 140032、140043。BAOAB 两级共噪声，步长 $1/24,1/12$。每个 OU 步按横模实记两面浴热，同时对右浴噪声振幅求导；三段时长 $n,3n,6n$。在 $6n$ 的零横模，两板细步的右浴温度切向分别为 $0.0704\pm0.0020,\ 0.0695\pm0.0018$，对面热为 $0.0615\pm0.0068,\ 0.0885\pm0.0091$。各时长、各横模的两方法配对差最大为 2.30 个标准误；这是同批路径的一倍标准误，不能当作单条相等的检验。步长对切向均值的最大改动小于 $0.00017$。镜像平均后用两浴热作储能的代数等式在样本均值上误差小于 $4\,10^{-18}$；换成真实哈密顿量端差，有离散步长误差，另列在数据。谐参照另行精确积分。

[谐板矩检查](../scripts/check_face_impulse_moment.py) 与[数值结果](../scripts/round140_face_impulse_moment.json) 检查 3 种板长、4 种横模等效刚度、3 种记录时长。四个时间矩的总和与 (3110) 最大相差 $1.5\,10^{-12}$，各三角尾均在所给上界内。有限板模拟与矩阵检查未验收弱耦合极限。

**主线变化。** R139 中待估的带号分布现在可直接由对面浴温或两份实际热读出，误差为 (3106)。对面传热的两点部分只能非负地增加；在均匀选择的中间时刻，剔除全部一次状态的误差已对每个横模一致控制。余下的同轨道高阶传播与连通四点项的实际带号合计仍无趋零证明。三维 Fourier 定律的第⑥项保持开放。未运行 Lean 或 CI，未独立复核上游全链。
