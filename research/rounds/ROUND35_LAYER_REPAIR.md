# 第三十五轮　逐层修正、原板直流的端面谱通量与无碰撞上界

目标是 (326) 的真实板直流，仍在有限板先取 DC，再取 $\epsilon^2 n\to\ell>0$。

本轮从 (366) 分离一组可在两面附近精确修正的源，检验其余项与可能很大的微观直流解配对时的代价。

动作是按层号之和选二次矩阵，修正四次力产生的散度，再由整族试探读取每个波数的端面通量。

使用 (243)–(245)、(255)–(259)、(332)–(335)、(360)、(366)。下面重新支付修正深度、横向面积和真实 Gibbs 的费用。

只在从两面缓慢增长的层数内控制非线性误差。要识别体碰撞还需连接板内部。

代回见第 6–7 节。原板 DC 上界降至同一反射率的无碰撞值，并得到可由实际内部截面读取的谱通量及其必要不等式。

## 1. 反演的负号分量

记 $G=G_n^{\rm prep}$，$K$ 为不含四次项的全板刚度，$U'$ 为实际力势梯度。保留 $T=-nL,\ X=\sqrt n\nabla_F,\ h_i=\eta_i p_i/(2\sqrt D),\ b=X^*h$，$D=M^2$。$u_0$ 是 (329) 已构造的积分。用
$$
 U_n=\sqrt{nD}\,\Theta u_0,\qquad
 x_n=h-JX u_0=h-D^{-1/2}\nabla_F U_n,\qquad J=-\Theta .
$$
$U_n$ 是 (248) 中的密度响应，满足 $-L^*U_n=\sigma$。因此
$$
 \|\nabla_F U_n\|\le\sqrt{D/2},\qquad
 \|x_n\|^2=\langle h,x_n\rangle=G,\qquad
 \langle x_n,w\rangle=0\quad ((f,w)\in\mathcal V_+) .
 \tag{368}
$$
最后两式也可直接将 $(u_0,h)$ 按 (333) 分解，$x_n$ 正是负号分量的向量槽。以下不对 $\|U_n\|$ 作跨板假定。

## 2. 两面附近的精确修正及费用

先记录 (360) 在薄层中的代价。用
$H_m=\exp(C(m+1)\log(m+2))$ 表示上界，常数 $C$ 可逐次放大。设 $4m+12<n$，$M\asymp n$，$0\le\epsilon\le1$。考虑
$$
 Z=\sum_{ij} p_i P_{ij}q_j^3=\delta Y,\qquad
 Y_q=0,\quad Y_p=P q^{\circ3}.
$$
$P$ 只用距同一面至多 $m+3$ 层的变量，横向距离至多 $m+3$，各行系数绝对和至多 $H_m$。不必对称。根据 (360)，可以取
$$
 Z=-\mathcal A l+\nabla_F^* z,\qquad
 \|l-\mu l\|+\|\nabla_F l\|+\|z\|\le \sqrt D\,H_m,
 \qquad
 D^{-1}|\langle U_n,Z\rangle|\le H_m .
 \tag{369}
$$
$\mathcal A$ 为实际 Hamilton 场。$l,z$ 取动量偶部分即可，因为 $Z$ 奇。以下默认 $l$ 居中。

**面积与阶数。** 对每个 $Y_{p_i}$ 单独从近面展开 $\partial_{p_i}$。在 (246) 的两次交换子中，下一层动量导数用本层动量导数与 $\mathcal A$ 的二重交换子，再减去本层和前层的已知项得到。每步分支有固定上界，系数只是 Hessian 的局部条目。展开成作用在函数上的乘法和导数的复合，每条路径至多 $C(m+1)$ 步，项数至多 $C^{C(m+1)}$。取伴随，把最左端的 $-\mathcal A$ 或面导数伴随留在外面，得到 $l,z$ 的各个局部项。每个这样的项只在原点位的 $C(m+1)$ 邻域内，普通次数至多 $C(m+1)$。因为 $\mathcal A$、局部乘子或单坐标导数伴随每次至多增加固定次数，每次使系数绝对和至多乘 $C(m+1)$，系数和仍至多 $H_m$。这里 $\mathcal A$ 作用于单项时只对出现的坐标求导。

由 (303) 前的矩界和 Hölder，各项及其坐标导数的平方范数至多 $H_m$。每个输出坐标只收到邻域内至多 $H_m$ 项，一共 $O((m+1)D)$ 个相关点，故全梯度和面向量的范数至多 $\sqrt D H_m$。全 Gibbs 强凸方差界给居中标量同一估计，避免逐点均值相加损失面积。最后
$\langle U_n,Z\rangle=\langle\sigma,l\rangle+
\langle\nabla_F U_n,z-\nabla_F l\rangle$，
由 (368) 和 $\|\sigma\|=\sqrt D$ 即得。这个配对界还适用于固定距离、固定次数、对动量为奇的局部多项式和，只要每项至少含一个动量且在所用动量中高斯均值为零。逐项作动量 Hermite 分解，取出一个生成算子 $\partial_p^*$ 即可。下面只需上面明写的 $Z$。

## 3. 按层号之和选取端面试探

先只写左面。横向作实正交 Fourier 分解，在每个横模中记
$a=7-2\cos k_2-2\cos k_3$。
法向刚度是非对角 $-1$、对角 $a$ 的三对角阵，在自由端对角减一。以下 $e_0,e_1$ 从层零编号。取有限序列 $A_j$，在 $j>m+1$ 时为零。取另一个数 $c_0$。这些系数均可为横向两个余弦的实多项式，卷积半径至多 $m+2$，系数和在 (369) 的预算内。令
$$
 P_{ij}=A_{i+j},\qquad (dA)_j=A_{j-1}-A_j\quad(j\ge1),\qquad
 c=(c_0,dA),\qquad Q=P K+e_0 c^T .
 \tag{370}
$$
这里 $P,Q$ 为层矩阵。$Q$ 对称，因为 $KP-PK$ 在两内点间为零，在 $(0,j)$ 处恰为 $A_{j-1}-A_j$，远端条目均为零。对
$V=(p^TPp+q^TQq)/2$（各横模相加），真实动力学给
$$
 \mathcal A V=p_0\cdot(c^T q)-\epsilon\,p^T P q^{\circ3}.
$$
右边四次项在**物理坐标**计算，包含全部横模耦合。把 (369) 用于它，得到
$\mathcal A(V-\epsilon l)=\nabla_F^*(c^Tq-\epsilon z)$，
其中 $c^Tq$ 放在左面。反射至右面也成立，层号改为从相应面向内。以两面的 $\eta/\sqrt{nD}$ 加权相加并居中，令所得标量为 $f$。按 (359) 取向量槽 $w$，得到精确正号对。具体地
$$
 \begin{aligned}
 w^{\rm lin}_{\rm face}&=\frac{\eta}{\sqrt D}(A^Tp-c^Tq),\\
 \|w-w^{\rm lin}\|&\le\epsilon H_m,\qquad
 \|f\|\le H_m/\sqrt n .
 \end{aligned} \tag{371}
$$
$V$ 的居中范数界也由局部梯度和强凸性得到。取
$m=m_n=\lfloor\sqrt{\log(n+2)}\rfloor$ 时，$H_m=n^{o(1)}$，故两项误差都消失。更一般地，只要 $\epsilon H_m+H_m/\sqrt n=o(1)$ 就可以使用。由 (369) 这还允许 $m$ 为足够小的正常数乘 $\log n/\log\log n$。

在下文所有线性槽的内积中，可以把真实位置协方差换为 $K^{-1}$，每个单位矩阵行的误差为 $O(\epsilon)$。事实上分部给
$K\,\mu[qq^T]=I-\epsilon\mu[q^{\circ3}q^T]$。
最后的矩阵算子范数有一致界，对任意单位向量与 $q^{\circ3}$ 的内积用强凸方差界，梯度平方期望由单点四阶矩控制，再用 Cauchy 即可。高阶槽和动力学中均不作此替换。

## 4. 消掉整个可显式求出的端面部分

以下先在每个横模的半线上计算。$K_D$ 表示去掉第零行列的刚度，$d$ 如 (370)，$d^*$ 为序列伴随。记
$$
 L_c=K_D+dd^*=(a+2)I-2(S+S^*),\qquad
 \beta=L_c^{-1}e_1,\qquad
 A=e_0-d^*\beta,\qquad c=K(0,\beta) .
 \tag{372}
$$
$S$ 是从层一开始的单侧移位。$K$ 在半线上仍取自由端。由于 $K_D\beta=dA$，这个 $c$ 满足 (370)，$c_0=-\beta_1$。这一步只有显式的常系数三对角逆。

说明最优性和归一化。对任意 $A$，固定 $c_{j\ge1}=dA$，在谐线性槽中使
$\|e_0-A\|^2+c^TK^{-1}c$
最小的 $c_0$ 满足 $(K^{-1}c)_0=0$。消去它以后代价为
$\|e_0-A\|^2+\langle dA,K_D^{-1}dA\rangle$。
严格凸二次优化给 (372)，最小值为 $\beta_1$。两面的 $h$ 都有半因子，故使用 (371) 的一半，平方代价在两面合计为 $\beta_1/2$。

**有限支撑实现。** 取前 $m+1$ 项
$\beta^{(m)}=\sum_{j=0}^m (9I-L_c)^j e_1/9^{j+1}$。
在物理坐标中 $9I-L_c$ 是法向权二和横向权一的半空间邻接，行和至多八，故系数绝对和的尾为 $O((8/9)^m)$。用它造 $A,c_0$，严格按 (370) 取 $c_{j\ge1}=dA$。与 $K(0,\beta^{(m)})$ 的差是同一指数阶的余项。若支撑编号多一，(369) 中把 $m$ 增一即可。支撑远离另一面，且 $\|K^{-1}\|\le1$，故二次代价可以直接用有限板 $K(0,\beta^{(m)})$ 计算。用 (371) 的真实协方差估计、横向 Riemann 和与 $m=m_n$，得到一列精确正号对 $(f_n,w_n)$，满足
$$
 \|f_n\|=o(1),\quad
 \|h-w_n\|^2\longrightarrow
 C_{\rm free}=\frac12\int_{\mathbb T^2}\beta_1\,dk_\perp,
 \quad
 \limsup_n e_n(r)\le C_{\rm free}\quad(r>0\ \text{固定}).
 \tag{373}
$$
最后一步用 (330)。由 (368) 还有精确平方差
$$
 \|h-w_n-x_n\|^2=\|h-w_n\|^2-G .
 \tag{374}
$$
所以 $C_{\rm free}$ 是原准备直流上极限的界。由 (335) 对任意有界的非负 $t$，$G_n(t/n)$ 也有同一上界，误差一致。

用法向正弦变换 $\mathscr S$，基为 $\sqrt2\sin(j\theta)$，$j\ge1$，$\theta\in(0,\pi)$ 取概率测度 $d\theta/\pi$。于是
$$
 C_{\rm free}
 =\int\frac{\sin^2\theta}{a+2-4\cos\theta}\,dk
 =\tfrac12\int w_{\rm kin}\,dk,\qquad
 w_{\rm kin}=|v|\frac{1-R}{1+R}
 =\frac{2\sin^2\theta}{a+2-4\cos\theta}.
 \tag{375}
$$
这里 $dk$ 包括横向归一 Haar，$R$ 是 (255) 的原反射率。两面无碰撞的静止射线在同一波数的两个方向反复反射，左右温差一，故面通量为 $w_{\rm kin}/2$。具体地，固定非掠射射线，左浴射入板内的值 $u$ 和返回左浴的值 $v_{\rm in}$ 满足 $u=R v_{\rm in}+(1-R)/2$ 及 $v_{\rm in}=R u-(1-R)/2$。相减再乘半边速度权 $|v|/2$ 即得 (375) 的通量。这里识别的是上界常数。

[整数脚本](../scripts/check_boundary_flux.py)核对了 45 组有限层矩阵的 (370)、截断余项、平方代价及自由端到 Dirichlet 的差分恒等式。另按 (372) 的正项级数精确计算 (375)。长度 $2j$ 的返回中，选 $2i$ 个法向步，合法法向顺序数为 Catalan 数，权为 $4^i$，横向闭步数为 $\binom{2j-2i}{j-i}^2$。奇数步不能返回。截至 $2m$ 的余项至多 $(8/9)^{2m+2}/[18(1-(8/9)^2)]$。由[有理数结果](../scripts/round35_boundary_flux.json)得到
$$
 0.063398080061626\le C_{\rm free}\le0.063398080061627 .
 \tag{376}
$$

## 5. 在有限板先取 DC 后得到实际端面谱通量

沿任意 $G\to G_*$ 的子列，可再取子列，使下述全部固定线性槽有极限。先在左面定义对层序列 $a',c'$ 的读数
$$
 \frac1{\sqrt D}\sum_{x\ {\rm left}}
 \mathbb E_\mu\!\left[
 (x_n)_x\big((a'^Tp)_x+(c'^Tq)_x\big)\right]
 \ \longrightarrow\
 \int_{\mathbb T^2}\left(P_*\cdot a'+Q_*\cdot c'\right)\,dk_\perp .
 \tag{377}
$$
序列有限支撑，各项是两个横向余弦的多项式，按卷积作用。$P_*,Q_*$ 是依横模而变的实层序列。右面向内编号时有相反读数，因为源对左右交换为奇。以下说明存在性与范数。

对每个固定测试，(371) 后的协方差界给线性槽的极限平方范数为
$\int(\|a'\|^2+\langle c',K^{-1}c'\rangle)$。
这里 $K^{-1}$ 可用半线值。用 $K$ 的一致正下界和上界将逆一致逼近为多项式，对固定层两端之间最终无矩阵元。取可数稠密测试作子列，再由 (368)、Riesz 和左右反对称性得 (377)，其中
$$
 2\int(\|P_*\|^2+\langle Q_*,K Q_*\rangle)\,dk_\perp\le G_* .
 \tag{378}
$$
在这组测试里只需对两个横向坐标分别反射为偶的分量，实际板和源均有这些对称性。两面的因子二来自向量槽分开计费。

把 (371) 的所有固定试探代入 (368)。任取 $c_0$ 再任取 $A$，得
$$
 Q_{*,0}=0,\qquad P_*=d^*q_*,\quad q_*=(Q_{*,j})_{j\ge1}.
$$
因此定义的下列**带号谱通量**满足
$$
 \begin{aligned}
 j_*(\theta,k_\perp)&=\sqrt2\sin\theta\,(\mathscr S q_*)(\theta,k_\perp),\\
 \int j_*\,dk&=\int P_{*,0}\,dk_\perp=G_* ,\\
 2\int\frac{|j_*|^2}{w_{\rm kin}}\,dk
 &=2\int\langle q_*,L_c q_*\rangle\,dk_\perp\le G_* .
 \end{aligned} \tag{379}
$$
中间一行用 (368) 的 $\langle h,x_n\rangle$，最后一行用 (375)。所以在掠射处也有带权控制，不要求点态温度存在。

## 6. 由真实内部截面读取同一个 $j_*$

为排除只把抽象端面变量重命名为通量的可能，下面对实际热流作空间频率测试。取任意固定实多项式 $\psi$，变量为刚度谱参数和两个横向余弦。用 $Z=\psi(K,\cos k_2,\cos k_3)$ 表示相应有限传播距离的对称矩阵。$C_s$ 为左起至层 $s$ 的位置投影（含第 $s$ 层）。令
$$
 P_s^\psi=(C_s Z+Z C_s)/2,\qquad
 E_s^\psi=\tfrac12 p^T P_s^\psi p+
 \tfrac14 q^T(P_s^\psi K+K P_s^\psi)q,\qquad
 I_s^\psi=\tfrac12 p^T[P_s^\psi,K]q .
 \tag{380}
$$
这里 $P_s^\psi$ 是矩阵，与时间半群 $P_t$ 区分。由于 $Z$ 与 $K$ 对易，交换子只在截面附近，$I_s^\psi$ 是对两个槽对称施加同一滤波的谐键流，沿真实动力学读取。$\psi=1$ 时它与第一轮的原物理电流只差同层 $p_iq_i$ 的和。这个差对 $U_n$ 配对为零，因为 $L q_i^2=2p_iq_i$ 且 $\langle\sigma,q_i^2\rangle=0$。对一般固定 $\psi$ 不假定分波数电流在非线性体内守恒。

选 $s=s_n\to\infty,\ s_n\le m_n$。于是对 (377) 的同一子列，
$$
 \boxed{\displaystyle
 \lim_n\frac1D\langle U_n,I_{s_n}^\psi\rangle
 =\int \psi(a-2\cos\theta,\cos k_2,\cos k_3)\,j_*(\theta,k_\perp)\,dk .}
 \tag{381}
$$
证明如下。由 $-L^*U_n=\sigma$ 测试 (380)，用
$-\mathcal A E_s^\psi=I_s^\psi+\epsilon p^TP_s^\psi q^{\circ3}$，
得到
$$
 \frac{\langle U_n,I_s^\psi\rangle}{D}
 =
 \frac1{\sqrt D}\sum_{x\ {\rm left}}
       \mathbb E_\mu[(x_n)_x(Zp)_x]
 -\frac{\epsilon}{D}\langle U_n,p^T P_s^\psi q^{\circ3}\rangle .
 \tag{382}
$$
这里 $P_s^\psi$ 的左面行恰为 $Z$ 的左面行，右面行为零，且 $\langle\sigma,E_s^\psi\rangle$ 正是左面动量 Hessian 迹的一半。式 (369) 对第二项给出 $\epsilon H_{m_n+O_\psi(1)}=o(1)$。不能只用小系数和 $\|U_n\|$ 估它。第一项按 (377) 读到 $\int\langle P_*,Z e_0\rangle$。在半线上
$dK=K_D d$，$de_0=e_1$。这是自由端对角减一给出的精确差分关系。用 $P_*=d^*q_*$，将多项式移到 Dirichlet 半线上，再用正弦变换即得 (381)。

这些多项式区分 $\theta\in(0,\pi)$ 及两个横向余弦，故在指定对称性内，(381) 唯一确定 $j_*$。结论对每个固定滤波成立，未将有限板上关于任意尖锐频窗的总变差当成一致有界。右面同样成立，按全板向右取正。还没有把 (382) 的小误差扩展到 $s$ 与 $n$ 同阶处。

## 7. 回到 (366) 和预定输运

先核对上述试探在穿越时间余项中是否会被慢逆放大。令 $\mathcal M_B=(Bn)^{-1}\int_0^{Bn} P_s\,ds$，$R_B=\mathcal M_B b$。从原源减去 $X^*w_n=T f_n$，记余源为 $\widehat b$。由 (366)
$$
 R_B-\mathcal M_B\widehat b
   =T\mathcal M_B f_n=(I-P_{Bn})f_n/B .
$$
这个差已由范数 $o(1)$ 的标量精确修正，不必支付全板括号费用。更直接地，(366)、反演和 (243) 给
$$
 \begin{aligned}
 V_{Bn}-G&=\langle \Theta u_0,R_B\rangle\\
 &=\langle\Theta (u_0-f_n),\mathcal M_B\widehat b\rangle+o_n(1)
 \qquad(B>0\ \text{固定}).
 \end{aligned} \tag{383}
$$
第一槽不变而第二槽换源的误差为
$\langle b,\mathcal M_B f_n\rangle$，绝对值至多 $\|f_n\|/\sqrt B$，因为 $\mathcal M_B^*b=\Theta R_B$。第一槽再换去 $f_n$ 只付
$\|f_n\|(1/\sqrt B+2\|f_n\|/B)$。所以即使原逆很大，(373) 所消掉的这一整组显式端面贡献也不会留下低频差。余源在面向量意义下只需 $h-w_n$，其极限平方费用为 (375)。在 (383) 内始终保留修正后的**精确**源，不能把线性槽的范数近似直接移进逆。

最后给出与预定碰撞接合时的定量比较。令
$$
 D_* = G_*-2\int |j_*|^2/w_{\rm kin}\,dk\ \ge0 .
$$
它按 (378) 是完整负号向量平方费用在所读线性槽之外的余额，包含子列弱极限可能丢失的范数。展开平方得
$$
 C_{\rm free}-G_*=
 2\int\frac{|j_*-w_{\rm kin}/2|^2}{w_{\rm kin}}\,dk+D_* .
 \tag{384}
$$
输运端有同一等式。具体地取 (256) 在零宽度的极小元 $E$，左面
$j_{\rm kin}=w_{\rm kin}(1/2-E_L)$，右面按反射对称性等值。由 (258)–(259)，$\int j_{\rm kin}=G_\ell^{\rm kin}(0+)$，且相应余额恰为
$$
 D_{\rm kin}=\int_0^\ell
  [\langle E,A_+E\rangle+
   \langle v\partial_x E,A_-^{-1}v\partial_x E\rangle]\,dx .
 \tag{385}
$$
故两边端面代价和系数已经用同一 $w_{\rm kin}$ 写出。仍须把 (381) 中微观通量的积分识别为输运值。比如能证明 $j_*=j_{\rm kin}$ 即足够，原标量目标允许更弱的识别。没有从非负性推得 $D_*=D_{\rm kin}$。

**正确性范围。** 本轮用固定板直流方程和精确散度修正，得到了总上界、任意子列进一步取极限后的端面谱通量及真实内部滤波读法。只在计算线性槽内积时使用谐协方差近似，未作全局 Gibbs 转移。数值核对限于整数矩阵恒等式和常数的有理界。

**对主线的作用。** (343) 的上界降为 (376)，同时 (383) 排除了这一显式端面部分的低频贡献。现在可以直接研究 (382) 的四次力配对如何随截面向板内部累积，并与预定 $A_3$ 的碰撞项比较。对固定多项式，本文只支付到缓慢增长的深度。有限板 DC 的体碰撞识别、(326) 的带号消失以及异温 (299) 仍开放。
