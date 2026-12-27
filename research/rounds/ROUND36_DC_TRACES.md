# 第三十六轮　有限板直流的方向迹与全板四次力恒等式

目标仍是先在真实有限板取 DC，再取 $\epsilon^2n\to\ell>0$。沿用真实单位面积净热和预定 $A_3$。

本轮从 (381) 的通量向板内推进。同时需要反向传播的两支以及穿过整个体以后累积的碰撞项。

动作是联立动量和力的两点方程，对固定层间距作精确差分求和。对原直流和穿越时长的响应读同一个四次式。

调用 (233)、(260)、(366)、(368)–(381)。下面直接处理全板求和时的力、面积、有限时间余项和两端符号。

方向迹只在输运通量的加权意义下识别。体碰撞项在固定穿越时长之后的返回仍须估计。

代回见第 5–6 节。端面反射已能从原 DC 两点读数恢复。电导和无碰撞值的差由一个给定的全板四次式读出，允许的误差趋零。

## 1. 同时处理两种原响应

用 $D=M^2$，$K$ 为自由端谐刚度，$\Gamma$ 为两面投影，$F=Kq+\epsilon q^{\circ3}$ 为势梯度，$t_L=1/2,\ t_R=-1/2$。下文 $U$ 可取

* 原准备直流 $U_n$，此时 $e=0$，$G[U]=G_n^{\rm prep}$。
* 长度 $Bn$ 的三角权响应 $U_{n,B}=\sqrt{nD}\,\Theta v_B$，$B\ge1$，$v_B$ 见 (366)。此时 $e=\sqrt{D/n}\,\Theta R_B$，$G[U]=V_{Bn}$。

两者均为均值零、交换两面变号的实际 Gibbs 响应。由 (243)、(366) 和 (1)，
$$
 \begin{aligned}
 -L^*U&=\sigma-e,\qquad G[U]=1/2-D^{-1}\langle\sigma,U\rangle,\\
 \|e\|&\le \sqrt{D/n}\,\delta,\qquad
 \|\nabla_F U\|\le C\sqrt D ,
 \qquad \delta=0\ \text{或}\ B^{-1/2}.
 \end{aligned} \tag{386}
$$
$\nabla_F$ 仍只取面动量。有限时间的梯度界用
$\|\nabla_F U\|^2=\langle U,\sigma-e\rangle$，
$\|U_{n,B}\|\le(2/3)\sqrt{nDB}$ 及 $0\le V_{Bn}\le1/2$。

第 35 轮的薄层估计在两种情形下一致。若 $Z=-\mathcal A l+\nabla_F^*z$ 按 (369) 构造，则多出的项只有 $-\langle e,l\rangle$。同理，写 $x=h-\nabla_F U/\sqrt D$，对 (371) 的精确正号试探有
$$
 \|x\|\le C,\quad \langle h,x\rangle=G[U],\qquad
 \langle x,w\rangle=\sqrt{n/D}\,\langle e,f\rangle .
 \tag{387}
$$
确实 $Tf=X^*w$，且 $J$ 偶的向量投影为 $X f$，故 $\langle h,w\rangle=\langle h,X f\rangle$。于是 (377) 的线性槽可按子列取极限，(379) 前的 $Q_{*,0}=0,\ P_*=d^*q_*$ 对两者均成立，因为固定试探的 $\|f\|=o(1)$。对有限记录不套用 (368) 的范数等式。

## 2. 两个交换子及一个位置散度

记 $[ab^T]_U=\mathbb E_\mu[U ab^T]$，定义矩阵
$$
 P=[pp^T]_U,\quad Z=[pq^T]_U,\quad Y=[Fq^T]_U,\quad
 B_e=[pq^T]_e .
$$
由横向平移和分别反射，各层块在横模下为实标量。下文矩阵等式可在物理坐标或每个横模读取。涉及 $q^{\circ3}$ 时先在物理坐标求立方。横模平均记 $\int_n$，含 $1/D$。如 $\int_n P_{ij}$ 是同横点的层间读数按面积平均。左右翻转把 $P,Z$ 都变号。

用 (386) 分别测试 $qq^T,pq^T,pp^T$，再利用 $[FF^T]_U$ 对称，得到
$$
 \begin{aligned}
 Z+Z^T&=[qq^T]_e,\qquad Y=P-\Gamma Z-B_e,\\
 [K,Z]&=\Gamma P+P\Gamma-2t\Gamma+
                \epsilon C_Z+\mathcal E_Z,\\
 [K,P]&=-\Gamma ZK+K Z^T\Gamma+
                \epsilon C_P+\mathcal E_P ,
 \end{aligned} \tag{388}
$$
其中 $t\Gamma$ 按两面分别取 $t_L,t_R$，且
$$
 \begin{aligned}
 C_Z&=[p(q^{\circ3})^T+q^{\circ3}p^T]_U,\\
 C_P&=[F(q^{\circ3})^T-q^{\circ3}F^T]_U,\\
 \mathcal E_Z&=K[qq^T]_e+[pp^T]_e,\qquad
 \mathcal E_P=K B_e^T-B_e K .
 \end{aligned} \tag{389}
$$
为核对符号，$-L(pp^T)$ 的力项是 $Fp^T+pF^T$，谐部分为 $K Z^T+ZK$。由于测试右边为 $2t\Gamma-[pp^T]_e$，移项后 $\mathcal E_Z$ 含正号的 $[pp^T]_e$。而 $Y K-KY^T=-\epsilon C_P$，代入 $Y$ 即得末行。$C_P$ 中两个六次项逐项抵消。所有多项式测试可按能量截断撤去，固定板已具所需矩。

**近面控制。** 除 (369) 覆盖的 $C_Z$ 外，$C_P$ 也有同样的薄层费用。对任意物理点 $i,j$，
$$
 F_i q_j^3-q_i^3 F_j
 =\partial_{q_i}^*(q_j^3)-\partial_{q_j}^*(q_i^3).
 \tag{390}
$$
对角导数项相消。因此对至多 $m$ 层和横向半径 $m$ 内的任一固定卷积配对，(360) 的构造直接从位置导数开始即可。与 (369) 相比只多一次初始交换子。用那里逐项支撑与居中方差的证明，除面积后的配对仍至多 $H_m=\exp(C(m+1)\log(m+2))$，允许系数绝对和也在此预算内。$\mathcal E$ 的近面单项则至多 $C H_m\delta/\sqrt n$，由 (386) 乘居中平方范数即可。不需要 $\epsilon\|U_n\|$ 小，也不需要对纯位置响应斜率假设全局界。

## 3. 真实传播方向的两个读数

对 $M=P,Z$，间距 $m\ge0$，定义同中心的两个读数之差
$$
 D_m^M(j)=M_{j+m,j-1}-M_{j+m-1,j}.
$$
在边界取自由延拓 $-1\mapsto0,\ n+1\mapsto n$，每个指标分别延拓。因为同层对角在自由延拓后相同，有精确等式
$$
 D_m^M(j)-D_m^M(j+1)=[K,M]_{j+m,j},
 \qquad 0\le j\le n-m .
 \tag{391}
$$
两项的层间距相差二，中心相同。这使端面附近可能只依赖两层编号之和的项直接消去。

先按 (377) 的共同子列取极限。所有以下涉及横模的极限均在任意固定横向余弦多项式测试下理解。写 $q_m=q_{*,m}$，$m\ge1$，补 $q_0=0$，此处小写带单层下标的 $q_m$ 为极限序列。由面动量分部，(377) 给
$$
 Z_{0m}\to-q_m,\qquad Z_{m0}\to q_m,\qquad
 P_{m0}\to t_L{\bf1}_{m=0}-(d^*q_*)_m .
 \tag{392}
$$
第二个极限用 (388) 消去有限时间误差。令 $L_c=K_D+dd^*$ 如 (372)。对每个固定 $m\ge1$ 和 $1\le j\le\lfloor\sqrt{\log(n+2)}\rfloor$，一致有
$$
 \begin{aligned}
 D_m^P(j)&\longrightarrow (L_c q_*)_m-t_L{\bf1}_{m=1},\\
 D_m^Z(j)&\longrightarrow q_{m+1}-q_{m-1},\\
 D_0^Z(j)&\longrightarrow 2q_1,\qquad D_0^P(j)=0 .
 \end{aligned} \tag{393}
$$
具体地，(391) 在 $j=0$ 的 $P$ 式给
$D_m^P(1)=P_{m0}-P_{m-1,0}-(K Z^T)_{m0}+o(1)$。
右端末个矩阵项连同负号趋向 $(K_D q_*)_m$。$Z$ 式给
$D_m^Z(1)=Z_{m0}-Z_{m-1,0}-P_{m0}+o(1)$。
$m=0$ 时 $D_0^Z(0)=0$，源给 $2(t_L-P_{00})$。向内相加，面项消失，其余误差由 (389)–(390) 的薄层费用乘层数后仍趋零。这一步对穿越记录 $B\ge1$ 的任意序列同样成立。

**方向迹的含义。** 用 (379) 的 $j_*$、(375) 的 $w=w_{\rm kin}$，写
$\Omega^2=a-2\cos\theta,\ v=\sin\theta/\Omega>0$ 于 $0<\theta<\pi$。左面定义
$$
 E_L=t_L-j_*/w,\qquad O_L=j_*/v .
 \tag{394}
$$
这两个值由两个独立的微观二点读数支持。事实上 (393) 分别是
$$
 \begin{aligned}
 \lim D_m^P(j)&=-2\int_0^\pi\sin(m\theta)\sin\theta\ E_L\,d\theta/\pi,\\
 \lim D_m^Z(j)&= 2\int_0^\pi\cos(m\theta)\ v O_L\,d\theta/\pi .
 \end{aligned} \tag{395}
$$
第一行用正弦基将 $L_c$ 化为乘 $a+2-4\cos\theta$，第二行用和差公式，也含 $m=0$。按 (378) 或 (387) 的有界版本，$\sin\theta\,E_L$ 和 $O_L$ 均平方可积。正弦和余弦测试分别唯一识别这两个传播读数的加权值。

说明方向归一化。单位能量的右行实谐波取 $q_i=(\sqrt2/\Omega)\cos(i\theta-\Omega t+\phi)$，均匀平均相位 $\phi$，则 $pp$ 读数为 $\cos((i-j)\theta)$，$pq$ 为 $\sin((i-j)\theta)/\Omega$。左行只改变后一式符号。半边波数用概率测度时，右、左两支各带一半权。因此偶、奇强度 $E,O$ 在上述同中心差中的读数恰为 (395)。这一步只校准观测量。实际极限由 (388)–(393) 给出，未假定微观协方差对角化为独立谐波。

令 $H_+=E_L+O_L$ 向右进入板，$H_-=E_L-O_L$ 向左返回热浴。由 (375)、(394) 得
$$
 \boxed{\quad H_+=R H_-+(1-R)t_L,\qquad
          v(H_+-H_-)/2=j_* .\quad} \tag{396}
$$
右面用镜像和温差变号，若仍取全板向右为正，$E_R=-E_L,\ O_R=O_L$，于是有相反入射方向和 $t_R$ 的同一反射式。这里 $R$ 恰为 (257) 的原反射率。对真实有限板先取 DC 后，端面条件已在 (395) 的通量测试中得到。具体说，$vH_\pm$ 有平方可积的代表，(396) 可先乘 $v$ 再读，除去零测的掠射点后也逐点几乎处处成立。没有断言无权的全 Wigner 迹强收敛，也没有排除对这些测试不可见的掠射集中。

## 4. 对整个板求和，保留准确的四次项

以下专取 $m\ge1$。对 (391) 的 $P$ 式在 $1\le j\le n-m-1$ 求和。由于 $P$ 对称且左右反射变号，$D_m^P(n-m)=-D_m^P(1)$。两个指标都在内部，所有摩擦项消失。因此
$$
 2D_m^P(1)=\sum_{j=1}^{n-m-1}
     \big(\epsilon C_P+\mathcal E_P\big)_{j+m,j}.
 \tag{397}
$$
这一步穿过全板，未在某个短距离截断力。对 $Z$ 作同样全板求和只给反射相消，故此处必须用 $P$。

可以把 (397) 中整个 $C_P$ 换成一个明确的四次 Wick 式。取辅助的法向无限、横向同一周期的谐柱，刚度为 $K_\infty+3\epsilon c I$，$c$ 为其单点位置方差。此标量方程的右侧为正、连续、非增且至多一，因此有唯一 $0<c\le1$。记
$K_h=K+3\epsilon c I,\ \chi_i=q_i^3-3c q_i$。
对于两个不同的内部物理点，
$$
 \begin{aligned}
 W_{ij}&=(K_hq)_i\chi_j-\chi_i(K_hq)_j\\
 &=F_i q_j^3-q_i^3 F_j-3c(F_i q_j-q_i F_j).
 \end{aligned} \tag{398}
$$
这里 $i,j$ 都不是端层，故 $K_h$ 的这两行与辅助柱相同。柱上 $(K_h q)_i$ 与 $q_j$ 的协方差为零，单点三次已 Wick 中心化，所以 (398) 只有柱的四次 Wick 项。这个名称用于指定多项式，所有配对仍在真实 Gibbs 下。没有声称它与真实 Gibbs 二次空间正交。

由 (388)，内部 $(Y-Y^T)_{ij}=-(B_e-B_e^T)_{ij}$。在真实 DC 中这一项**逐点为零**。在穿越记录中它是另一个明确的二次误差。因而令 $\mathcal W$ 表示矩阵 $W$，有
$$
 2D_m^P(1)=
 \epsilon\sum_{j=1}^{n-m-1}[\mathcal W]_{U,j+m,j}
 +\sum_{j=1}^{n-m-1}
    (\mathcal E_P-3\epsilon c(B_e-B_e^T))_{j+m,j}.
 \tag{399}
$$
$[\mathcal W]_U$ 表示先在物理坐标对每个矩阵元取 $\mathbb E_\mu[U W_{ij}]$，再取横模。第二个和的横向卷积配对在系数绝对和至多一时为 $O(\delta)$，常数与间距无关。证明是将它写成 $D^{-1}\langle e,p^T H q\rangle$，有限板矩阵 $H$ 的算子范数有一致界。独立标准动量和真实位置协方差界给 $\|p^THq\|\le C\sqrt{nD}$，代 (386) 即得。若对多个间距同时用系数总绝对和至多一的卷积，同一证明不付间距数。这是整个长度上的误差估计。

## 5. 只需一个给定的全板读数

令 $M_n'=\lfloor\sqrt{\log(n+2)}\rfloor$，用 (372) 后的有限和
$$
 \beta^{[n]}=\sum_{k=0}^{M_n'}(9I-L_c)^k e_1/9^{k+1}.
$$
它在横向是实对称卷积，全部间距和横位移的系数绝对和至多一。以下简记 $\beta_m^{[n]}(x-y)$ 为其中第 $m$ 个核。构造一个标量位置多项式
$$
 \mathcal B_n(q)=\sum_{m\ge1}\sum_{j=1}^{n-m-1}
       \sum_{x,y\ {\rm transverse}}\!
       \beta_m^{[n]}(x-y)\,
       W_{(j+m,x),(j,y)} .
 \tag{400}
$$
这里没有再除面积，$\int_n$ 对矩阵的归一迹才带 $1/D$。$\mathcal B_n$ 关于左右交换为奇，均值零，且
$\|\mathcal B_n\|\le C\sqrt{nD}$。为见此，对每个位置求导后，各局部单项系数绝对和一致有界，由固定单点矩和 Hölder 得梯度平方期望 $O(nD)$，再用强凸方差界。

对 (386) 的两种真实响应同时有
$$
 \boxed{\displaystyle
 G[U]=C_{\rm free}+
       \frac{\epsilon}{2D}\langle U,\mathcal B_n\rangle
       +O(\delta)+o_n(1).}
 \tag{401}
$$
这里 $o_n(1)$ 对 $B\ge1$ 一致。以下核算增长间距与源投影，避免仅用固定 $m$ 的弱收敛来换和。

令 $A^x_j=t_L{\bf1}_{j=0}-P_{0j}$，$Q^x_j=-Z_{0j}$，上标表示 (387) 的面槽 $x$。由面分部，这两行分别给 (377) 对动量和位置的有限板配对。其横模与层的联合平方范数一致有界，方法与 (378) 相同，直接用有限板协方差上界和 (387) 即可。在所用的 $1\le m<n$ 范围，由 $j=0$ 的 (391) 和 (388) 得
$$
 D_m^P(1)=-t_L{\bf1}_{m=1}
          +(d A^x)_m+(K Q^x)_m
          -(\epsilon C_P+\mathcal E_P)_{m0}.
 \tag{402}
$$
最后一项与 $\beta^{[n]}$ 配对后为 $o_n(1)$，由 (390) 和 (386) 支付。取 (371) 的试探，选
$A=e_0-d^*\beta^{[n]},\ c_0=-\beta_1^{[n]}$。此处 $c_0$ 仅为 (370) 的端点参数。由 (387) 和左右反对称性，
$$
 \int_n\!\left[
 \langle e_0-d^*\beta^{[n]}, A^x\rangle
 -\langle K(0,\beta^{[n]}), Q^x\rangle\right]=o_n(1).
$$
这里把 (370) 的行换成 $K(0,\beta^{[n]})$ 只付 $O((8/9)^{M_n'})$。因 $\int_n A^x_0=G[U]$ 且
$t_L\int_n\beta_1^{[n]}\to C_{\rm free}$，(402) 的加权和等于 $G[U]-C_{\rm free}+o_n(1)$。另一方面 (399) 的同一加权和正好读 (400) 及 $O(\delta)$。这就证明 (401)，包括 $1/2$ 的左右端因子。

## 6. 已识别的有限记录与还需排除的返回

用 (1)、(233)、(260) 处理 (401) 的有限记录，得到
$$
 \lim_{B\to\infty}\limsup_n
 \left|\frac{\epsilon}{2D}\langle U_{n,B},\mathcal B_n\rangle
       -(G_\ell^{\rm kin}(0+)-C_{\rm free})\right|=0 .
 \tag{403}
$$
在预定输运端，这一数值有直接的碰撞意义。令 $E,O$ 为 (256)–(259) 在零宽度的偶、奇解。因
$v\partial_x E=-A_-O$ 且 $E_R=-E_L$，故
$2v E_L=\int_0^\ell A_- O\,dx$。由端面条件，
$$
 G_\ell^{\rm kin}(0+)-C_{\rm free}
 =-\int w E_L\,dk
 =-\int \frac{\Omega\sin\theta}{a+2-4\cos\theta}
                 \int_0^\ell (A_- O)(x,k)\,dx\,dk .
 \tag{404}
$$
$dk$ 仍取半边概率归一，方向奇部在正速度一侧读取。这里使用原算子，未由微观读数拟合系数。

最后代回真实有限板先取的直流。由 (401)、(403) 精确得到
$$
 \boxed{\displaystyle
 \limsup_n |G_n^{\rm prep}-G_\ell^{\rm kin}(0+)|
 =\lim_{B\to\infty}\limsup_n
     \left|\frac{\epsilon}{2D}
        \langle U_n-U_{n,B},\mathcal B_n\rangle\right| .}
 \tag{405}
$$
外极限由上述误差比较存在。令 $b_n^{(4)}=\mathcal B_n/\sqrt{nD}$。按 (329)、(366) 的强收敛积分，右侧内部带号量也等于
$$
 \frac{\epsilon n}{2}\langle\Theta(u_0-v_B),b_n^{(4)}\rangle
 =\frac{\epsilon}{2D}\int_0^\infty\!\min\{s/(Bn),1\}
       \langle\sigma,P_s\mathcal B_n\rangle\,ds .
 \tag{406}
$$
第二个等号用反演，$\mathcal B_n$ 对动量为偶。尽管 $b_n^{(4)}$ 有一致范数，系数 $\epsilon n$ 与 $1/\epsilon$ 同阶。要靠 (405) 接合，须消去这个特定回配在 $\epsilon$ 阶上的额外贡献。单有无尺度的弱收敛仍不够。

**正确性范围。** 方向识别使用带通量权的真实两点测试。式 (397)–(401) 对穿过整块板的求和成立，没有把近面 $H_m$ 误差乘到板厚量级。辅助谐柱只规定 Wick 多项式。未使用全局密度转移，未假定非零温差下已存在稳态。

**对主线的作用。** (396) 给出所需的两端反射率和方向归一，(400)–(404) 隔离出实际累积四次力并识别其穿越记录极限。相比 (382)，不再需要单独推定端面入射律，也不再需要为原标量目标分别识别全部层和波数的体分布。下一步直接估计 (406) 的额外长时回配，保留真实次数下降和返回。异温侧 (299) 仍独立开放。


## 7. 独立的有限板代数核对

[整数脚本](../scripts/check_dc_traces.py)检验了 $M=3,\ n=2,3,5,8,12$，每个厚度取 $\epsilon=0,1$。为使有限记录误差的符号也能检出，脚本用一组整数相点上的带号取值泛函代替 $U$ 的配对，横向按对称群求和，左右取差。从原生成元在二次上的作用独立计算 $e[\varphi]=\langle\sigma,\varphi\rangle+U[L\varphi]$，保留通常非零的误差。逐矩阵元核对 (388)、(391)、(398)、(399) 和 (402)。在 (398) 的恒等式中可任取同一 $c$，脚本选 $3c=2$ 以全程使用整数。计算使用有符号 64 位整数，输入绝对值至多二，每次群和只有 36 个横向变换及其左右反射，直接由有界度刚度各行绝对和至多 13、板长至多 12 可将所有中间量界在 $10^{12}$ 内。

[十组输出](../scripts/round36_dc_traces.json)共核对 692 个层差分块和 50 个全板和，全部相等。该项检验层号、方向和误差符号。带号点值泛函没有被用作真实动力学数据。
