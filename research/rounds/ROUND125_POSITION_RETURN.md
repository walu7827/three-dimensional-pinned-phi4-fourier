# R125　原轨道如何读出位置角向返回，以及同浴首项中消失的通道

[R124](ROUND124_LOCAL_RESISTANCE.md) 的位置力 $\Phi$ 在每个两点条件势能壳上均值为零。这里区分两个传播。真实原轨道上该力的零频自配对一致有界；正交传播多出一个非负项，其分子可用原轨道测量。这个区别使我们能直接处理实际热浴响应。本轮在所有时长删去它的线性 Hartree 读数至 $O(\epsilon)$，并在一次真正的力插入中精确消去一个逐板直流项。另对原开板穿越时间的重复横波数给出维数增益。

## 1. 正交传播多出的电阻只有一个物理读数

记 $U_z=(T+z)^{-1}$ 为完整开板，$N_{fg}(z)=\langle f,U_zg\rangle$。$f,g$ 为动量偶的实观测时，动量反演使 $N_{fg}=N_{gf}$，这个双线性型为正半定。$Q$ 去掉内层储能 $\mathcal F$ 与内截面流，$\mathcal M^Q_{fg}$ 为 [R121](ROUND121_SECTION_REMAINDER.md) 的压缩逆配对。$R$ 只去掉 $\mathcal F\oplus T\mathcal F$，其余被去掉的方向是共同通量 $u$。$e$ 是 (2857) 的靠面储能，$b=\sigma/M$。对任意 $f,g\in Q$ 的偶多项式，在每板先取零宽，
$$
 \boxed{\quad \mathcal M^Q_{fg}(0)=N_{fg}(0)+
       \frac{k_f k_g}{G_n^{\rm dc}},\qquad
       k_f=\langle f,e\rangle-N_{fb}(0).\quad}                     \tag{2907}
$$
具体地 $L_z=(RT|_R+z)^{-1}$。删除 $u$ 后的附加项是
$-\langle f,L_z u\rangle\langle u,L_z g\rangle/\langle u,L_z u\rangle$，因 $u$ 奇，第二个分子是 $-\langle g,L_z u\rangle$，故取正号。在零端先删 $\mathcal F,T\mathcal F$ 不改 $f,g,b$ 之间的配对：对任一储能 $a$，$\langle Ta,U_0 f\rangle=-\langle a,f\rangle=0$，$U_0Ta=a$。从 $U_0 f$ 减去它在 $\mathcal F$ 中的分量就给压缩的解，与测试的配对不变。固定板如有域疑问，使用 [R123 (2887) 后](ROUND123_HARMONIC_RESISTANCE.md) 已可逆的有限块和 (309) 的多项式极限。最后 $L_z u=e-L_zb-zL_ze$、$\langle u,L_0u\rangle=G_n^{\rm dc}>0$。此处没有假设电导下界随尺寸一致。取 $f=g=b$ 给 $\mathcal M^Q_b(0)=1/2$；取 $f=g=\psi$ 给 $1/G_n^{\rm dc}$，后者完整动力学的自配对恰为零。

以下取 R124 的真实 $\Phi=\Phi_V$，用同横点最近邻核或 R123 整个 Neumann 核（两面行列置零）。两者体内延伸的绝对行和一致有界。$\langle B(V),e\rangle=0$ 由两个不同内点动量给出。$TY=\Phi-B(V)$，$Y$ 奇、面梯度为零且对各截面流正交，故 $\langle TY,e\rangle=\langle Y,T_R^*e\rangle=0$。另外 $N_{TY,b}(0)=-\langle Y,b\rangle=0$。由 [R102 (2546)–(2547)](ROUND102_ANGULAR_RETURN.md) 在完整逆里的能量界及 (2900) 的同一无面原像，
$$
 \sup_{0\le nz\le1} N_{\Phi\Phi}(z)\le C_\ell,\qquad
 \mathcal M_\Phi^Q(0)=N_{\Phi\Phi}(0)+
                         \frac{N_{\Phi b}(0)^2}{G_n^{\rm dc}} .
                                                                     \tag{2908}
$$
因此可能发散的部分只来自与浴热的混合读数。对最近邻单位核，如果某列 $G_n^{\rm dc}\to0$，必有 $N_{\Phi b}(0)=-1/2+O(\sqrt{G_n^{\rm dc}})$：在 (2890) 的 $B(V)+\psi/2$ 上用 (2907)，得 $|k_{B(V)}-1/2|\le C\sqrt{G_n^{\rm dc}}$。

对完整 Neumann 核，还能按真实电导大小提高误差精度。记 $d_n$ 为 (2881) 的静态截面重叠、$\xi_n=\sqrt{\mathcal M_E^Q(0)}=o(1)$，$E=d_n\psi+w+B(V)$ 为 (2885) 的偶误差。对任一偶源有 $|k_E|\le \xi_n\sqrt{G_n^{\rm dc}}$。又 $k_\psi=-1$，$k_w=G_n^{\rm dc}$：$w=AX$、$\langle\psi,X\rangle=-1$ 使 $T_R X=w+u$，于是 $T_R^*\Theta X=w-u$，与 $L_z u$ 配对取零宽即得（固定板聚散配对由相同有限块极限控制）。因而
$$
 \left|G_n^{\rm dc}-d_n-N_{\Phi b}(0)\right|
       \le \xi_n\sqrt{G_n^{\rm dc}} .                              \tag{2909}
$$
这是直接作用于原轨道带号响应的误差。在电导很小的板上，仍保留平方根因子。$d_n\to C_{\rm free}$，未从此式推出真实电导保持正下界。

## 2. 只改变两点在同一势能壳上的相位

(2901) 把 $\Phi$ 写成 $\epsilon/(2M)$ 乘逐点对的 $Z_{ij}$ 之和。对每一对，$X_0$ 从真实 Gibbs 取，给定其余位置、全部动量和该对的条件势能，从精确条件律独立抽取另一点，记整板为 $X_0'$。从两者出发使用**同一**两面噪声的原动力学。令 $Z,Z'$ 是该对两个起点的值。对任一 $t\ge0$，
$$
 \langle\Phi,e^{-tT}b\rangle
 =\frac{\epsilon}{4M}\sum_{i>_1j}
      \mathbb E[(Z-Z')\{b(X_t)-b(X'_t)\}].                         \tag{2910}
$$
两个起点交换对称，交叉项在给定条件及未来噪声后由壳均值零消失。两起点的**总物理能量也精确相同**。积分至无穷得到 (2908) 的原过程分子，再平方；有限总和和时间积分的正当性按每板 (309)。无须模拟 $Q$ 的非 Markov 半群。采样时以条件势的极小点为极心，先均匀提议角，再以 $6/\dot\theta$ 接受，其中 $\dot\theta$ 是 (2901) 的辅助旋转角速度；径向单调确定该角的壳半径。这是按曲线时间的条件律，只用于非面点且 $M\ge3$。

## 3. 整个线性浴响应在所有时长上的绝对费用

取真实 $\Sigma=\mu qq^\top$、$N_3=\mu[q^{\circ3}q^\top]$ 和 (2897) 的 $W$。$V$ 取 §1 的两类核，$g=Vq^{\circ3}-Wq$。位置散度分部给
$$
 L_2:=\mu[\Phi\,qq^\top]=\epsilon(B+B^\top)/(2M),\qquad
 B=VN_3-W\Sigma,\qquad \|L_2\|_1\le C\epsilon M .                 \tag{2911}
$$
$\|\cdot\|_1$ 此处是迹范数。下面给出少掉一个板长的理由。在三向周期的同尺寸、同 $\epsilon$ 板上延伸同样的卷积，把 $\lambda$ 解为所有周期键上的常数（周期 Gram 仍由 (2898) 的内部估计严格对角占优）。$\Sigma,N_3$ 是对称偶卷积，后者由平移及反演得对称；和 $V,W$ 对易。因此周期的 $B+B^\top$ **严格为零**，无需将 $\epsilon$ 取零。

给出可求和的边界比较。周期末键强度从零插到一。相隔 $\rho$ 的单点奇多项式协方差按 [R7 (58)](ROUND7_STATIC_GIBBS.md) 的强凸热流证明受 $Ce^{-c\rho}$ 控制，距离取公共周期图距。原矩与周期值的差同时至多 $C(e^{-c d(i)}+e^{-c d(j)})$，$d$ 为到自由面的层距：对 $q_iq_j$ 或 $q_i^3q_j$ 与末键势求协方差，梯度只落在 $i,j$，逐点用同一带质量热核和有界局部矩，向全末面求和仍指数小。将两界取几何平均，并用 $|d(i)-d(j)|\le\rho$，减小指数即可得 $Ce^{-c'\rho-c'd(i)}$。在求 $v_j$ 的有界行和里也可如此比较。Neumann 核有一致的指数加权行和，由 (372) 的邻接级数取充分小指数即得，包括面行列的删去和轴向周期接缝。对 (2897) 的方程将周期常量限制到内键，再用 (2898) 指数逆，得到 $|\lambda_j-\lambda_{\rm per}|\le C e^{-cd(j)}$。这些估计在真实耦合本身成立。乘积 $B+B^\top$ 的逐点绝对和因此至多 $CM^2$（卷积可再减小指数），这也控制迹范数。只用 $O(\epsilon)$ 的逐点替换误差不够。

设 $E(t)$ 为任一正刚度在固定上下界之间的线性板传播，只有原两面摩擦，$Y(t)$ 为其从初位置到面动量的块。初始位置仍取**真实** Gibbs，初始高斯动量和以后噪声独立。$\mu\Phi=0$ 给 $N^H(t)=\langle\Phi,P_t^H b\rangle=\operatorname{tr}(\eta Y(t)L_2Y(t)^\top)/(2M)$，$\eta$ 左正右负。两面耗散给 $\int_0^\infty Y^\top Y\,dt\le K_H/2$，故
$$
 \int_0^\infty |N^H(t)|\,dt\le C\epsilon .                        \tag{2912}
$$
即使面符号逐点随时间更换但绝对值不超过一，同一估计仍成立。结合 (2909)，真实逐板接合等价于全时间带号差 $\int_0^\infty\langle\Phi,(P_t-P_t^H)b\rangle dt\to G_\ell-C_{\rm free}$。线性参考不改变实际初始分布，也未假定非线性尾部可积常数在板间一致。

## 4. 同浴一次力插入的二次部分在逐板 DC 精确为零

现在专取 $C_H=K_H^{-1}$、$c_i=(C_H)_{ii}$、$K_H=K_0+3\epsilon\operatorname{diag}c$。以 $K_Hq+\lambda\epsilon(q^{\circ3}-3c q)$ 插值，初值仍为真 Gibbs，$f=\Phi$ 固定。以下为先在有限时长求导后所得的**一次插入项**。令 $\tau=t-s$、$x=E_{q_iq}(s)q_0,\ y=E_{p_aq}(t)q_0$，$i$ 为任意格点、$a$ 为浴面点，$U_{ai}(\tau)=E_{p_ap_i}(\tau)$、$V_{ia}(\tau)=E_{q_ip_a}(\tau)$。真实带号响应在 $\lambda=0$ 的导数为
$$
 -\frac{\epsilon}{M}\sum_{a,i}\eta_a\int_0^t U_{ai}(\tau)
 \left\{\mu[f:yx^3:_H]-3 V_{ia}(\tau)\,\mu[f x^2]\right\}\,ds .
                                                                     \tag{2913}
$$
Wick 冒号只按初位置的参考协方差 $C_H$ 写出多项式，括号外的积分一直用 $\mu$。证明按 (2904) 对热浴平方动量求导。给定 $q_0$ 后 $q_i^H(s),p_a^H(t)$ 的其余部分联合高斯，条件均值为 $x,y$。若把 $q_0$ 也取参考协方差，则在平衡下 $\operatorname{Cov}_H(p_a^H(t),q_i^H(s))=(E_{pq}(\tau)C_H)_{ai}=-V_{ia}(\tau)$，最后用动量反演。对 $p_a^H(t)[(q_i^H(s))^3-3c_iq_i^H(s)]$ 作条件高斯收缩即得 (2913)，常数与 $f$ 配对为零。固定时可微及矩控制见 R124 (2904)。

因 $U_{ai}=U_{ia}=\partial_\tau V_{ia}$，二次项是一个**末段时间导数**。若将它对 $t$ 作 $e^{-zt}$ 积分，其值为
$$
 \frac{3\epsilon z}{2M}\sum_{a,i}\eta_a
 \int_0^\infty e^{-z\tau} V_{ia}(\tau)^2d\tau
 \int_0^\infty e^{-zs}\mu[f\,x_i(s)^2]ds .                         \tag{2914}
$$
固定板 $z=0$ 时逐 $a,i$ 恰为零，因为 $V_{ia}(0)=V_{ia}(\infty)=0$，开板稳定性按 [R101](ROUND101_SLOW_DRIFT.md) 的逐层论证。在全部 $z>0$ 上绝对值至多 $C\epsilon^2$。的确 $\sup_i\sum_a\int V_{ia}^2\le C$，由上述反演对初位置 $C_He_i$ 用能量耗散；而 $\sum_i|\mu[f x_i(s)^2]|\le C\|L_2\|_1$ 由线性传播的一致能量界。对于 $w(t/n)$ 的平滑带号中窗，只要 $w$ 紧支且导数有界，将导数移到 $w((s+\tau)/n)$，付 $O(1/n)$，$s$ 长度 $O(n)$，仍为 $O_w(\epsilon^2)$。零端说的是这个可逐板积分的系数，未将整个非线性 DC 对耦合的导数与极限交换。

## 5. 原开板首阶四线项中重复横波数的代价

对同一 $x,y$，令 $D=\Sigma-C_H$（本节横截面积另记 $D_\perp=M^2$），则
$$
 \mu[f:yx^3:_H]
 =\operatorname{Cum}_\mu(f,y,x,x,x)
       +3\mu[f yx]\,D(x,x)+3\mu[f x^2]\,D(y,x).                    \tag{2915}
$$
$D(x,y)$ 表示在这两个线性形式上测协方差差。由整体变号对称性和 $f$ 居中，矩与累积量的分拆只有上述三类。按 [R122 (2879) 后](ROUND122_CONTACT_RESISTANCE.md) 的不加条件版，$\|D\|\le C\epsilon^2$，包括用自洽而非真实方差作 Hartree 时的 $O(\epsilon^3)$ 刚度差。

在 (2913) 以 $w(t/n)$ 作时间积分，支撑 $t\le C_w n$。给定 $s$，先将 $\tau$ 和所有浴点合起来。定义
$$
 H_s=\int_0^\infty w((s+\tau)/n)\,E(\tau)^\top
           P_{p_F}^\top\eta P_{p_F}E(\tau)\,d\tau,\quad
 X_s=P_q E(s)P_q^\top,\quad Y_s=P_p H_s E(s)P_q^\top .
 \tag{2916}
$$
$P_q,P_p,P_{p_F}$ 为相空间坐标读取。因 $E(t)=E(\tau)E(s)$，积分后的四腿测试为 $\sum_i (Y_s)_{i,\bullet}\otimes (X_s)_{i,\bullet}^{\otimes3}$，外乘 $-\epsilon/M$。耗散给 $\|H_s\|+\|Y_s\|+\|X_s\|\le C_w$。用 $\sum_i|(Y_s L_2 X_s^\top)_{ii}|\le C_w\|L_2\|_1$ 和 $\sup_i|(X_s D X_s^\top)_{ii}|\le C_w\|D\|$，交换 $Y_s$ 落在哪一对也一样，得到 (2915) 两个协方差差项的**合计绝对费用**至多 $C_w n\epsilon^4=O_{\ell,w}(n^{-1})$。这是穿板时间结论，未将该时间长度替换成无穷。

对剩下的连通项，取单位正交横向 Fourier 变换。四腿横波数总和为零。若在总和约束外施加 $c=1$ 或 $2$ 个重复标签条件，使合法四元组至多 $C D_\perp^{3-c}$ 个（例如第一、二腿相同，或前三腿相同），则在完整开板上这个子和满足
$$
 |\text{该组标签对连通一次插入中窗的贡献}|
       \le C_{w,\ell}\, n / D_\perp^{\,c}.                         \tag{2917}
$$
这里保留真实 Gibbs 的五变量联合累积量，未冻结法向，也未截去热浴反射。给出两个端点的归一。由 R7 (58) 的固定次数聚类，$\Phi$ 是 $\epsilon/M$ 乘逐点的有限次数多项式之和，系数按各腿距离指数可和。因此固定四个法向层，在横向 Fourier 变换后的连通张量元不超过 $C\epsilon M^{-3}e^{-c_1\operatorname{diam}_1}$。具体地，累积量的展开把属于同一局部乘积的因子并为一个组，保留连接各组的分拆；原多项式的各点间距若大，核系数本身指数衰减。固定一个横向原点后，其余相对位置可绝对求和，剩下 $M^2$ 次平移、四次 Fourier 归一 $M^{-4}$ 和原 $\epsilon/M$。允许的标签子空间内，其张量平方范数至多 $C\epsilon^2 n D_\perp^{-c}$。

在 (2916) 读取端，固定四个标签的法向张量范数至多 $C_w\sqrt n/D_\perp$：单点四腿相遇的层号张量为 $\sum_j e_j^{\otimes4}$，范数 $\sqrt{n+1}$；每条腿的横模块的法向算子范数有界，单点横向收缩另付 $1/D_\perp$。于是该子空间全部读取张量的范数至多 $C_w\sqrt{nD_\perp^{1-c}}$。两端 Cauchy 后再乘 $\epsilon/M$ 和 $O(n)$ 的 $s$ 时长，得 $C_w \epsilon^2 n^2 D_\perp^{-c}$，即 (2917)。该界控制的是指定的第一次力插入；不能据它删除真实轨道的任意多次重复散射。

## 6. 将最后一段谐传播完全积掉，保留全部真实返回

实际 $\lambda=1$ 的零频式也可只用一个明确的末端观测。令 $H_\infty$ 为 (2916) 的全时长无权矩阵（此时与 $s$ 无关），$\chi_i=q_i^3-3c_i q_i$。设
$$
 B_H=(X^\top H_\infty X-\mu_H[X^\top H_\infty X])/(2M),
 \qquad Z_H=\frac{\epsilon}{M}\sum_i\chi_i (P_p H_\infty X)_i ,
 \qquad T B_H=b+Z_H .                                               \tag{2918}
$$
这里 $X=(q,p)$。由固定板线性稳定性 $T_H B_H=b$，再加真实势给出的 $\epsilon\chi\cdot\nabla_p B_H$。$\|H_\infty\|\le C$，$\mu Z_H=0$。$\|Z_H\|\le C\epsilon\sqrt n$：对居中式用真实 Gibbs Poincaré，梯度中 $\operatorname{diag}(3q_i^2-3c_i)(P_p H_\infty X)$ 的各个分量二范数一致有界（行二范数有界，强凸方差及线性形式的四矩界）；其余项以 $\|H_\infty\|$ 及 $\mu\sum\chi_i^2\le C(n+1)M^2$ 支付。$\mu_H[q_i(P_pH_\infty X)_i]=-\sum_a\eta_a\int U_{ai}V_{ia}=0$ 对每个 $i$ 成立，故 $Z_H$ 在参考态是纯四次 Wick 式。这也由 [R108 (2651)、(2658)](ROUND108_AXIAL_RETURN.md) 从谐板热源得到，此处用最后一段的逐点导数恢复，并将它接到两点壳的测量端。真实长时传播仍使用真 Gibbs，不假设它保持参考 Wick 阶。

固定板用 $U_0 T B_H=B_H-\mu B_H$ 的居中版本，$\langle\Phi,B_H\rangle=\int N^H(t)dt$。由 (2909)、(2912) 得完整核的原电导关系
$$
 \left|G_n^{\rm dc}-d_n+\langle\Phi,U_0 Z_H\rangle\right|
 \le C\epsilon+\xi_n\sqrt{G_n^{\rm dc}} .                          \tag{2919}
$$
在 (2910) 中把末端 $b$ 换成 $Z_H$，积分至无穷，就得到这里的带号混合配对。左测量端只保留两点条件势能壳的相位差，右端热浴的所有末段谐传递已收进有界的已知矩阵。任意有限区间 $[a,b_1]$ 上同样有 $\int_a^{b_1}\langle\Phi,P_t(b+Z_H)\rangle dt=\langle\Phi,(P_a-P_{b_1})B_H\rangle$。两条等能量轨道作差后，Itô 鞅为 $\sqrt2/M$ 乘两态差经 $P_{p_F}H_\infty$ 投到同一噪声的随机积分。中间时间段使用完整原过程，包括任意多次再碰撞。仍须证明该配对趋于 $C_{\rm free}-G_\ell$，不能用固定板可积或 (2917) 的单次估计替代。

## 7. 有限核对

[真实单列多项式矩阵](../scripts/check_angular_dc.py)及[输出](../scripts/round125_angular_dc.json)同时向实际生成元、储能压缩、截面压缩送入位置、面热及通量加速度三个源，比较整张 DC 矩阵的 (2907)；另测三个正宽。两种求积及留出板均通过。低阶模型的位置项接近零，另两个源给非平凡的加号和分母检查。R121 原程序的默认输出保持逐字节不变。

[实际位置求积与谐传播](../scripts/check_shell_wick.py)及[输出](../scripts/round125_shell_wick.json)在三组单列配置以条件高斯矩直接核对 (2913)、(2915)，另用独立 Lyapunov 方程核对 (2914) 的零端和两个正宽。最大代数误差小于 $5\times10^{-16}$，四次项、二次项和协方差差在有限非等时时刻可分别非零。[开板横波数计算](../scripts/check_open_angular_labels.py)及[输出](../scripts/round125_open_angular_labels.json)以谐高斯初始矩为单独的代数测试，在四组真实自由端线性传播中分别按格点和按横模计算四线收缩，保留重复标签子和。该程序没有用高斯初值代替 (2917) 证明的真累积量。

[三维等能量配对轨道](../scripts/check_shell_heat_returns.py)及[输出](../scripts/round125_shell_heat_returns.json)对 $(n,M)=(6,3),(8,3),(8,4)$ 各用 512 个独立起点估计静态系数，再用 128 对留出轨道。每对共用全部初动量、其余位置和两面噪声，只独立重抽同一条件势能壳的两点相位，最大初始能量差低于 $1.3\times10^{-14}$。以同浴线性板、原板及两个低强度插值比较物理时间 $n/2$ 到 $n$ 的带号热响应。例 $(8,3)$ 板细步的原减谐读数为 $0.000062\pm0.000774$，首变分为 $0.000263\pm0.000826$（一个样本标准误），不足以据此判断符号或 DC。两条路径另直接读取 (2918) 的四次末端及有限区间恒等式。共用 OU 增量使浴更新中的二次噪声差精确相消，保留条件均值为零的一次差；步长减半后三组路径恒等式的均方根误差由 $.00613$–$.00896$ 降至 $.00325$–$.00456$。四项程序均重跑并逐字节核对。

**当前关口。** 最近邻位置力在完整轨道上的零频自配对已一致有界；可能发散的电阻只由它与原面热的带号响应反馈。完整核须在 (2919) 的真实两点相位差与四次热源之间控制极晚返回。下一步直接检验这个双端观测在超出穿板窗后的非线性回传，保留尚未支付的不同横波数与多次返回。未改变两个浴、原电流、面积归一及极限次序。未独立复核所有上游证明，未运行 Lean 或 CI。
