# R136　逐板直流中哪些短传播可以删去

取 [R135](ROUND135_MIXED_HEAT.md) 的原三维板、真实 Gibbs 内积、$b=\sigma/M$、两面 Langevin 浴及动量反演 $\Theta$。保持温差导数、逐板直流、$M\asymp n,\ n\epsilon^2\to\ell>0$、最后 $\ell\to\infty$ 的次序。[R94 (2360)](ROUND94_RETURN.md) 已处理时间记录的极晚端。下面的“年龄”是一个二次输入发射四次涨落之前的传播时间。它与整个净热记录时长不同。

## 1. 在完整零频返回的两端同时扣除一个已知输入

先取 $S=S_d$、$A=\Pi_2 S\Pi_2$、$U=(1-\Pi_2)S\Pi_2$，与 [R135 (3042)、(3046)](ROUND135_MIXED_HEAT.md) 相同。记 $R=(S+0)^{-1}$ 在所用居中多项式源上的逐板 Poisson 解，$x=A^\dagger b,\ u=Ux$，设 $q_S(v)=\langle\Theta v,Rv\rangle$。有限维低块的零特征空间是约化的，由耗散知 $b=\partial^*h_b$ 与其正交，故 $Ax=b$。只用实内积，反演互易给 $q_S$ 的对称极化。若 $v$ 属纯四次，则
$$
 Ru=x-Rb,\quad m_S(0)=m_A(0)+q_S(u),\qquad
 q_S(u)-q_S(u-v)=-2\langle\Theta v,Rb\rangle-q_S(v).
 \tag{3051}
$$
这是把完整零频解代回 $Sx=b+u$ 后的恒等式。$\Theta x$ 仍为二次，故与 $u,v$ 垂直。核对零宽存在性可从 $z>0$ 开始。对 $C_d=V^*TV$，原居中多项式的固定板 Poisson 界 [R31 (309)](ROUND31_LOW_FREQUENCY.md) 及 [R135 (3045) 后](ROUND135_MIXED_HEAT.md) 的质量变换给强极限；再用 (3043) 的有限秩预解式，有限维中待逆矩阵距单位阵至多 $C\epsilon L_d^2<1$。这个论证也给这里使用的每个固定多项式输入的极限，不要求原生成元在全空间有有界逆。

令 $P_m$ 只读真实纯四次且至少一只动量距浴面不超过 $m$ 层的分量，$d\le m\le\log n,\ L_m=C\exp(Cm)$。则
$$
 \|P_m Rb\|\le C L_m,\quad \|P_m R P_m\|\le C L_m^2,\qquad
 |q_S(u)-q_S(u-v)|\le C(L_m\|v\|+L_m^2\|v\|^2),\quad P_m v=v .
 \tag{3052}
$$
具体地，先在 $Vy$ 用 [R131 (2983)](ROUND131_INTERFACE_HEAT.md) 控制含薄层动量、次数不超过六的投影。$V^{-1}$ 的动量行变换只在二、四次间工作，其余两次变换只加纯位置，故能恢复 $P_m y$，与 (3044) 同理。$\|(C_d-S)y\|\le C\epsilon\|O_d y\|$，(3044) 控制右端，得到 $\|P_m y\|\le C L_m(\|\partial y\|+\|Sy\|)$。对 $y=(S+z)^{-1}b$ 用能量式、$b=\partial^*h_b$、$z\|y\|\le\|b\|$。对源 $P_m f$，改用 $\|\partial y\|^2\le\|f\|\|P_m y\|$，解二次不等式。两界取 $z\downarrow0$ 即得；$P_m$ 与 $\Theta$ 交换。此估计保留中央传播的全部高阶及全部等待。

写 $w(r)=Ue^{-rA}b$。对单个有界区间 $I=[s,s+a]$ 取 $v=P_m\int_I w(r)dr$。$\|v\|\le C\epsilon\min(a,\sqrt a)$ 与起点 $s$ 无关。因为低块收缩、$\|U\|\le C\epsilon$，且从零开始的常源原函数 $y_t$ 满足 $\partial_t\|y_t\|^2/2=\langle h_b,\partial y_t\rangle-\|\partial y_t\|^2\le C$。对短段 $I=[0,\tau],\ \tau=c_1 d$，由 (3049) 有更好的界。取 $d=c\log n$、$m=2d$ 及足够小的 $c$，对于 (3046) 的同一个 $t_0$ 得
$$
 G_n-G_\ell=\mathcal J_{t_0}^{S}-m_A(0)-q_S(u-v)+o(1),
 \qquad \|v\|\le C_\ell\epsilon n^{-\gamma}\quad(I=[0,\tau]).
 \tag{3053}
$$
因而零频中可略去这一段仍含 $\Lambda_m$ 动量的发射。较迟的单个区间只要 $a=o((\epsilon L_m)^{-2})$ 也可用 (3052)。若只取 [R135 (3047)](ROUND135_MIXED_HEAT.md) 的一个横波数选择，则将 $U$ 换成所选顶点，任一区间的范数界多得 $\sqrt\rho$，再投到 $P_m$。精确重用给 $\rho\le C/M^2$，允许 $a=o(M^2/(\epsilon^2L_m^2))$。这里删除的是输入向量对热量的两端贡献，未从生成元中永久删除该顶点。短段的深处动量和长段的完整返回仍在。

## 2. 在原生成元上给出任意年龄权重的动能估计

本节单独用原 $T=-L$，$R_T=(T+0)^{-1}$，$K=\Sigma^{-1}$ 取真实位置协方差的逆。记 $D_F$ 为一粒子两面摩擦矩阵，$D_b$ 为左正右负的面矩阵，$Z=(q,p)$。对实可测 $|g|\le1$ 定义
$$
 A_1=\begin{pmatrix}0&I\\-K&-D_F\end{pmatrix},\quad
 B=\begin{pmatrix}0&0\\0&D_b/M\end{pmatrix},\quad
 X_g=\int_0^\infty g(t)e^{tA_1^\top}B e^{tA_1}\,dt,\quad
 x_g=(Z^\top X_g Z/2)^\circ,\qquad \|X_g\|_{\rm op}\le C/M .
 \tag{3054}
$$
积分的绝对二次型由同一粒子的初始能量除以 $M$ 控制，因为能量导数等于负的浴面动量平方；$K$ 的谱有一致上下界。固定维数上亦给所有矩阵元绝对可积。常权 $g=1$ 的矩阵解 Lyapunov 方程 $A_1^\top X_1+X_1 A_1=-B$（面读数的连续可积平方趋零，由导数有界）。按 [R38 (434)](ROUND38_ZERO_WIDTH.md)，在真实与匹配谐测度中，二次生成元的双线性型及与 $b$ 的配对相等。因此 $\Pi_2 T x_1=b$。真实有限时二次压缩包含不同的 Gram 矩阵，不能用 (3054) 替换其逐时半群。这里的任意 $g$ 仅选择显式零频输入的组成部分。

令 $P=(X_g)_{pp},\ L=(X_g)_{pq},\ \xi_i=q_i^3-(H_1q)_i$，$O_4$ 为真实四次正交投影。对应 $u=Tx_1-b$，有 $\|u\|\le C\epsilon\sqrt{n+1}$。其带权组成 $u_g=\Pi_4 T x_g$ 为
$$
 u_g=\epsilon \sum_{ij}\{P_{ij}p_j\xi_i+L_{ij}O_4(q_i^3 q_j)\}.
 \tag{3055}
$$
用固定阶 Gram、$\|\operatorname{Cov}(\xi)\|\le C$ 及 (3054) 的 Hilbert–Schmidt 界即得总范数。动能项中 $j\in\Lambda_m$ 的部分 $v$ 满足 $\|v\|\le C\epsilon\sqrt{m+1}$，因为仅取 $O((m+1)M^2)$ 列，平方列和至多 $C(m+1)$。对原 $T$，(3051)–(3052) 由同一证明直接成立。若以每对输入至多允许比例 $\rho$ 的三元组标记立方力中的真实纯三次，得
$$
 |q_T(u)-q_T(u-v_{\rm mark})|
 \le C\{\epsilon L_m\sqrt{(m+1)\rho}
          +\epsilon^2 L_m^2(m+1)\rho\}.
 \tag{3056}
$$
先在标记最高有序三槽的系数上按横模求平方，再用 [R128 (2949)](ROUND128_SIX_LINE_RETURN.md) 的真实 Gram 界正交还原，保留原动量 $p_j$。标记取实对称组合，或合并其反射像。未标记时取 $\rho=1$。对 $m=o(\log n),\rho=O(M^{-2})$，误差至多 $n^{-3/2+o(1)}$。年龄权重任取，包含全部年龄、任意区间及任意尾段；中央算子仍是真实 $R_T$。

还可将条件放宽到 $i,j$ 中任一站在 $\Lambda_m$。设 $v$ 为 (3055) 中所有这样的动能项（未标记），只对 $i\in\Lambda_m,j\notin\Lambda_m$ 的有序交叉项求下列和，记为 $\sum'$：
$$
 \phi=-\epsilon\sum' P_{ij}[q_j(q_i^3-H_{1,ii}q_i)]^\circ,\qquad
 e=-\epsilon\sum' P_{ij}p_j\sum_{k\ne i}H_{1,ik}q_k,\qquad
 v-e=T\phi+Y .
 \tag{3057}
$$
$Y$ 收全部 $j\in\Lambda_m$ 项，并减去 $\epsilon\sum' P_{ij}p_i(3q_i^2-H_{1,ii})q_j$，至多四次且只带薄层动量。由 (3036)–(3037) 的矩阵估计及 (3054)，$\|\phi\|+\|Y\|\le C\epsilon\sqrt{m+1},\ \|e\|\le C\epsilon^2\sqrt{m+1}$。$e$ 可能含深处动量，不以其小范数推出小零频费用。记 $k=m+1$，则
$$
 |q_T(u)-q_T(u-v+e)|
 \le C_\ell\epsilon\sqrt k(1+L_m+\sqrt k)+C\epsilon^2 k L_m^2 .
 \tag{3058}
$$
确实 $\Theta T\phi=T^*\phi$，故与 $R_Tu$ 的配对为 $\langle\phi,u\rangle$。$R_Tu=x_1-R_Tb$；$x_1$ 含薄层动量的二次分量由 (3054) 的行列平方和界到 $C\sqrt k$，而 $R_Tb$ 在该薄层动量至多四次的投影受 $CL_m$ 控制。由 $R_T T\phi=\phi$ 及动量奇偶性，$q_T(T\phi)=0$，与 $Y$ 的两种交叉亦为零。最后以 (3052) 的同一估计对含薄层动量的至多四次投影控制 $q_T(Y)$。这给出对两端同时扣除的费用，保留显式二次修正 $e$。

## 3. 常权混合发射在内部的精确符号

对常权 $g=1$ 的 $L,P$，(3054) 的 Lyapunov 方程在 $pp$ 块上给
$$
 L+L^\top=D_F P+P D_F-D_b/M,\qquad
 L_{ij}=-L_{ji}\quad(i,j\text{ 均不在浴面}).
 \tag{3059}
$$
因此 (3055) 的内部纯位置部分只含两站交替差 $L_{ij}O_4(q_i^3q_j-q_j^3q_i)$（每对计一次）。两站位于同一内部层时，横向平移及空间反射交换两站，故该系数精确为零。不同层的项仍可有贡献。对短窗 $g=1_{[0,\tau]}$，内部的对称和是 $(e^{\tau A_1^\top}B e^{\tau A_1})_{pp,ij}$，可与其余年龄抵消；同层消失不逐时成立。

## 4. 逐板直流在同浴 Hartree 点的首个非线性系数

回到真实板的插值族 $F_h=K_H q+h(q^{\circ3}-3\operatorname{diag}(c)q),\ 0\le h\le\epsilon$，其中 $K_H=K_0+3\epsilon\operatorname{diag}(c),\ c_i=(C_H)_{ii},\ C_H=K_H^{-1}$。逐板先取平衡温差导数及直流，再对 $h\downarrow0$ 展开。令 $G_H(K)$ 表示任意所列刚度的同浴谐板电导。$X_H$ 为用 $K_H$ 代入 (3054) 的常权矩阵。以谐 Wick 次序定义
$$
 w=\sum_{ij}\big[(X_H)_{pp,ij}:q_i^3 p_j:_H+
                      (X_H)_{pq,ij}:q_i^3 q_j:_H\big],\qquad
 \Sigma_h^{-1}=K_H-6 h^2 C_H^{\circ3}+O_n(h^3).
 \tag{3060}
$$
(3024) 的分部在实际刚度 $K_H-3h\operatorname{diag}(c)$ 下给精确式 $K_H+3h\operatorname{diag}(\Sigma_{h,ii}-c_i)-h^2\Gamma_h$。Gibbs 倾斜的一阶势与 $\sum_i:q_i^4:_H/4$ 相差常数，与二次式正交，故 $\Sigma'_0=0$，而 $\Gamma_0=6C_H^{\circ3}$。有限板倾斜势有下界，所需有限矩可在零点右侧逐次求导。由此
$$
 G(h)=G_H(K_H)+h^2\Big\{
  D_K G_H(K_H)[-6 C_H^{\circ3}]
   -\langle\Theta w,T_{H,4}^{-1}w\rangle_H\Big\}+O_n(h^3).
 \tag{3061}
$$
导数作用在相同面摩擦和热归一上。证明时先用 (3051)、(3054) 消去整个真实二次块，其电导精确为 $G_H(\Sigma_h^{-1})$。在 $h=0$，最近邻法向弹簧使任何无阻尼谐模在两面消失后逐层为零，故谐漂移稳定；固定尺寸附近 Lyapunov 解光滑。由 (3055) 与多项式 Gram 可逆性，$u_h/h=w+O_n(h)$ 在系数中成立。取谐纯四次 Poisson 解 $r=T_{H,4}^{-1}w$。残差 $u_h/h-T_h r$ 是镜像奇的居中多项式，各系数 $O_n(h)$、最高六次。固定板 R31 (302)–(309) 对此族在 $h$ 接近零时给一致 $L^4\to L^2$ 时间可积界：站点二次钉扎为 $1+3(\epsilon-h)c_i\ge1$，一致有界，高阶导数及局部 Gibbs 矩保持有界，法向变分 (304) 的相邻块仍为单位阵。故 $R_{T_h}(u_h/h)=r+O_{L^2(\mu_h),n}(h)$。配对换回谐平衡仅有 $O_n(h)$，代回得 (3061)。这一步没有将有限时 Taylor 展开逐项积到无穷。$O_n$ 允许依赖整块板，不给 $h=\epsilon\sim n^{-1/2}$ 的余项界。

## 5. 数值核对与仍需证明的项

* [三维有限板的零宽系数](../scripts/check_dc_heat_coefficient.py) 对全部横向四元组计算 (3061)。中央四条谐线的每个指数项精确积到无穷，以 $-1/(\lambda_1+\cdots+\lambda_4)$ 作权。另对谐 Lyapunov 方程求导计算静态项。[五块板的系数](../scripts/round136_dc_heat_coefficient.json) 中，$n=4,M=3$ 的静态项为 $+0.000118819$，四次返回为 $-0.001521645$，合计 $-0.001402827$。在两个发射端均只保留年龄大于 $0.25$ 的权重以后，四次返回为 $-0.000664796$。该板的谐展开系数中，有一端年龄较短的部分非零；它不是 $S_d$ 在非线性原参数的总量。
* [独立 Gibbs 积分与逐板直流差商](../scripts/check_dc_coefficient_limit.py) 每次改变真实钉扎、四次势、位置矩和 Galerkin 矩阵，先在零宽求解。[三层单柱记录](../scripts/round136_dc_coefficient_limit.json) 的 $h=.0003125$ 总差商为 $-0.00606839$，(3061) 为 $-0.00607154$。原程序 [位置积分](../scripts/check_layer_momentum_return.py) 的默认钉扎不变。四次和六次截断检查有限板首项，没有用小尺寸推断跨尺寸极限。
* [任意年龄下的位置原函数和二次修正](../scripts/check_dc_age_deletion.py) 在真实 Gibbs Galerkin 基中按 (3054) 独立重建矩阵和输入，对四组年龄区间计算 (3051)、(3057)、(3058) 证明中的两端精确配对。[三组截断](../scripts/round136_dc_age_deletion.json) 的最大绝对恒等式误差小于 $4\,10^{-15}$。截断和浮点运算只用于核对有限代数。

**尚未闭合。** 上轮在短年龄、任意高阶中央传播上只给穿板时间的净热界。本轮在真正逐板直流中删去短年龄且仍带 $\Lambda_m$ 动量的输入；在原生成元的协方差匹配表示中，任意年龄都可扣除薄层动能，跨层时要保留 (3057) 的二次项。仍须确定两端深入板内的四次返回及其与剩余输入的带号合计。有限板的系数给出了可检验的数值，没有确定固定 $\ell$ 的微观直流，也没有证明厚板 Fourier 定律。未独立复核全部上游证明，未运行 Lean 或 CI。
