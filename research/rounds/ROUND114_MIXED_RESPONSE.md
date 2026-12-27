# 第一百一十四轮　正反两段的次序与两个四次输入

[上一轮 (2756)](ROUND113_SLOW_GENERATOR.md) 仍有一条显式谐臂对一条真实力臂的混合项。以下在同一个原电导差上把两臂都移到四次输入，并说明非零偏差对正反传播次序的一个必要条件。只用原两面浴和真实 Gibbs。先逐板取直流，辅助频率积分不改变极限次序。

**复用边界。** [R102 (2542)–(2553)](ROUND102_ANGULAR_RETURN.md) 已有内点速度对、距离截断和对热浴的符号测量；[R108 (2653)–(2662)](ROUND108_AXIAL_RETURN.md) 已有二次收缩求和及单个固定四次热源的预解差。本轮不将这些结论重新计作进展。新增的是允许两个端点独立选择的逐尺度双四次读数、可支付的有界中间算子，以及只有两种真实传播次序不同才可能出现的异常。

## 1. 在两个不同奇偶的实际热读数之间检验慢响应

用 [R113 (2742)–(2748)](ROUND113_SLOW_GENERATOR.md) 的穿板生成元 $K=-nL$、面导数 $X=\sqrt n\nabla_{p_F}$、偶面源 $B=X^*h$、奇截面流 $j_a=Kk_a-B$，$\|k_a\|\le C$。取 R99 的 $Kp=B+w$，$\|p\|\le C,\ \|w\|\le C\delta$。设 $s=n/T_{\rm dc}$，其中 $T_{\rm dc}$ 见 [R94 (2360)](ROUND94_RETURN.md)。$J_s=(K+s)\Theta$ 在真实居中空间自伴，$\|J_s^{-1}\|\le s^{-1}$。置 $w_s=(K+s)p-B$，则
$$
 G-g_p=-\langle w_s,J_s^{-1}w_s\rangle
            +O_\ell(\delta+s)+O_m(n^{-m}),\qquad
 u=-B,\quad v=j_a,\quad w_s-u=(K+s)p,\quad
 w_s-v=(K+s)(p-k_a)+s k_a .                                      \tag{2760}
$$
第一式由正宽试探恒等式（静态项为 $\langle\Theta p,w_s\rangle$）及 R94 的零端误差。反演 $\Theta$ 总是对全部动量作用。下文复化内积在第一槽取共轭。

令 $Z_r=(K+s-ir\Theta)^{-1}=\Theta(J_s-ir)^{-1}$，$\eta\le1,\ r_0=s n^{-m-1}$，$m>0$ 固定。因为 $|J_s|\ge s$，有 $\|Z_r\|\le\sqrt2/(s+r)$。实部耗散给 $\|XZ_r\|,\|Z_r X^*\|\le C/\sqrt{s+r}$，后一式对伴随使用同一证明。由 (2760)，
$$
 \|Z_r u\|+\|Z_r v\|+\|Z_r w_s\|\le C_\ell[1+(s+r)^{-1/2}],
 \qquad \|Z_r(w_s-u)\|+\|Z_r(w_s-v)\|\le C_\ell .                  \tag{2761}
$$
两个上界即使取单个尖锐截面也成立；不需要假设 $\|j_a\|$ 对大板一致有界。

设 $L_\eta=\int_0^\eta (J_s^2+r^2)^{-1}dr$。逐个实谱点 $t$ 上其乘子为 $\arctan(\eta/|t|)/|t|$。故 $0\le |J_s|^{-1}-2L_\eta/\pi\le C/\eta$，$\|J_s L_\eta\|\le\pi/2,\ \|J_s^2 L_\eta\|\le\eta$。两端用 (2760) 替换；另有 $s\|L_\eta\|\le\pi/2$，所以单次替换与 $w_s$ 的交叉付 $C\|w_s\|$，双校正付 $C(\eta+s)$。由 (2761) 可舍去 $0<r<r_0$，费用 $O(n^{-m})$。得到
$$
 |G-g_p|\le\frac2\pi\int_{r_0}^{\eta}
     \langle u,[(K+s)(K+s)^*+r^2]^{-1}v\rangle\,dr
       +O_\ell(\delta+\eta+\delta^2/\eta)+O_m(n^{-m}) .             \tag{2762}
$$
混合积分本身与 $\langle w_s,L_\eta w_s\rangle$ 相差至多 $C(\delta+\eta+s)+O(n^{-m})$。因此它渐近非负，不能把相反符号的偶源代入。这个上界给充分的趋零判据，实际电导取决于带号谱，逆向推断不成立。

## 2. 这个上界只读正向、反向两段的次序差

令 $C=r(K+s+r)^{-1},\ A=I-2C,\ D_L=(I+AA^*)^{-1},\ D_R=(I+A^*A)^{-1}$。$A$ 是耗散算子的 Cayley 收缩，两个 $D$ 的谱均在 $[1/2,1]$。$C$ 是率 $s+r$ 的独立指数等待下的真实正向转移乘 $r/(s+r)$，物理平均时长 $n/(s+r)$；$C^*=\Theta C\Theta$ 对应反向转移，仍有两面浴噪声。记 $Q_L=r^2(J_s^2+r^2)^{-1}$，$Q_R=\Theta Q_L\Theta$。由预解的有界恒等式，
$$
 Q_L=2C^*D_L C,\quad Q_R=2 C D_R C^*,\quad
 Q_L-Q_R=D_L-D_R=4D_L(C^*C-CC^*)D_R .                            \tag{2763}
$$
第一式可将 $J_s^2+r^2$ 左右分别以 $(K+s+r)^{-1}$ 及其伴随作合同，所得为 $(I+AA^*)/2$。也可在稠密生成元域上证明再延拓。用 $D_L A=A D_R,\ A^*D_L A=I-D_R$ 展开 $2Q_L=(I-A^*)D_L(I-A)$，交换左右的式子相减便得其余等式。这里是有界转移的恒等式，不须将浴位置导数作用于未知稳态解。

因 $u$ 偶、$v$ 奇，$\langle u,Q_Lv\rangle=\langle u,(Q_L-Q_R)v\rangle/2$。所以 (2762) 的积分为
$$
 {\cal O}_n=\int_{r_0}^\eta\frac{2}{r^2}
     \langle D_Lu,(C^*C-CC^*)D_Rv\rangle\,dr .                     \tag{2764}
$$
在中间两个运动段，对同一函数先反向再正向或先正向再反向。各段的钟与噪声独立。两种次序相同的部分逐尺度精确抵消；[R72](ROUND72_RETURN.md) 中曾对两种次序取平均，这里实际限制原电导的是它们的**差**。另对任何两个实测试 $f,g$，由正向和反向能量式，两者的次序差还满足
$$
 \langle f,(C^*C-CC^*)g\rangle
 =\frac{\langle XC^* f,XC^* g\rangle-\langle XC f,XC g\rangle}{s+r}.
                                                                    \tag{2765}
$$
故中间信号等于给定读数的真实面动量耗散差。没有假设正向板的动力学可逆于普通时间平移。

每个尺度可用有限项明确计算两边的 $D$。以 $D_L^{[d]}=\tfrac12\sum_{j=0}^{d-1}[(I-AA^*)/2]^j$ 及右侧相应多项式代替。对 $f=u,v$，$\|Cf\|+\|C^*f\|\le C r[1+1/\sqrt{s+r}]$，用源的固定奇偶及真实预解能量即得。$(I-AA^*)/2=C+C^*-2CC^*$，右侧同样，故各余项作用到 $f$ 的范数至多 $C2^{-d} r[1+1/\sqrt{s+r}]$（$d\ge1$）。$D^{[d]}f$ 的首项 $f/2$ 也只在又乘 $C$ 或 $C^*$ 后计费用。由此 (2764) 的积分误差至多
$$
 C_\ell 2^{-d}[1+\log(1+\eta/s)],\qquad d=\lceil3\log_2(n+2)\rceil .
                                                                    \tag{2766}
$$
R94 的 $\log(1/s)=O(n\log n)$，故该误差为 $o(1)$。每个展开字的运动段数为 $O(\log n)$；允许单段很长，所有多项式权都保留，未证明抽样方差也随深度可控。

## 3. 对原差额本身，两端均可从四次输入开始

取真正的带号中间算子
$$
 U_r=(J_s-ir)^{-1},\quad M_r=\Theta\,r(U_r+U_r^*)\,\Theta,\qquad
 \|M_r\|\le1,\qquad
 J_s^{-1}-\Re U_\eta
    =\int_0^\eta U_r^*\,r(U_r+U_r^*)\,U_r\,dr .                    \tag{2767}
$$
这里 $\Re U=(U+U^*)/2$。标量乘子为 $2rt/(t^2+r^2)^2$，正负都要计入。上端剩余 $\|\Re U_\eta\|\|w_s\|^2\le C(\delta+s)^2/\eta$。下端 $r<r_0$ 用 (2761)。这给 (2760) 的真实目标一个带号等式；(2764) 是对其大小的单独必要检验。

分别任选两个读数 $b=u$ 或 $j_a$，可以取不同的截面。为每个 $b$ 只用自洽谐板的二次空间计算 $y_{r,b}$。具体取 [R108 (2653)–(2654)](ROUND108_AXIAL_RETURN.md) 的 $T_2=(I+\mathcal D)K_{H,2}$，时钟已乘 $n$，$\mathcal D$ 为该文的正半定平方位置收缩，$\|\mathcal D\|\le C\epsilon$。在谐二次空间用度量 $(I+\mathcal D)^{-1}$，则 $T_2$ 耗散，且在此度量中 $T_2^*=\Theta T_2\Theta$，因为 $\mathcal D$ 与反演对易。$b$ 不含位置–位置块，故 $\mathcal D b=0$。零宽显式解 $T_2^{-1}b=K_{H,2}^{-1}b$ 一致有界，由 (2752) 和原谐面源 Lyapunov 解。于是
$$
 y_{r,b}=(T_2+s-ir\Theta)^{-1}b,\qquad
 \|y_{r,b}\|_{\mu_H}+\|C_\mu y_{r,b}\|_\mu\le C,\qquad
 F_{r,b}=C_\mu\,2n\epsilon\sum_i
               :q_i^3 (G_{r,b}e_{p_i})^\top \xi:_H,                \tag{2768}
$$
$G_{r,b}$ 是 $y_{r,b}$ 的二次系数矩阵，$\xi=(q,p)$，$C_\mu$ 减真实均值。谐界由有界零宽解代入以及 $s+r$ 乘复预解有界得到，两个二次度量一致等价。真实中心化二次式用 Poincaré 和协方差上界控制，未转移全局 Gibbs 密度。(2653) 逐点给 $(K+s-ir\Theta) C_\mu y_{r,b}=b+F_{r,b}$；中心化与反演对易。所有留在二次槽内的重复收缩均已计入，首个剩余输入严格为谐 Wick 四次再取真实中心。若只用未修正的 Hartree 预解，(2754) 会留一个与 $s-ir$ 成正比的二次项。

令 $Y_{r,b}=Z_r F_{r,b}$。由 (2761)、(2768)，对任一所选端点，$\|Y_{r,b}+Z_rw_s\|\le C_\ell$，$\|Y_{r,b}\|\le C_\ell[1+(s+r)^{-1/2}]$。因而有
$$
 \boxed{\displaystyle G-g_p=-\int_{r_0}^{\eta}
           \Re\langle Y_{r,b_1},M_rY_{r,b_2}\rangle_\mu\,dr
     +O_\ell(\delta+\delta^2/\eta+\sqrt\eta)+O_m(n^{-m}).}         \tag{2769}
$$
两个有界端项相乘至多付 $C\eta$，只替换一端与另一条真实力臂相乘也至多付 $C\int_0^\eta(1+r^{-1/2})dr\le C\sqrt\eta$。这一界是对尺度的**绝对积分**，没有先假定四次响应的平方可积到零。取 $\eta=\delta^{4/3}$，主误差为 $O_\ell(\delta^{2/3})$。因此 R113 中须单列的谐臂对非谐臂的混合读数，在这套尺度积分中可以两端全去。中间符号仍可正可负，不能把它设成恒等或估作两个边缘概率之积。这一形式同时允许一端用浴热、另一端用远截面，或独立选两处远隔截面。

每个 $r$ 的真实复预解也只需 (2763) 的实际等待。具体
$$
 rU_r=2[\Theta(I-C^*)+i C^*]D_L C .                               \tag{2770}
$$
因为 $U_r=(J_s+ir)(J_s^2+r^2)^{-1}$，且 $J_s=\Theta(K+s)^*$。在 (2768) 的真实方程先作用 $C$，得 $\|C F_{r,b}\|\le C_\ell r[1+(s+r)^{-1/2}]$，用 $C(K+s)=r(I-C)$、(2761) 的实宽版本及 $\|C\|\le r/(s+r)$。故以 (2766) 的有限和计算每条 $Y_{r,b}$，误差至多 $C_\ell 2^{-d}[1+(s+r)^{-1/2}]$，用于中间 $M_r$ 时是算子范数误差 $C2^{-d}$。对 (2769) 全段另付 (2766) 的误差。这里出现的方向反演是同一原浴动力学的转移或动量取反，复参数只是积分恒等式中的代数参数。

## 4. 在次序检验里支付所有留在二次空间的重复作用

在谐二次空间置 $T_\lambda=(I+\lambda\mathcal D)K_{H,2}$，$0\le\lambda\le1$。在内积 $(f,g)_\lambda=\langle f,(I+\lambda\mathcal D)^{-1}g\rangle_H$ 重作 (2762) 的混合积分，记为 $\mathcal O_{2,\lambda}$。它等于 $\int\Re(Z^\lambda_r u,Z^\lambda_r v)_\lambda\,dr$。用 (2763) 的有界字也可计算；其中最外层读数 $u=-B$ 对任意二次多项式的真实内积、谐内积和该度量内积都相同，因为 $u$ 只含居中高斯面动量平方、$\mathcal D u=0$。每一传播方向均按相应度量取伴随，即以同一动量反演共轭。由 (2768) 的零宽原像，$\|Z^\lambda_r b\|\le C$ 对两端及所有 $\lambda$ 成立。又有
$$
 \partial_\lambda Z^\lambda_r b=-Z^\lambda_r\mathcal D K_{H,2}Z^\lambda_r b,\quad
 \|\partial_\lambda Z^\lambda_r b\|\le C\epsilon,\qquad
 |\mathcal O_{2,0}|\le C\eta,\quad
 |\mathcal O_{2,1}-\mathcal O_{2,0}|\le C\epsilon\eta .             \tag{2771}
$$
事实上 $\mathcal D (I+\lambda\mathcal D)^{-1} b=0$，右端输入的范数至多 $C\epsilon(s+r)$；外面的预解至多 $C/(s+r)$。度量本身的导数为 $O(\epsilon)$。因此对同一谐 Wick 分解，所有从头到尾都在二次空间内的收缩可以整体求和并估计。经过四次、随后又回到二次的路径仍完整留在原生成元中。

## 5. 穿板时刻上，原 Gibbs 起点的第一次四次力作用

另对 (2764) 中出现的实际等待直接估计一次插入，以便区分长时与第一次非线性作用。取原偶读数 $u=-B$，终点取奇键流并在长度至少 $c n$ 的内截面区间平均。写终点为 $\xi^\top G\xi$，故 $\|G\|_{\rm op}\le C/(M\sqrt n)$。在**物理时钟**上指定有限个相继的方向 $d=\pm1$ 和时长，总时长 $T$。每段从 Hartree 同浴动力学连续插入原力差 $-d\lambda\epsilon\sum_i(q_i^3-3c_iq_i)\partial_{p_i}$，只改变漂移，初始测度始终是同一真实 Gibbs。$c_i=(\Sigma_H)_{q_iq_i}$。以下计算在 $\lambda=0$ 的一阶导数。设 $S_{\rm pre}$、$S_{\rm post}$ 是从起点到插入时刻和从那里到终点的谐均值传播矩阵（包含此前及此后的各次换向）。令
$$
 H_t=S_{\rm post}^\top G S_{\rm post},\quad
 \Xi_0=\mu[u\,\xi\xi^\top],\quad \Xi_t=S_{\rm pre}\Xi_0 S_{\rm pre}^\top,\quad
 \Sigma_t=\Sigma_H+S_{\rm pre}(\Sigma-\Sigma_H)S_{\rm pre}^\top,
 \qquad \Sigma=\mu[\xi\xi^\top].
$$
$\Xi_0$ 只有带正负号的面动量对角块，迹范数至多 $CM\sqrt n$。一次 Duhamel 插入给出
$$
 -6\epsilon\int_0^T d(t)\sum_i
 \left[(\Sigma_t-\Sigma_H)_{q_iq_i}(\Xi_t H_t)_{q_i p_i}
       +(\Xi_t)_{q_iq_i}(\Sigma_t H_t)_{q_i p_i}\right]dt .          \tag{2772}
$$
证明只对起点**动量**分部两次。对任意四次多项式 $f$，加权读数等于 $\tfrac12\sum_{ab}(\Xi_t)_{ab}\mathbb E[\partial_{ab} f(\xi_t)]$，初始位置和噪声仍按原来的律抽样。取 $f=(q_i^3-3c_iq_i)(H_t e_{p_i})^\top\xi$，二阶导仅剩二次与常数，给出两项的系数 3。漂移再给 $-2d\epsilon$。固定板上对多项式使用有限时 Duhamel 可由停止、对插值势的能量矩控制再去停止得到；任一固定换向次数保持此控制，因为动量取反保持插值能量。此式也说明真实起点的位置四阶累积量不会作为独立输入进入第一次插入。

这里可把 $\Sigma_t$ 换为 $\Sigma_H$，总误差至多 $C\epsilon^3 T$。说明静态阶数。写 $P$ 为自洽谐位置刚度，$S=P^{-1}$，$\chi_i=q_i^3-3c_iq_i$。真实 Gibbs 的位置分部给
$$
 \Sigma_qP=I-\epsilon\,\mu[q\chi^\top],\qquad
 \mu[\chi q^\top]P=3\operatorname{diag}(\mu q_i^2-c_i)-\epsilon\mu[\chi\chi^\top],
 \qquad \|\Sigma_q-S\|_{\rm op}\le C\epsilon^2.                     \tag{2773}
$$
真 Poincaré 对任意单位向量的 $\chi$ 线性组合及固定单点四矩给最后协方差一致有界。先用第一式得 $O(\epsilon)$，再代第二式提高一阶。两种谐方向在谐能量范数中均收缩，$P$ 上下界一致，所以同样控制传播后的协方差差及 $\|H_t\|_{\rm op}$、$\|\Xi_t\|_{\rm tr}$。迹范数和算子范数相乘支付 (2772) 的所有对角求和，未乘体积。

再取每段时长为率 $\alpha$ 的独立物理指数钟。对 (2772) 逐段积分等价于将该段切成两个独立同率指数钟，乘 $1/\alpha$，由 $\alpha e^{-\alpha(a+b)}da\,db$ 即得。此时前后的协方差和二次传播独立。控制 $\Sigma_t$ 替换后留下的一项：令 $G'$ 是其后各整段平均得到的二次系数，$Y$ 是再等一段本方向的系数。置 $b_i=\Sigma_H e_{q_i}$，漂移 $A_d b_i=-d e_{p_i}$。用 Lyapunov 方程 $\alpha Y-A_d^\top Y-YA_d=\alpha G'$，得
$$
 2d\,b_i^\top Y e_{p_i}=\alpha b_i^\top(G'-Y)b_i,\qquad
 \left|\partial_\lambda\mu[u\,P^{d_1}_\lambda\cdots P^{d_k}_\lambda j]
                 \big|_{\lambda=0}\right|
       \le C k(\epsilon+\epsilon^3/\alpha).                          \tag{2774}
$$
这里 $P_\lambda^d$ 表示一整段已平均的同浴传播。期望下的插入由固定时长的一阶式积分，亦可由有限板正宽预解的差商得到：将差商的右端写成一次实际插入，后半为谐二次解，插入结果为四次。对任意固定板、固定 $k$，真实初态相对于插值平衡的密度在小的非负 $\lambda$ 上一致有界（比较两位置势的正四次尾），各段保持插值平衡；带初始多项式用 Cauchy–Schwarz 和一致有限矩。因此有独立于各时长的插入核控制，可积掉指数钟并取右导数。平均后的 $\Xi$ 仍有同一迹范数界，两端归一抵消。对 $\alpha\asymp 1/n,\ \epsilon^2n\asymp\ell$，首项至多 $C_\ell k\epsilon$，反向次序相减只多常数二。此估计可用于没有额外倍率的指定传播字；(2764) 全部带权字的总和、极慢钟，以及二次及更高阶的真实插入均未由此估计。

## 6. 两种独立有限计算和原板轨道

[频率与次序检查](../scripts/check_order_filters.py)和[结果](../scripts/round114_order_filters.json)使用横向单点、$N=3,4$ 层、$\epsilon=0.2$ 的真实 Gibbs 四次 Galerkin，可直接对角化带反演的混合矩阵。对照实等待和复预解、式 (2764) 的次序与系数、式 (2767) 的带号积分和 (2768) 的完整四次残差。最大绝对误差 $1.2\times10^{-13}$。例如 $N=3,r=0.45$ 时，(2764) 的被积值是 $0.05676151$，两端各用 1、3、6、12 层的值分别为 $0.03296993,0.05426603,0.05667120,0.05676136$。记录里的有限宽四次读数与原带号积分仍有端项差，(2769) 本身允许这项误差。

[原 Gibbs 一阶核对](../scripts/check_first_covariance.py)和[结果](../scripts/round114_first_covariance.json)另用 $N=3,4$ 层、两组位置求积阶数，在两个给定物理时长 $0.63n,1.17n$ 交换方向。一种算法在二次和四次多项式上指数化一次插入的分块生成元，此处度数恰好闭合。另一种从线性均值漂移、真实起始协方差和独立的时间求积计算 (2772)。两个次序和四组求积的最大差为 $2.39\times10^{-17}$。在 $N=4$ 的正向再反向读数中，单独改用谐协方差得到 $-0.00152295$，真实协方差给 $-0.00151815$；所以 (2773) 的替换在有限板上确有费用。

[原非线性轨道](../scripts/check_ordered_sections.py)和[结果](../scripts/round114_ordered_sections.json)在 $n=4,6,\ M=3,\epsilon=n^{-1/2}$ 用真实 Gibbs 拒绝采样，每个板厚和倍率各 384 个独立起点，两种传播顺序均使用两个独立的同浴指数时段。比较原板、同噪声 Hartree 和一次力作用，分别用 $1/16,1/32$ 步长，物理率 $\alpha n=1,2$，终点为中段平均键流。四个配置使用不同种子，未将各步长当成独立样本。精细步长上原板减 Hartree 的次序差依次为 $0.00605\ (0.00843),-0.00102\ (0.00594),-0.00039\ (0.00810),-0.00905\ (0.00651)$，括号内为配对标准误。余项也均未超过两倍标准误。谐线性方程独立算出的次序差在 $0.00877$ 至 $0.01136$。三维抽样没有分辨出非线性次序差的符号；这里测的是两个原始等待段，没有用 Monte Carlo 外推全部频率权或稳态。三份程序分别运行两次，逐字节复现结果。数值仅用于核对。

**关口。** (2769) 留下两个真实四次输入经完整原板传播后的带号积分，需在每个固定 $\ell$ 的允许尺寸序列上证明它趋零。等价的研究目标仍是原电导匹配；(2764) 趋零是单向充分条件。下一步控制从四次到二次再回到四次的实际传播，特别是两个内部截面相距 $O(n)$ 时两端是否还能同时有效返回。在 (2774) 的首项之后仍有多次插入，且 $r\ll1$ 时物理平均等待可远超 $n$，尚无全段一致可积界。未运行 Lean、CI 或独立全链复核。
