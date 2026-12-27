# R148　用同一个连通位置四点量比较穿板热流和逐板直流

[上一轮 (3190)](ROUND147_ORIENTED_HEAT.md) 还需同时估计四阶动量和小余力的晚时响应。本轮在原板上消去所有协方差导数，把逐板直流和穿板窗都归到**同一个连通位置四点量**，其系数仅需等温静态矩和线性矩阵方程。修正过的权重在逐板直流必须保留。另在 §6–7 算出原净热相对同浴 Hartree 的首个力系数，证明其三角记录随穿板倍数确实变号，并识别内截面中两组频带的直接配对。

始终用原三维确定性 pinned 四次板，单位参数，法向自由、横向周期，$N=n+1,D=M^2,M\asymp n$，两面浴温 $1\pm\Delta/2$。先取有限板温差导数和直流，随后 $n\epsilon^2\to\ell\in(0,\infty)$，最后才考虑大 $\ell$。$\Sigma=\mu(qq^T)$、$c_i=\Sigma_{ii}$ 均取真实等温 Gibbs。记 $F=K_0q+\epsilon q^{\circ3}$，$T=\mathcal H+D_F$，$\mathcal H=F\cdot\partial_p-p\cdot\partial_q$，$D_F=\partial^*\partial$ 只作用在浴面动量。$b,x_t,V_t,G_n,C_{\rm free}$ 取 (3183) 归一。

## 1. 只保留连通导数时产生的二次项

定义居中位置多项式和对角映射
$$
 C(A)=\sum_{ij}A_{ij}\big[q_i^3 q_j-3c_i q_i q_j-3\Sigma_{ij}q_i^2\big]^\circ,
 \qquad d(A)_i=\sum_j\Sigma_{ij}A_{ij}.                             \tag{3194}
$$
上标 $\circ$ 在方括号外表示减等温均值。各温差下均同时变号对称，故 $C(A)$ 的温差导数精确等于 $\sum A_{ij}\,\delta\kappa(q_i,q_i,q_i,q_j)$，即使初态在等温而浴温刚开始改变也成立。这里 $\delta=\partial_\Delta|_0$。强凸 Poincaré 给 $\|C(A)\|\le C\|A\|_{\rm HS}$。对梯度里的立方项用 $\operatorname{Cov}(q^{\circ3})\le CI$，对 $q_i^2(Aq)_i$ 用单点八矩和线性形式一致四矩，对 $d(A)$ 逐行用 $\|\Sigma\|\le1$。

令 $V=S^\circ$ 为 [R102 (2542)](ROUND102_ANGULAR_RETURN.md) 清除面行列的完整 Neumann 核。取
$$
 f_0={\epsilon\over2M}F^TVq^{\circ3}=C(A)+(q^TEq)^\circ,\quad
 A={\epsilon\over2M}(K_0V)^T,\qquad
 E=3\,\mathrm{sym}(\operatorname{diag}(c)A)+3\operatorname{diag}d(A).
                                                                         \tag{3195}
$$
六次项由反对称精确为零。$f_0$ 与 (3183) 的 $f$ 之差为 $T(\epsilon p^TWq/(2M))$，原函数动量奇、无面梯度且范数有界，故 (3183) 的两个混合式和逐板零频平方式均可用 $f_0$。在全体平移不变体内，$E$ 同时为实对称和全空间反射奇，所以体核为零。对 $h_i$ 表示站 $i$ 的面深，由 [R37 (410) 及其前后的静态端部比较](ROUND37_GIBBS_RETURN.md) 和 (3186) 前的邻接路展开，
$$
 |E_{ij}|\le C(\epsilon/M)e^{-a(h_i+h_j+\operatorname{dist}(i,j))}      \tag{3196}
$$
对某个 $a>0$ 成立。具体地，核及体核有指数带宽，离面深处两者逐项之差又按深度指数小，降低指数即可取三种距离之和。体核保留本板的截断阶及横周期。

以下辅助刚度 $K=K_0+3\epsilon\operatorname{diag}c$ 用**真实**方差。先解
$$
 KL+3\epsilon\operatorname{diag}d(L)=E,\qquad
 \mathcal H(p^TLq)=(q^TEq)^\circ+\epsilon C(L)-(p^TLp)^\circ .       \tag{3197}
$$
$K^{-1}$ 一致指数带状，因而在 (3196) 降低指数后的加权上确界范数中，$K^{-1}\operatorname{diag}d(\cdot)$ 有界。小 $\epsilon$ 用 Neumann 级数得到同界的 $L$。第二式直接微分再按 (3194) 展开，常数由平衡居中确定。还需处理动量二次尾，单靠它在深处小不足以通过逐板零频。

## 2. 谐板上单层的全时间平方积分

以下对每个横模分别估计，所有常数一致。$\Gamma$ 投影到两端，$A_0=\left(\begin{smallmatrix}0&I\\-K&-\Gamma\end{smallmatrix}\right)$，$S(t)=e^{tA_0}$，$P_j$ 同时取第 $j$ 层位置和动量。能量与 Euclidean 范数一致等价。固定板上若有虚轴模，则两端速度为零，钉扎排除零频，端点递推排除其余虚轴模。故 $S$ 稳定。对任意初向量 $z$ 有
$$
 \int_0^\infty\!\big(\|P_j S(t)z\|^2+\|P_j S(t)^*z\|^2\big)\,dt
       \le C(1+h_j)^4\|z\|^2.                                        \tag{3198}
$$
证明如下。写 $K$ 为自由端常体 Jacobi 刚度加 $v_j$，体内谱带为 $[m,m+4]$，$|v_j|\le C\epsilon e^{-a h_j}$，由 R37 的真实柱比较。单边时间 Fourier 变换满足
$$
 (K-\omega^2+i\omega\Gamma)\widehat q=p_0+(i\omega+\Gamma)q_0,
 \qquad \widehat p=i\omega\widehat q-q_0 .                           \tag{3199}
$$
低于固定小频率用正定性，高于固定大频率用一阶矩阵逆的 $O(1/|\omega|)$ 界。其余紧频段上，能量耗散控制两端 $\widehat p$ 的全平方积分，故也控制两端 $\widehat q$。

令 $d=1+h_j$。若 $\omega^2$ 在谱带或距带至多 $d^{-2}$，从近端递推至该层，常系数第二类 Chebyshev 核在长度 $r\le d$ 内至多 $C(1+r)$，带外用双曲正弦公式。把沿程解除以 $1+r$ 取最大值，端点给 $C|\widehat q_{\rm end}|$，非齐次项给 $C\sqrt d\|z\|$。层势乘这个最大值的系数至多 $C\sum_{r<d}(1+r)|v_r|=O(\epsilon)$，可以吸收。故该层点值至多 $Cd(|\widehat q_{\rm end}|+\sqrt d\|z\|)$。

若在更远带外，固定两端值后只逆内部 Dirichlet 矩阵。其谱仍在 $[m,m+4]$ 内。确实零端向量满足 $|u_r|^2\le h_r\sum|u_{j+1}-u_j|^2$，故势的绝对二次型至多 $C\epsilon$ 倍 Dirichlet 差分能量；交替变号后同证上带端。逆范数至多 $d^2$，两端只作为右侧输入。按频率积分即得正向界。对伴随用能量度量 $G=\operatorname{diag}(K,I)$ 和动量反演 $\Theta$，$S^*=G\Theta S\Theta G^{-1}$，$G$ 只移相邻层，得 (3198)。

## 3. 将对角反馈解回两面附近

对横移不变实对称二次系数 $B$，分横模记
$$
 \mathcal O(B)=\int_0^\infty S(t)^*B S(t)\,dt,\qquad
 |B|_a=\sup_k\sum_{r,s}e^{a(h_r+h_s)}|B(k)_{rs}| .                  \tag{3200}
$$
层块取任一固定二乘二矩阵范数。由 (3198) 和 Cauchy–Schwarz，$\|\mathcal O(B)\|_{\rm op}\le C_a|B|_a$，反过来以 $SBS^*$ 积分也同样。重要的是 $Y=\mathcal O(B)$ 的 $pq$ 块仍有
$$
 \sum_j e^{2a h_j}|d(Y_{pq})_j|\le C|B|_a                            \tag{3201}
$$
对充分小固定 $a>0$。左侧按层求和，同层所有站取值相同。仅知全矩阵的算子范数还得不到这一式。

给出证明。对每个横模，$\Sigma=F_k(K)+E_b$，其中 $F_k$ 在谱带的一致复邻域解析且一致有界，$E_b$ 有 (3200) 的某个固定正指数。事实来自 R37 (410) 后的柱比较。无限柱的轴向协方差是指数带状偶卷积，按 $m+2-2\cos\theta$ 写为解析函数；自由端同一函数按半格反射周期化，额外项仅在两端指数集中。加入 $v$ 时，用包住谱带的固定轮廓、预解差公式和离谱预解的指数带宽即可。后者也可用小指数对角共轭只改变三对角矩阵 $O(a)$ 来证。

取单层对角投影 $J_j$。在本模求
$$
 Z_j=\int_0^\infty S(t)
 \begin{pmatrix}0&\Sigma J_j\\J_j\Sigma&0\end{pmatrix} S(t)^*dt .
                                                                         \tag{3202}
$$
$\operatorname{tr}(BZ_j)/2$ 经全横模算术平均恰是 (3201) 的第 $j$ 层读数。先只用 $F_k(K)$，去掉摩擦，构造 Lyapunov 方程的静态特解 $Z^0=\operatorname{diag}(Q,P)$。在 $K$ 本征基取
$$
 Q_{uv}=\frac{F_k(\lambda_v)-F_k(\lambda_u)}{\lambda_u-\lambda_v}(J_j)_{uv},
 \qquad P=KQ-J_j F_k(K).                                             \tag{3203}
$$
重复值取连续延拓。$P,Q$ 对称，$KQ-P=J_jF_k(K)$。由两变量解析差商的轮廓公式，两块在层坐标均有 $C e^{-b(|r-j|+|s-j|)}$ 的界，$b>0$ 一致。把 $Z^0$ 放回带摩擦的方程，余下输入仅有 $J_jE_b$ 及其转置、$-\Gamma P-P\Gamma$。它们在某个较小正指数的 (3200) 范数中至多 $C e^{-b' h_j}$。由 (3198) 得 $\|Z_j-Z^0\|\le C e^{-b'h_j}$。这个误差乘 $|B|_0$ 可加权求和。主项利用
$2h_j\le h_r+h_s+|r-j|+|s-j|$ 将权转回 $B$ 再求和。取 $2a<b'$ 且 $a<b$ 即证 (3201)。整个逆只作用在已知的一粒子矩阵。

## 4. 原板温差与零频均只需一个四阶连通量

将 $\mathrm{sym}(L)$ 分为至少一个动量离面不超过 $h$ 的 $P_0$ 和其余 $P_1$。这里 $P_0,P_1$ 临时表示系数矩阵。由 (3196)–(3197) 有 $|P_1|_a\le C(\epsilon/M)e^{-a h}$，指数可再减小。求解
$$
 Y=\mathcal O\!\left(\begin{pmatrix}
 -6\epsilon\operatorname{diag}d(Y_{pq})&0\\0&2P_1
 \end{pmatrix}\right),\quad
 U=C(A_*) ,\quad A_*=A-\epsilon(L+Y_{pq}).                         \tag{3204}
$$
由 (3201) 先在逐层权 $e^{2a h_j}$ 的绝对和上解对角未知量，反馈范数 $O(\epsilon)$。从而 $\|Y\|_{\rm op}\le C(\epsilon/M)e^{-a h}$。所有矩阵保持镜像奇性。令 $Z$ 为位置动量列向量，$y=Z^TYZ/2$，$y_e,y_o$ 按动量奇偶拆开。由 $-A_0^TY-YA_0$ 的方程及 (3194) 展开，真实 $Ty$ 的动量偶部恰为 $(p^TP_1p)^\circ+\epsilon C(Y_{pq})$。其中 $3\epsilon d(Y_{pq})$ 产生的二次项被 (3204) 的负号及半因子抵消。结合 (3197) 得逐点恒等式
$$
 f_0=U+\mathcal H z+(p^TP_0p)^\circ+D_F y_e,\qquad
 z=p^TLq+y_o .                                                        \tag{3205}
$$
$z$ 动量奇；$\|z\|\le C_\ell(\epsilon+e^{-ah})$，$\|\partial z\|+\|\partial y_e\|\le C\epsilon$，由真实独立动量、位置协方差界、(3196) 及 $Y$ 的算子界。注意 $C(A_*)$ 中真实平衡协方差的扣项保留，不能以谐 Wick 代替。

取 $h=\lfloor\log n/(\log\log n)^2\rfloor$（只需充分大板）。$P_0$ 项为薄层动量散度，向量是线性动量，任意阶有序 Sobolev 范数至多 $C\epsilon$。具体地把每个 Wick 对的一条薄层腿提作散度，向量的系数平方和至多常数倍 $\|L\|_{\rm HS}^2$。由 [R45 (676)](ROUND45_FACE_RETURN.md) 可写成 $\mathcal H l+\partial^*d$，$\|l\|+\|\partial l\|+\|d\|\le\epsilon\exp(C(h+2)\log(h+2))=o(1)$。用 (386) 配对，奇原函数与 $b$ 精确正交；逐板零频能量用 [R126 (2924)](ROUND126_BULK_HEAT_RETURN.md) 的收缩。于是
$$
 \begin{split}
 V_{Bn}&=C_{\rm free}+\langle x_{Bn},U\rangle+O_\ell(B^{-1/2})+o(1),\quad B\ge1,\\
 G_n&=C_{\rm free}+\langle x_\infty,U\rangle+o(1)
     =C_{\rm free}-\langle U,(T+0)^{-1}U\rangle+o(1),\\
 \|A_*-A\|_{\rm HS}+\|U-C(A)\|&\le C_\ell(\epsilon^2+\epsilon e^{-ah}).
                                                                         \tag{3206}
 \end{split}
$$
平方替换用零频半范数的三角不等式，原平方由 (3183) 有界。末行来自 $\|L\|_{\rm HS}\le C\epsilon$、$\|Y\|_{\rm HS}\le C_\ell e^{-ah}$。故在 $n\le t\le n e^{a h}$ 可只取裸的 $C(A)$，误差由 $\|x_t\|\le C\sqrt t$ 一致给出。这里对较长时间作的是读数替换，对电导值的识别仍按 R99 的窗口。

## 5. 两个时长读出的量及仍缺的估计

写 $\mathcal C_t(A_*)$ 为从等温启动后 $[0,t]$ 平均的 $\sum (A_*)_{ij}\delta\kappa(q_i,q_i,q_i,q_j)/M$。在 $t=\infty$ 取本板真实稳态导数。[R50](ROUND50_RESONANT_ACTIONS.md) 和有限时 Duhamel 给 $\mathcal C_t(A_*)=\langle x_t,U\rangle$。取 $t_0=nB_n$，$B_n\to\infty$、$B_n\delta_{99}^2\to0$。由 [R99 (2463)](ROUND99_DELAYED_HEAT.md) 及 [R94 (2360)](ROUND94_RETURN.md)，
$$
 \begin{split}
 \mathcal C_{t_0}(A_*)&\longrightarrow G_\ell-C_{\rm free}<0,\\
 G_n-G_\ell&=\mathcal C_\infty(A_*)-\mathcal C_{t_0}(A_*)+o(1)
            =\mathcal C_{T_{\rm dc}}(A_*)-\mathcal C_{t_0}(A_*)+o(1).
                                                                         \tag{3207}
 \end{split}
$$
严格符号见 [R137 (3074)](ROUND137_SIGNED_INTERIOR.md)。与 (3190) 相比，式中不再需要任一六次或八次外部响应，也消去了所有独立的二点温差导数。真实过程内部可以经过任意高阶，修正权 $A_*$ 也没有在最后端点换成 $A$。若等温附近只改变协方差、连通四阶导数为零，就无法产生该穿板损失。还须估计同一权重在两端之间的带号变化；目前没有证明它趋零。

## 6. 原净热与内截面的首个力系数

本节单独对原模型作变分。回到 [R127 (2938)](ROUND127_SLOW_FACE_RESPONSE.md) 的自洽谐刚度 $K_H$，力为 $K_H q+\lambda\epsilon(q^{\circ3}-3c^Hq)$，每个 $\lambda$ 用自己的等温 Gibbs，$\lambda=1$ 是原力。这里取固定板、固定时间的右导数 $\partial_{\lambda+}|_0$，然后取板列。用 $a>0$ 表示穿板倍数。对法向趋于 $c\in(0,1)$ 的真实键截面，以 $J_{c,an}$ 记 [R143 (3143)](ROUND143_INTERIOR_CURRENT.md) 在 $[an,2an]$ 上按面积读的温差导数。

给出两种读数的显式公式。体内 $\omega^2=1+2\sum(1-\cos k_j)$，$v=\sin k_1/\omega$，$w=1/(2\omega^2)$，$dk$ 为归一 Haar 测度。从 $X\in(0,1)$ 出发沿 $v$ 运动，碰到端面即镜面反射，$x_s$ 是时刻 $s$ 的位置，$j_s$ 是其已碰壁次数。每次反射保留比例 $R=1-\alpha$，其中
$\alpha=4\omega|\sin k_1|/[(1-\cos k_1)^2+(\omega+|\sin k_1|)^2]$。第 $l$ 次碰壁发生在 $d_l$，左右面分别记号 $\eta_l=+1,-1$。定义
$$
 \begin{split}
 B_X(du)&=\int w\sum_{l\ge1}\eta_l\alpha R^{l-1}\delta_{d_l}(du)\,dk,\\
 F_{X,c}(s)&=\int 2w\bigg[1_{X<c}-R^{j_s}1_{x_s<c}
             -\sum_{l\le j_s,\eta_l=1}\alpha R^{l-1}\bigg]dk .
 \end{split}                                                         \tag{3208}
$$
$F$ 在负时间取零，等于穿过该截面的两倍累计带号能流。$B_X$ 的两面正测度分别有限。两次读数在每一站先各自积分波数，再取乘积。结论为
$$
 \begin{split}
 L(a):=\lim_n\epsilon^{-1}\partial_{\lambda+} V_{an}|_0
    &=-{3\over2a}\int_0^1\iint_{u+v\le a} B_X(du)B_X(dv)\,dX,\\
 \lim_n\epsilon^{-1}\partial_{\lambda+} J_{c,an}|_0
    &={3\over2a}\int_0^1\int B_X(du)
     [F_{X,c}(2a-u)-F_{X,c}(a-u)]\,dX .                              \tag{3209}
 \end{split}
$$
两式的首阶极限均由两对各自同箱、不同箱之间**直接**配对的和给出。可取频宽 $\eta=n^{-1/2}$ 或 $\epsilon\log n$，箱起点任意。在 $a$ 的正紧区间一致；把整体分母 $1/a$ 留在式内，亦在 $a\ge a_0>0$ 一致。

**由波包得到每站累计读数。** 每站以 $K_H^{-1}e_i$ 为初位移、零初速，定义 $B_{n,i}$ 为左右耗散差的测度、$F_{n,i}$ 为两倍累计截面流，时间均除以 $n$。这两处未除 $M$。由 [R6 (44)–(51)](ROUND6_FIRST_COLLISION.md) 的精确波包传播，任一固定时刻的一侧累计耗散矩阵作用在单位极化包上，等于该包乘 $\frac12\sum_{l\le j_s,\text{该侧}}\alpha R^{l-1}$ 加范数 $o(1)$。逐次把碰壁包在小区间内分开，区间外及另一面用能量收缩与 Cauchy–Schwarz，区间内用 (49) 的总能量差。对左侧局部能量（截面键能分半），远离截面的单位包由其矩阵乘 $1_{x_s<c}/2$ 加 $o(1)$；因 $K_H^{-1/2}$ 一致指数带状，换到能量坐标仍然成立。再反向传播用 (49) 得剩余因子 $R^{j_s}$。以上只排除固定时刻恰在墙或截面的零测标签。初始左能量减去剩余左能量及左浴耗散，给出正向截面通量。

在输入处两边各乘 $K_H^{-1/2}$ 并取位置块，对角元正是上述每站读数。两极化各占一半，速度反向在 $k$ 积分下等价，故余下因子是 (3208) 的 $w$ 或 $2w$。从矩阵到站点，用 R6 (51) 的包帧与有界三角多项式逼近得到归一 HS 收敛。取空间对角只降此范数，固定多项式的空间对角就是波数平均。因此把层号延为长度 $1/N$ 的阶梯函数，固定时刻上述对角在 $L^2(dX)$ 收敛至 (3208) 的相应项。这一步允许同一站读取两个量。

**两条初始腿分箱仍有相同极限。** 对任一上述能量矩阵 $Q$ 用 $\sum_gP_g QP_g$ 替代，$P_g$ 作用在初始两分量。单位体内包以实际常体（含质量位移）载波为中心，其频率均方根宽度 $O(n^{-3/4})$，由邻移包络误差、R6 (47) 及谱演算得到，中心固定在体内时墙修正超多项式小。删去距箱边 $n^{-5/8}$ 内的载波，余包落在一个箱外的范数为 $o(1)$。删去比例趋零，因为连续三维刚度密度是三个反正弦密度的卷积，各在 $L^{3/2}$，由 Young 得有界密度；把横向网格扩至胞只多 $O(1/M)$，总费用 $O((n^{-5/8}+1/M)/\eta)$。由 $Q$ 的一致范数及它在包上的近似标量作用，分箱后仍有同一包帧极限。截面累计流用局部守恒控制算子范数，不能用逐时绝对流替换。

**通过尖锐时间边界。** 两面的正累计量单调。任意子列取再子列使所有有理时刻的上述收敛对几乎每个 $X$ 成立。极限的两面测度无原子，因为固定碰壁时间选出的非恒定解析速度水平集为零测。于是紧时间内两侧累计量分别一致收敛。为处理截面能量，在 $c$ 两侧用宽 $\delta$ 的上下 Lipschitz 截断夹住左能量（每站分得相邻键能之半）。对固定截断，储能加已耗散左浴能量关于宏观时刻有一致 Lipschitz 界 $C/\delta$。这是因为每条键的权差至多 $C/(n\delta)$，所有键流绝对值之和至多常数乘总能量。分箱初态的总能量相加仍等于未分箱值。上下截断也有相同的波包极限论证。极限间隙在紧时间上一致趋零。否则取收敛时间子列，支配收敛把间隙限制在 $x_s=c$ 的标签上，对 $s>0$ 该集零测，$s=0$ 时排除 $X=c$ 即可。对可数 $\delta\downarrow0$ 同取子列，上述夹逼给 $F_{n,i}$ 的紧时间一致收敛，包含随板变化的截面位置。两面量的乘积测度不给 $u+v=a$ 质量。现在分别代入 (2938)、(3143)，$ND/(Dn)\to1$，即证 (3209)，也允许穿板倍数沿任意收敛正序列变化。两式大 $a$ 一致由 $C/a$ 控制，来自原耗散及累计截面能量界。

**直接配对与交换的分开。** 两只累计量均采用分箱对角后，乘积就是两组箱标的直接配对，含同箱一次。内截面同箱项由 [R146 (3181)](ROUND146_FOURTH_RESPONSE.md) 控制，交换项由 [R147 (3193)](ROUND147_ORIENTED_HEAT.md) 控制。原净热同理，把 (3191) 的第二只矩阵换成截至 $an-u$ 的两面带号速度乘积积分，仍夹在正负 $CW_i/M$ 之间，由能量耗散直接得到。因此在 (3209) 两式中，同箱与两对交换共费
$$
                 O\big((\eta+M^{-1})/a\big) .                        \tag{3210}
$$
连同上一段，所有其余标记的**带号和**在除以 $\epsilon$ 后趋零。对这一总和没有从包帧收敛宣称同样的幂次。这里比较的是给定原力的一次插入，未按同一估计删除后续非线性碰撞。

## 7. 带号首项在穿板时钟上必须反号

记 $u=|v(k)|$，撇号表示独立 $k'$。若 $0<a<1/\max u$，两只碰壁都只能是第一次且在同一面。给定两速度大小，起点到该面的距离至多 $a uu'/(u+u')$。对方向与两面求和得严格负的平台
$$
 L(a)=-\frac34\iint w w'\alpha\alpha'\frac{u u'}{u+u'}\,dk\,dk'<0 .
                                                                         \tag{3211}
$$
内截面若 $2a\max u<\min(c,1-c)$，则在 (3209) 第二式中从同一站分别抵达面及截面的总时间不够，极限为零。

对正的无量纲宽度 $z$，由 (3209) 先在穿板倍数积分，求和时保留左右面交替号，得
$$
 \begin{split}
 \int_0^\infty z^2 a e^{-za}L(a)\,da
    &=-\frac{3z}{2}\int_0^1 B_X(z)^2 dX,\\
 B_X(z)&=\int_{v>0}w\alpha
 \frac{e^{-zX/u}-e^{-z(1-X)/u}}{1+R e^{-z/u}}\,dk,\qquad
 b_0=\int_{v>0}\frac{w\alpha}{u(1+R)}\,dk .
 \end{split}                                                          \tag{3212}
$$
$B_X(z)$ 此处指测度的 Laplace 变换。因 $\alpha/u$ 有界，$B_X(z)/z\to(1-2X)b_0$ 且有共同支配。故 (3212) 左侧为
$$
                    -\tfrac12 b_0^2 z^3+o(z^3)\quad(z\downarrow0).   \tag{3213}
$$
若所有穿板倍数的 $L(a)$ 非正，则只积 (3211) 中的任一固定子区间，就给 (3212) 左侧至多 $-c z^2$，矛盾。因此存在开区间使三角净热的首个系数严格为正，且它与短窗的负平台都在充分大的有限板上可见。这里用到 (3209) 的连续性。正宽积分保持负号，不能把这个符号逐窗使用。$z$ 在取完穿板极限后才撤去。本节的变号不决定 (3207) 的全耦合晚时差。

## 8. 原板核验及尺度对照

[非线性切向轨道和矩阵解](../scripts/check_connected_position_dc.py) 在 $(n,M)=(3,2),(5,3)$、$\epsilon=n^{-1/2}$ 上用八步 Neumann 截断，有限板取 $h=0,1$。每板两批各 8192 个独立拒绝样本估计 $\Sigma$ 并施加板对称，随后各用 1024 条独立留出轨道。对该经验矩阵求 (3197)、(3204)，以真实力逐点核对 (3205)，并在两面共噪声 BAOAB 上求温差切向。对时间平均读数，$\mathcal H z$ 贡献为负末态导数除 $Mt$ 再减 $D_F z$ 的平均读数，因 $z$ 动量奇。故可以另从轨道检验 (3205) 的积分形式。[全部均值、条件标准误、种子及步长差](../scripts/round148_connected_position_dc.json) 保留第一和第二批拟合。第一批在 $t=4n$、步长 $1/24$ 的收支差为 $0.0000144\pm0.0000172$ 和 $-0.00000084\pm0.00000257$。相应连通读数为 $-0.000146\pm0.000042$ 和 $-0.000217\pm0.000019$。另有 $1/12$ 粗步共噪声比较。经验协方差误差不在这些轨道标准误内。有限板的层项和末态项确实要保留，未据此拟合直流。

[谐脉冲与独立射线积分](../scripts/check_slab_ray_heat.py) 对四个 $M=n$ 的有限板，在未分箱及初始分箱两种情况下用相同的完整两浴漂移，比较 $1/8,1/16$ 步长。[全部读数](../scripts/round148_slab_ray_heat.json) 按 $\epsilon$ 除过。$a=1$ 时中央截面的完整系数从 $n=8$ 的 $0.001637$ 到 $n=40$ 的 $0.001527$，后一板分箱值为 $0.001039$，第一组射线值为 $0.001442\pm0.000016$。净热的有限板误差更大，$n=40$ 时约 $-0.000913$，平台极限约 $-0.000264$。两组独立采样各 262144 对波数，较长时段还解析积掉初位置及两个方向。$a=4$ 时两组净热均约 $+0.000081$，$a=8$ 又约 $-0.000002$。这些特定时刻的数值仅供选窗，严格变号由 (3211)–(3213) 给出。

**当前关口。** 穿板热的首个力系数已有带号极限。对真实全耦合，独立的协方差响应和外部六、八次余力已从逐板匹配条件中消去。下一步须直接约束 (3207) 的连通四点变化，包含小权重乘极晚响应的部分。未独立复核上游全链，未运行 Lean 或 CI。
