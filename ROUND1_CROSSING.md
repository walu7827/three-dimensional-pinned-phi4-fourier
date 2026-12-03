# 第一轮　穿越时间的原净热、双力插入与一个交叉配对

目标是标准自由端面 slab 上的单位面积法向热流，先有限系统温差导数、再有限系统 DC，再令 $\epsilon^2 n\to\ell$，最后 $\ell\to\infty$。

本轮关口是记录时长 $t\asymp n$ 上的同浴 Hartree 减原链，而非在周期系统中计算电流自相关。

直接对端面温差源作双向 Duhamel 展开，并在同一观测量的初始动量导数表示中追踪一个四顶点相交配对。

所需估计是式 (12) 的带号误差趋零，常数要对 $M\asymp n,\epsilon^2n\to\ell$ 一致。

本轮检验固定法向谱指标后能否靠两条横动量得到 $\beta I=o(1)$，并检验完整三维标量积分在格点间距 $O(\beta)$ 时的上界。

代回原式的变化是单次谐插入已有消失率，双力谐配对的所有系数已定，固定法向取上确界这一步有临界规模的反例。

## 有限 slab 上的原量

取 $N=n+1$ 层，横截面为 $(\mathbb Z/M)^2$，$D=M^2$，长度单位为键长。$K=\nu^2 I+g(-\Delta_{\rm free,per,per})$，$\nu,g>0$。哈密顿量为 $(p^2+qKq)/2+\epsilon\sum q_i^4/4$（二次式指全格点内积）。本轮左右浴摩擦均取 1，每个端面格点有独立标准 Brownian 驱动，平衡温度为 1。一般平均温度 $T_0>0$ 下重标 $q,p$ 除以 $\sqrt{T_0}$，则这里的 $\epsilon$ 为物理四次系数乘 $T_0$，驱动为物理温差除以 $T_0$。电流和温差同乘 $T_0$，其比值不变。所研究的是这个参数趋零的次序极限。

设左右浴向内热量之差的一半为 $Q_t$。用 $\eta_i=1,-1$ 表示左、右端点，对两端面并集 $F$ 定义
$$
 \sigma=\tfrac12\sum_{i\in F}\eta_i(p_i^2-1),\quad
 C(s)=D^{-1}\langle\sigma,P_s\sigma\rangle_\mu,\quad
 V_t={\mathbb E_\mu Q_t^2\over 2tD}.
$$
$\mu$ 为真实 Gibbs。从这同一初态准备，在两浴温度 $1+\Delta/2,1-\Delta/2$ 下先对 $\Delta$ 求导。有限时间的源是 $\sigma=\mathcal V^*1$，因为 $\mathcal V=\frac12\sum\eta_i\partial_{p_i}^2$。因此净入热的响应率在记录上的均值恰为
$$
 {1\over tD}\partial_\Delta{\mathbb E_\Delta Q_t}|_0
 =\tfrac12-\int_0^t(1-s/t)C(s)\,ds=V_t. \tag{1}
$$
第一式来自浴的 Itô 漂移 $D\Delta/2-\sigma$。第二式也可直接验证。平衡路径和反演路径等分布，反演下净热变号（每个浴的 Stratonovich 热可由其端点运动和力恢复），偶函数 $\int\sigma ds$ 不变。两者之和是期望二次变差 $tD$ 的鞅。其平方期望给 (1)，也给 $0\le V_t\le1/2$。分母仅有一份面积。法向键热流取 $j_{i,i+e_1}=-g(p_i+p_{i+e_1})(q_{i+e_1}-q_i)/2$。在层能量平衡中横向通量求和消掉。有限时长净浴热与内部截面热量还差储能。

欲证 $G^{\rm prep}_{n,M}=\lim_{t\to\infty} V_t$ 存在并等于 $\partial_\Delta D^{-1}\langle\sum_{\rm section}j\rangle_{\rm NESS,\Delta}|_0$。后者需要实际 NESS、矩和对驱动的响应，以及识别该导数与准备极限。有限体积另有一个可直接检验的标量接合。取按面积及键数归一的平均法向流 $j_{\rm av}$，在同浴 OU 的中心二次式上解 $-L_H\phi=j_{\rm av}$。OU 稳定性来自耗散及逐层递推，端面全为零的无阻尼振动只能全为零。令 $r=B\phi$，有限驱动下 $L_{\epsilon,\Delta}\phi=-j_{\rm av}+\epsilon r+\Delta\mathcal V\phi$，末项系数为常数。若 NESS 存在且有足够矩，平稳配对并求导得 $G^{\rm stat}=\mathcal V\phi+\epsilon\partial_\Delta\pi_\Delta(r)|_0$。若准备响应极限存在且末端储能响应除以时长消失，则同式的导数换为准备泛函。两个导数的等值是待证的精确标量接合。另一可检验的充分接合是对局部截面流的稳态期望有可微分的长时极限，并控制储能响应除以时长。固定格点数的浴括号可逐层传播，全层横邻导数已知，向下一层的唯一未知项系数为 $g$。这仅支付括号生成部分，积分源的收敛和非零驱动稳态仍需论证。上述有限时间计算可先用能量截断、Duhamel 和高斯动量分部实施，有限系统平衡多项式矩使截断项消失。

## 两次力插入，包括 Gibbs 与传播误差

置 $K_H=K+3\epsilon\,{\rm diag}(c_i)$，$c_i=(K_H^{-1})_{ii}$，在 $3\epsilon/\nu^4<1$ 下由逆矩阵恒等式和 sup 范数压缩唯一存在，$c_i\le\nu^{-2}$ 且横向平移不变。记 $P^H,\mu_H$ 为同浴 OU 及其平衡态，$f_b=P_b^H\sigma$，$\Theta(q,p)=(q,-p)$，$B=-\sum_i (q_i^3-3c_iq_i)\partial_{p_i}$。以 $z=\alpha\epsilon^2>0,\ t=y/z,\ a_0=z\delta n,\ b_0=zBn$ 固定 $0<\delta<B<\infty$（上窗端点 $B$ 在算子语境以外使用）。设
$$
 {\cal W}k=\int_{a_0}^{b_0}ye^{-y}\int_0^{y/z}(1-zs/y)k(s)\,ds\,dy .
$$
损失 $L_{\rm mid}=\int ye^{-y}(V_t^H-V_t)dy={\cal W}(C-C_H)$，端点如上。固定正宽度全窗的两侧绝对费用合计至多 $[1-(1+a_0)e^{-a_0}+(1+b_0)e^{-b_0}]/2$。

以下配对除以 $D$ 一次。设
$$
 S_m(s)=D^{-1}\int_{a+b=s}\langle\Theta f_a,B f_b\rangle_m\,db,\quad
 H_{m,U}(s)=D^{-1}\int_{a+b+u=s}\langle\Theta U_u B f_a,B f_b\rangle_m\,da\,db .
$$
由 $P_s\sigma=f_s+\epsilon\int P_{s-b}B f_b\,db$ 和 $P_s^*=\Theta P_s\Theta$ 在真实 Gibbs 下再对另一槽展开。因 $f_s$ 是二次式，与 $\sigma$ 的配对只读纯动量系数，得到精确等式
$$
 L_{\rm mid}={\cal W}\{\epsilon S_H+\epsilon(S_\mu-S_H)+
 \epsilon^2 H_{H,P^H}+\epsilon^2(H_{\mu,P}-H_{H,P^H})\}. \tag{2}
$$
下标 $H$ 表示 $\mu_H$。最后两项的拆分仅为同量加减。没有用全体积 Gibbs 密度比的一致估计。

设 $x_i(a)=\langle q_i^2-c_i,f_a\rangle_H,\ Y_{ai}=\partial_{p_i}f_a,\ d_{ai}=\langle q_i Y_{ai}\rangle_H=-x'_i(a)/2$。最后恒等式来自 $L_H^*q_i^2=-2q_ip_i$ 和动量分部。Wick 配对给 $S_H=(3/2D)\sum_i(x_i*x_i)'$。从初态 $(K_H^{-1}e_i,0)$ 沿确定性阻尼漂移，有 $x_i(a)=\sum_{b\in F}\eta_b p_b(a)^2$，能量耗散给 $\int|x_i|\,da\le c_i/2$。对三角权重积分分部，再用卷积的 $L^1$ 界，
$$
 |\epsilon{\cal W} S_H|\le {3\epsilon z\over8D}
 (e^{-a_0}-e^{-b_0})\sum_i c_i^2
 \le {3\epsilon z(n+1)\over8\nu^4}(e^{-a_0}-e^{-b_0}). \tag{3}
$$
这是同一三维原量中尺寸一致的 $O_{\ell,\alpha}(\epsilon)$。

在 $H_{H,P^H}$ 内取平稳 OU 的两时向量，令 $X=q_i(u),\,Y=Y_{ai}(u),\,Z=q_j(0),\,U=(\Theta Y_{bj})(0)$，$c_{VW}=\mathbb E_H[VW]$。每个被积项（除以 $D$ 后对 $i,j$ 求和）的全部配对是
$$
 6c_{XZ}^3c_{YU}+18c_{XZ}^2c_{XU}c_{YZ}
   +18d_{ai}d_{bj}c_{XZ}^2 . \tag{4}
$$
证明是 $:X^3:Y=:X^3Y:+3d_{ai}:X^2:$，另一侧相同，二阶与四阶正交，四阶的 $4!$ 个配对按 $Y$ 是否连 $U$ 分为 6 和 18。这里的 $Y_{ai}$ 是端面解而非体测试。若 $E(a)$ 是 Hartree 漂移矩阵，则
$Y_{ai}(\xi)=\sum_{b\in F}\eta_b E^{pp}_{bi}(a)(E(a)\xi)_{p_b}$。
(4) 的换腿收缩也进入主碰撞的得失组合。单凭 Wick 图的画法不能把它丢入相交余项。


## 同一净热上的四顶点交叉

为区分换腿主碰撞与两次散射次序不同的交叉，直接对 (1) 的 $C(s)$ 在初始浴动量做两次标准正态分部。$J_{db}= \partial_{p_b(0)}p_d(s)$，$Z_{db}= \partial_{p_b(0)}^2p_d(s)$。同一起点、同一条噪声路径求导，有
$$
 C(s)={1\over2D}\sum_{b,d\in F}\eta_b\eta_d\,
 {\mathbb E}_\mu[J_{db}^2+p_d(s) Z_{db}]. \tag{5}
$$
固定有限系统、有限 $s$，可局部化变分方程。其前两变分由多项式因子乘 $\exp(C_s(1+\sup_{r\le s}\sqrt{H(r)}))$ 控制（固定 $\epsilon>0$）。小正数 $\theta$ 下 $L e^{\theta H}\le C_{D,\theta} e^{\theta H}$，停止后给出能量上确界的指数尾，允许撤去局部化。此论证的常数没有穿越时间一致性。

写 $R=e^{tL_H}$ 在一次坐标上的漂移矩阵（输出指标在前），把非线性变分力 $-3\epsilon(q_i^2-c_i)\delta q_i$ 迭代两次。记 $U_i(r)=q_i(r)^2-c_i$，$0<r_1<r_2<s$。第二次迭代中以自由初始切向解结束的项为 $(3\epsilon)^2\sum_{i,j}\int T_{db}(j,i;r)U_j(r_2)U_i(r_1)dr$，其中
$$
 T_{db}(j,i;r)=R^{pp}_{dj}(s-r_2) R^{qp}_{ji}(r_2-r_1) R^{qp}_{ib}(r_1). \tag{6}
$$
真实轨迹上的三次及以上返回留于 Duhamel 余项。取 (5) 平方中的两个这样的项，给另一轨 $i',j',r'$。将四个 $U$ 的真实期望精确写成同浴高斯路径期望加两者之差。在高斯项内，早接晚、晚接早，两个泡的具体贡献是
$$
 {4(3\epsilon)^4\over2D}\sum_{b,d,i,j,i',j'}\eta_b\eta_d
 \int T_{db}(j,i;r) T_{db}(j',i';r')
 H_{i j'}(r_1-r'_2)^2 H_{j i'}(r_2-r'_1)^2\,dr\,dr'. \tag{7}
$$
这里 $b,d\in F$，其余指标跑全 slab，两个三角形独立。$H_{ij}(u)=\mathbb E_H q_i(u)q_j(0)$，负时差按平稳延拓。每泡有 2 个配对。相同次序的两泡连接另计，是两梯级的一个分量。四点连成一环、同轨收缩、(5) 的 $p Z$、非高斯与更深迭代都仍在原式内。(7) 是用来估计 (2) 中路径返回的另一种展开，不能再加进 (2) 一次。

在每个横向位差采用 $D^{-1}\sum_k e^{ikx}\widehat f(k)$，$k\in(2\pi/M)\mathbb Z_M^2$。给第二轨取共轭 Fourier 表示。浴点 $b$ 的横坐标和令入射动量相等，$d$ 的和令出射动量相等。将两泡的横向传递记 $u,v$（泡内仍各有一条卷积和）。两轨逐段的动量是
$$
 (p,\ p+u,\ p+u+v),\qquad(p,\ p+v,\ p+u+v).
$$
所以在固定 $p$ 时，$k=p+u,\ h=p+v$ 独立，末段是 $k+h-p$。净热中余下的是归一化的 $D^{-3}\sum_{p,k,h}$ 和每泡各自的归一化内和。固定 $p$ 也不应再固定出射动量。法向没有同样的浴点求和。对镜面对称的保守 Hartree 法向基 $\phi_m$（镜面奇偶性 $\pi_m=\pm1$），签名端口的确切矩阵元为
$$
 \phi_m(1)\phi_l(1)-\phi_m(N)\phi_l(N)
 =(1-\pi_m\pi_l)\phi_m(1)\phi_l(1).
$$
同奇偶配对消掉，异奇偶配对保留。阻尼是两面**和**的有限秩矩阵，与镜面反射对易，通常在每个奇偶块内混合法向模。故绝对值积分的反例不能解释为原带号热流的下界。

### 三预解式代入和实际损失

(6) 的每条延迟线有因果 Laplace 核。用逆变换可在单个时段上取实部宽 $\beta\asymp1/n$，截断时 $e^{\beta s}=O_{\delta,B}(1)$。例如 $R^{qp}$ 的矩阵变换为
$[z'^2+z'\Gamma+K_H(k_\perp)]^{-1}$，$R^{pp}$ 为 $z'$ 乘该逆，$\Re z'=\beta$。对 (7) 两个中段和第一轨末段，其横参量依次正是 $k,h,k+h-p$。测试标量极点估计时先看保守传播分量，即在矩阵预解式恒等式中取零阻尼项，其余端面校正保留。令 $D_n$ 为法向 $K_H(0)$，其特征值 $\lambda_j\ge\nu^2$ 与横动量无关。在固定三个法向指标的同号频率分支，三条线产生的绝对值因子为
$$
 I_M={1\over M^4}\sum_{k,h\in{\cal K}_M}
 r_\beta(\alpha_1-\omega_1(k))\,
 r_\beta(\alpha_2-\omega_2(h))\,
 r_\beta(\alpha_3-\omega_3(k+h-p)), \qquad
 r_\beta(x)=(x^2+\beta^2)^{-1/2}, \tag{8}
$$
$\omega_j(k)^2=\lambda_j+2g(2-\cos k_y-\cos k_z)$。$R^{qp}$ contributes a bounded residue $1/(2\omega_j)$ and $R^{pp}$ a residue of modulus $1/2$. Equation (8) is the proposed uniform subintegral estimate with all other factors set aside. The other three causal lines, bubble spectra, normal indices and signed face sums still enter (7).

Take even $M$, $p$ on $k_y+k_z=\pi\pmod{2\pi}$, and $\alpha_j=\sqrt{\lambda_j+4g}$. The line contains $M$ mesh points. For $k,h$ on it, $k+h-p$ lies on it too. Therefore
$$
 I_M\ \ge\ M^{-2}\beta^{-3},\qquad \beta I_M\ge (M\beta)^{-2}. \tag{9}
$$
The choice $\beta=1/n,\ M=n$ gives a lower bound of one along even sizes. With continuous transverse momenta, two tubes of width $c\beta$ have product measure $\gtrsim\beta^2$. Every point in the tubes has all three frequency errors $O(\beta)$, giving $I_\infty\gtrsim\beta^{-1}$ as well. The obstruction persists at arbitrary choices of the three normal eigenvalues after choosing the corresponding energies. This is a failure of a supremum in $p,\alpha$ and in the normal labels, even before estimating the reflected terms. Neither the measure of such external $p$'s nor the signed exterior weights were lower-bounded. It does not determine the size of (7).

For comparison apply Lukkarinen, Assumption 2.1, Eq. (2.2)–(2.4) and Theorem 2.3, to the **bulk** $\Omega(K)^2=\nu^2+2g\sum_{a=1}^3(1-\cos K_a)$. Its eight critical points have nonsingular diagonal Hessian. Integrating $|\nabla\Omega|^{-3}$ outside a gradient cutoff costs at most one logarithm. On an affine plane, the restrictions of the characters with frequencies $\pm e_j$ are given by their tangential projections. If the normal is a coordinate direction, the other two cosines have distinct nonzero frequencies. Otherwise cancellation of every nonzero restricted character requires a coincidence of projections, forcing the normal parallel to some $e_i\pm e_j$ or $e_i$; in the former case the unused third character is distinct and nonzero. Thus no plane is constant. Changing the sign of the second integration variable uses the even dispersion. For two independent full bulk momenta $K,H$ and a fixed $P$, the theorem gives
$$
 \int r_\beta(\alpha_1-\Omega(K))r_\beta(\alpha_2-\Omega(H))
 r_\beta(\alpha_3-\Omega(K+H-P))\,dK\,dH
 \le C(1+|\log\beta|)^b\beta^{-1+\gamma},\quad \gamma>0. \tag{10}
$$
Haar measures have total mass one. This estimate also bounds the *normalized positive mesh sum* up to a constant when all bulk mesh spacings are $O(\beta)$. On each product cell each frequency moves by $O(\beta)$, so the grid value of each reciprocal is at most a fixed multiple of every value in that cell. This pays the finite mesh for this particular upper bound, including $M\asymp n$, $\beta\asymp n^{-1}$. It supplies neither convergence of a signed collision sum to a coarea integral nor conversion of the normal matrix weights in (7) into Haar measure.

A further way to locate the loss in (9) is to leave the incident transverse momentum integrated. With unit exterior weight the map $(k,h,p)\mapsto(k,h,k+h-p)$ is a measure-preserving bijection on the finite group. Thus this average of (8) is the product of three single-resolvent means, each $O((1+|\log\beta|)^2)$ for $M\beta\gtrsim1$. Indeed the two-dimensional dispersion is uniformly Morse for $\lambda$ in the compact pinning band. Away from saddles the local density is bounded, at a saddle the coordinates $x y$ give a logarithmic density, and convolution with $r_\beta$ costs at most a second logarithm (or use a dyadic energy decomposition). The same cell comparison proves the grid bound. Consequently a bounded remaining weight uniform in the incident $p$ would restore smallness of this scalar factor after multiplication by $\beta$. In (7) the incident lines and two bubbles have their own resonances. Replacing their weight by a bounded constant is unpaid.

Source for the continuum estimate: [Lukkarinen, pp. 3–5](https://arxiv.org/pdf/math-ph/0604049).


## 预定梯形项的带号读数

以下给出可以和原量比较的数值表达式，并在单位 $\nu=g=1$ 的标准立方体证明一个有限穿越窗内的**有效方程单碰撞系数严格非零**。取 $dk$ 为三维归一 Haar，$k_3=k_0+k_1-k_2$，$s=(+,+,-,-)$，$\Phi=\sum s_i\Omega_i$。沿用原微观变量 $h=\Omega\,\delta n_{\rm ph}$，在正则共振面预定
$$
 q_3(h)={9\pi\over16}\int\delta_{\rm reg}(\Phi)
 {|\sum_i s_i\Omega_i h_i|^2\over\prod_i\Omega_i^2}\,dk_0dk_1dk_2,\quad
 v_1=g\sin(k_{\rm n})/\Omega(k).
$$
此处 $v_1(k)$ 中的角度是 $k$ 的法向分量。系数是待识别的预测，不能用测得的热流来选定。带正质量的 $\Omega$ 严格次可加，因为格点弦长向量逐分量满足三角界，再对 $(\nu,\text{弦长向量})$ 用欧氏三角不等式（两份质量严格大于一份）。这排除 $1\leftrightarrow3$ 共振。$1,1/\Omega$ 是四腿差的零方向。

标准参数下这个正则面形式在 $L^2$ 上有界。具体地，固定一腿，用正的 Poisson 近似替代能量 delta。其余三腿在动量约束下的相位积分，是三个自由传播核的空间 Fourier 系数乘积之和，再乘模一相位。在时间 $r$ 上，一核的 $\ell^\infty$ 范数至多 $C(1+|r|)^{-7/6}$，另两核的 $\ell^2$ 范数各为一，故正则化单腿边际密度一致有界。这里先做无权边际，$\Omega_i^{-2}$ 等光滑因子由正性和 pinning 有界性控制。时间 Fourier 反演绝对可积，常数与固定腿和正则化宽度无关。在正则面紧子集用 coarea 再穷竭，正性给同一个上界，四腿置换对称。故 $q_3(h)\le C\|h\|_2^2$，可由有界自伴 $A_3\ge0$ 表示。这用到了单位参数无限晶格的自由色散估计。有限 slab 的衰减、完整碰撞极限的奇异部分、或逆算子的有限性均有各自的证明义务。[Cuenin–Ikromov, Theorem 1, (6)](https://arxiv.org/pdf/2011.12076)

在动力学坐标 $x\in(0,\ell),\ \tau=\epsilon^2t$，$h_a$ 解
$(\partial_\tau+v_1\partial_x)h_a=-a A_3 h_a$，零初值，入板值 $h_{\rm in}=R h_{\rm out}+(1-R)\eta/2$。$a$ 仅为计数碰撞插入的标量，待匹配的是 $a=1$。给定横模后，无耗散内部的谐端方程等于一维方程以 $\nu^2+2g(2-\cos k_y-\cos k_z)$ 为 pinning 平方，因此在 $\theta=|k_{\rm normal}|$ 上
$$
 R={ (1-\cos\theta)^2+(z_b-\sin\theta)^2\over
 (1-\cos\theta)^2+(z_b+\sin\theta)^2},\qquad z_b=\Omega/g .
$$
定义 ${\cal B}f=\frac12\sum_{b=L,R}\eta_b\int_{\rm out}|v_1|(1-R) f_b\,dk$ 和浴读数 $J_a(\tau)=\frac12\sum_b\eta_b\int_{\rm out}|v_1|(1-R)(\eta_b/2-h_{a,b})\,dk$。$\bar J_a(\tau)$ 是从零至 $\tau$ 的时间平均。令 $U_0$ 是齐次反射的输运半群，$\vartheta$ 反演法向动量。输运的 Green 公式给
$\int_0^t{\cal B}U_0(r)f\,dr=(\vartheta h_0(t),f)_{x,k}$，因为反演把入、出射互换，非齐次边界项正好是 $\eta_b(1-R)/2$。也可先在有限次反射的特征线上求和，再按 $L^2$ 收缩取极限。对 $h_a-h_0$ 用 Duhamel，并先对读数时间积分，得
$$
 \bar J_0(\tau)-\bar J_a(\tau)
 =-{a\over\tau}\int_0^\tau(\vartheta h_0(\tau-r),A_3 h_a(r))_{x,k}\,dr .
 \tag{11}
$$
一梯级的预定值是在右侧用 $h_0(r)$ 取代 $h_a(r)$ 后 $a$ 的系数。有界 $A_3$ 和收缩传播确保每个固定 $\tau$ 可作此导数。完整梯形求和的目标则取 $a=1$。

这个负号可以独立判定。在相同两浴下，零碰撞稳态
$h_{\rm bal}(k)={\rm sgn}(v_1)(1-R)/(2(1+R))$。每个非掠射特征线上，反射次数趋无穷且 $R<1$，故 $h_0(r)\to h_{\rm bal}$ 于 $L^2_{x,k}$（支配函数 $1/2$）。将该强收敛代入 (11) 的单插入时间平均，因 $\vartheta h_{\rm bal}=-h_{\rm bal}$，其极限为 $+\ell q_3(h_{\rm bal})$。取入模 $(\pi/2,\pm y,0)$ 与出模 $(-\pi/2,\pm y,0)$，例如 $y=\pi/3$。四个频率相等，法向动量按倒格矢 $2\pi$ 守恒，入、出速度的法向分量异号，故 $\nabla\Phi\ne0$。四腿差为 $4\Omega h_{\rm bal}(\pi/2,y,0)>0$，连续性给共振面一片正测度的严格正贡献。因此每个固定 $\ell>0$ 存在有限 $S(\ell)$，对所有 $\tau>S(\ell)$，**单插入系数**至少为 $\ell q_3(h_{\rm bal})/2$。选择固定 $\delta\ell>S(\ell)$ 的中窗即可得到带正权的非零候选。该符号证明的范围是有效方程单次插入与上述窗；全阶梯形和原链的符号仍开放。未用外推数值来定符号。

对选定固定窗，完整主项 ${\cal L}_{A,\rm mid}=
\int_{\alpha\delta\ell}^{\alpha B\ell} y e^{-y}(\bar J_0-\bar J_1)(y/\alpha)\,dy$。显式余项要求是对每个固定 $\ell,\alpha,\delta,B$ 和固定 $0<c<C<\infty$，在 $c n\le M\le C n,\epsilon^2 n\to\ell$ 的所有序列上，
$$
 \left|{\cal W}\Big[\epsilon(S_\mu-S_H)+\epsilon^2H_{H,P^H}
       +\epsilon^2(H_{\mu,P}-H_{H,P^H})\Big]-{\cal L}_{A,\rm mid}\right|
       =o(1). \tag{12}
$$
若选择逐图证明，要同时识别全部梯形/自能/得失项、对所有余图和截断余项的**合计**给 $o(1)$，并识别谐端响应为相同的零碰撞基准。带号组合估计也可直接支付 (12)。单个 (7) 的小界仍然未证。正宽全窗匹配后尚需在两层模型分别撤宽或控制带号撤宽差，先在有限 $n,M,\epsilon$ 定义 DC。最后需要 $K_{3,11}=\langle v_1,A_{3,-}^{-1} v_1\rangle$ 有限且正，以及大 $\ell$ 的有效端面定理；逆矩按谱积分解释。

## 与现有证明的接合

- 一维论文 §§3、7–9 固定了变量、场源及准备响应。有限时间分部、能量平衡、Duhamel 和 OU 端解已按面积用于 (1)–(6)。法向反射奇偶分解和 $w=|v_1|(1-R)/(1+R)\asymp v_1^2$ 在每个横模上保留。三维全碰撞核、逆矩、非线性端面与入射噪声相关、有限 DC/NESS 仍需证明。多不变量的 Milne 匹配若用在首阶，只需控制端面费用为 $o(\ell)$ 的电阻；精确常数偏移和二阶接触长度留给更细的展开。[一维论文固定源](https://github.com/walu7827/hilbert-sixth-fourier/tree/f0f6a712b53cfe6211fbde6b127e217097a61c76/papers/heat_transport_20261101/unified_fourier_b2_bridge)
- Bricmont–Kupiainen 在三维格点与两个浴平面上研究平稳层级。其法向周期的双平面几何与无限横向平移有助于构造频率变量；他们的 Fourier 结果建立在闭合方程上，其中连通六点项及若干自能和阻尼项被省去。(2)、(5)、(12) 必须计入这些返回对实际净热的影响。[长文](https://arxiv.org/abs/math-ph/0605062) · [短文式 (7)–(10)](https://arxiv.org/pdf/math-ph/0609002)
- Deng–Hani 按动力学时间分层，携带跨层配对历史并辨认主图。这种组织 Duhamel 时间单纯形的方法可直接使用。其定理处理周期连续空间 NLS 的齐次随机波场；这里需对离散晶格色散、同浴 Gibbs 高阶累积量和阻尼端面上的每一次重返重做估计。层间重置为独立 Gaussian 会漏掉 (2) 的末项。[Deng–Hani](https://arxiv.org/abs/2311.10082)
- R404 的记录时钟和一次插入以当地只读原件核对。同步记录仅保留路径引用：`g4-clock-proof-20261126/kinetic_memory_wall/reviews/20261127/OPEN_CHAIN_NET_HEAT_TIME_WINDOW.md`（与指定三维工作树同一上级目录）。

回到原始中窗，(3) 已消去可能贡献常数的单次谐插入。(11) 给出标准参数下非零的单梯级窗读数。(9) 排除了逐法向模、逐入射横动量取上确界的估计。下一次计算须把 (7) 的两条入射传播线和有符号端面矩阵放在同一平均中，判断它们在平直线 $M^{-1}$ 邻域的实际权重。


## 代回原量后，平直线上的入射热量可以整体删去

对上一段提出的端面权重问题，先把同一个端面投影直接施加到原净热，而不先对 (7) 取绝对值。设 $S=-S\subset{\cal K}_M$，$P_S$ 为实正交 Fourier 投影，秩 $m=|S|$。两面都用此投影。对每面 $b$，取 Stratonovich 的投影热
$$
 dQ_S={1\over2}\sum_{b=L,R}\eta_b
       (P_S p_b)\cdot(-p_b\,dt+\sqrt2\circ dW_b).
$$
这里 $p_b,W_b$ 是整面向量。于是 $Q_S+\int\sigma_S ds$ 是鞅，
$\sigma_S=\frac12\sum_b\eta_b(p_b^T P_Sp_b-m)$，其期望二次变差为 $mt$。投影热仍是反演奇的路径泛函，因为浴冲量等于该面 $dp_b+\partial_{q_b}H\,dt$，反演后冲量测度取相反时序且不变号，速度变号。积分 $\int\sigma_S ds$ 为偶，二者正交。故 $\mathbb E Q_S^2\le mt$，同理 $\mathbb E Q^2\le Dt$，对真实四次 Gibbs 与同浴 Hartree 均成立。

将上式与未投影鞅极化，交叉二次变差期望为 $mt$，且 $\langle\sigma_S,P_s\sigma\rangle=\langle\sigma,P_s\sigma_S\rangle$ 由动量反演成立。因此只在**发送端**施加投影时，响应为
$$
 V_{S\to F}(t)={\mathbb E Q_S Q\over2tD}
 = {m\over2D}-{1\over D}\int_0^t(1-s/t)
        \langle\sigma_S,P_s\sigma\rangle_\mu\,ds,\qquad
 |V_{S\to F}(t)|\le\tfrac12\sqrt{m/D}. \tag{13}
$$
在 (5) 中这相当于将两个初始动量导数的面上单位配对换成 $P_S$，故筛选的就是 (7) 两轨的共同入射横动量 $p$，所有出射通道仍然读入。令 $L_{\rm mid}^{S^c}$ 只在发送端保留其补集。由于窗权积分至多 1，完全原动力学中有
$$
 |L_{\rm mid}-L_{\rm mid}^{S^c}|\le\sqrt{m/D}.
 \tag{14}
$$
选 $S$ 为两族平直线 $p_y\pm p_z=\pi$ 距离至多 $w$ 的带，逐行格点计数给 $m/D\le C(w+M^{-1})$。所以 (12) 的实际左侧可切去宽 $w$ 的坏入射集合，总代价 $O(\sqrt{w+M^{-1}})$，在 $w\asymp\beta\asymp n^{-1}$ 时为 $O(n^{-1/2})$。也可先固定 $w>0$，在补集估计后才令 $w\downarrow0$，这样允许补集常数依赖 $w$。这条结论对所有记录时长、耦合、尺寸成立。它依靠图之间的带号合计，无法用于单独给 (7) 绝对值乘同一因子。特别是保留 $S^c$ 后，仍需估计接近平直的内部线、法向混合以及 Gibbs 余项。

至此回到 S1，已付差额为式 (3) 与 (14)。下一项在补集保留 $w$ 检验三个横向能层的卷积，追踪法向和端面权重能否在先取尺寸极限时保住严格增益。
