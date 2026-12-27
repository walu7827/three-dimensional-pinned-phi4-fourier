# 第一百轮　同一余力在多个等待尺度的传递

目标仍为三维真实板先取逐板直流，再接到固定动力学厚度的预定电导。

本轮关口是[式 (2483)](ROUND99_DELAYED_HEAT.md) 两种传递符号在全部中间尺度上的积分差。

直接测试这些尺度能否共享同一估计，保留原浴热和余力的真实传播。

原板的 Gibbs、时间反演、两面浴、面积归一及极限次序均不变。

先处理能对全区间求和的项；单个尺度的正负读数小不能当成原前提已消除。

代回原式后的变化与仍未闭合的读数见文末。

## 1. 对两个浴的全部动量方向作同一次时间 Fourier 变换

仍取 (2460)–(2461) 的单位参数、穿板时钟 $K=-nL$ 及 $X=\sqrt n\,\partial_{p_F}$。$h_a=\eta_a p_a/(2M)$，左右面的 $\eta_a$ 分别为 $1,-1$，$X^*h=B$，$\|h\|^2=1/2$。以下复内积对第二槽线性。$s=\Re z>0$，记 $R_z=(z+K)^{-1}$，置
$$
 u_z=R_z B,\quad D(z)=h-Xu_z,\quad U(z)=h-2Xu_z,\qquad
 F(z)=\langle h,D(z)\rangle=\tfrac12-\langle B,R_zB\rangle .
 \tag{2484}
$$
$G=F(0)$ 是原板逐板直流，$d_0=h-Xu_0$，$d_p=h-Xp$，$g_p=\langle h,d_p\rangle$。这里 $p$ 始终由 R99 的有限多项式构造。逐板真解 $u_0$ 只用于核对真实直流端。所有频率均为穿板时钟上的**普通时间频率**；(2385) 的自伴算子谱参数是另一个变量。

两次使用 $B=(z+K)u_z$，由 $K+K^*=2X^*X$ 的形式恒等式得到
$$
 \|h\|^2-\langle U(z),U(z')\rangle
 =2(\bar z+z')\langle u_z,u_{z'}\rangle,\qquad
 \|D(z)\|^2=\Re F(z)-s\|u_z\|^2 .                                  \tag{2485}
$$
特别 $D$ 为有界解析向量，所有板的界相同。它也有直接测量意义。对浴面实向量场 $f$，取实际浴驱动的测试鞅 $dM_f=\sqrt2 f(X_t)\cdot dW_t$，这里 $X_t$ 在鞅记号中指整板状态。净热 $dY=-B(X_t)dt+\sqrt2 h(X_t)\cdot dW_t$。单位时长早端 $dM_f$ 与晚端 $dY$ 的因果相关核在正延迟 $t$ 为 $-2\langle f,XP_tB\rangle$，瞬时项的完整原子为 $2\langle f,h\rangle$。这是对 $P_{t-r}B(X_r)$ 在早段取鞅协变再用平稳性，先取光滑测试，最后按平方范数延拓。因此核的单边变换为 $2\langle f,D(z)\rangle$。其中包含两面的全部位置和依赖当前状态的浴噪声权重。

对原板任一实 $f$，单边半群的耗散与 Hilbert 空间 Plancherel 给出
$$
 \int_{\mathbb R}\|X R_{s+i\omega} f\|^2\,\frac{d\omega}{2\pi}
 =\int_0^\infty e^{-2st}\|XP_t f\|^2dt\le \tfrac12\|f\|^2 .
 \tag{2486}
$$
这一变换使用标准的[向量值 Plancherel 定理](https://link.springer.com/chapter/10.1007/978-3-030-89397-2_5)。能量式可先在生成元域积分，再由稠密性延拓。对于 $s=0$，左端定义为 $XP_t f$ 的因果 Fourier 变换，$s\downarrow0$ 时在 $L^2(d\omega)$ 强收敛。以下虚轴式均用这个边值，不假设全空间在每个虚轴点可逆。对闭扇形的积分可先避开虚轴，再取边值。具体地，固定板时 $B$ 的可积半群范数由 [R31 (309)](ROUND31_LOW_FREQUENCY.md) 给出。$u_z$ 连续到闭半平面，在 $\Re z=0$ 的极限仍满足 $K u_z=B-zu_z$，由生成元闭性和能量式 $Xu_z$ 也连续。这也给出 (2484) 对热源的逐点解释。

## 2. 两个频段上可求绝对值再积分

写 $\delta=e^{-bk}$，$a=n/T_{\rm dc}$，其中 $T_{\rm dc}$ 取 [R94 (2360)](ROUND94_RETURN.md)。任取 $0<q<b_1$。因为 $Kp=B+w$，
$$
 D(z)-d_p=XR_z w+zXR_z p,\qquad
 \int_{q\le|\omega|\le b_1}\|D(i\omega)-d_p\|\,\frac{d\omega}{|\omega|}
 \le C(\delta/\sqrt q+\sqrt{b_1}).                                  \tag{2487}
$$
第一项按 (2486) 乘 $(\int_q^\infty \omega^{-2}d\omega)^{1/2}$，第二项乘 $\sqrt{b_1}$。故例如 $q=k\delta^2,\ b_1=1/k$ 时，全部频率的**绝对**误差合计为 $O(k^{-1/2})$，且同时控制所有单位浴测试。这里没有支付频带的对数长度。

直流一端也有向量估计。由 $B=\sqrt n D_-$ 及穿板时间换元，(2360)–(2361) 给
$$
 \int_0^a\|u_s\|^2ds=O_m(n^{-m}),\qquad
 \|u_0\|\le n^{-1/2}[C\sqrt{n\log n}]^{n/2}.
 \tag{2488}
$$
在 $t\le|\omega|\le2t$，用 $p=u_t,\ w=-tu_t$ 代入 (2487) 的证明，得到和 $d_t=h-Xu_t$ 比较的代价 $C\sqrt t\|u_t\|$。此处只比较两次真实读数，未用真解构造试探。正轴上 $\|XR_s f\|\le\|f\|/(2\sqrt s)$，由能量完成平方。因此
$$
 \|d_t-d_{t/2}\|\le C\sqrt t\|u_{t/2}\|,\qquad
 t\|u_t\|^2\le 8\int_{t/2}^{t}\|u_r\|^2dr.                         \tag{2489}
$$
后式由 $u_t=(I-(t-r)R_t)u_r$。将 $(0,a]$ 二等分到第一次 $t_*=2^{-J}a\le n^{-2n}$ 为止。只有 $J=O(n\log n)$ 段。所有相邻差的平方和由 (2488)–(2489) 控制，包含最后一段的 $[t_*/2,t_*]$；Cauchy 给每个 $d_t-d_{t_*}$ 至多 $\sqrt J$ 乘该平方和的平方根。并有 $\|d_{t_*}-d_0\|\le C\sqrt{t_*}\|u_0\|$。每段到 $d_0$ 的常数误差乘 $\log2$ 后加至多 $J$ 次，仍小于任意固定负幂。在最低频段直接用 $D(z)-d_0=zXR_z u_0$ 及 (2486)，费用至多 $C\sqrt{t_*}\|u_0\|$。由此
$$
 \int_{0<|\omega|\le a}\|D(i\omega)-d_0\|\frac{d\omega}{|\omega|}
   +\|d_a-d_0\|+\sqrt a\|u_a\|=O_m(n^{-m}) .                      \tag{2490}
$$
$O_m$ 总是指每个固定 $m$ 分别成立。在上式吸收多项式损失以前，(2488) 要取更高幂。该结论也容许测试方向随时间频率、板厚作可测变化；不只控制正实宽度的标量读数。

## 3. 中间区间只留下九十度相移的跨面信号

令 $0<\theta\le\pi/2$ 固定。沿正实轴从 $a$ 至 $q$，沿外圆弧转过 $\theta$，再在射线上返回，最后经内弧闭合。对 $D(z)dz/z$ 的虚部作 Cauchy 积分，由正实轴上 $D$ 为实向量得
$$
 \int_a^q \Im D(r e^{i\theta})\,\frac{dr}{r}
 =\int_0^\theta\Re\{D(q e^{iv})-D(a e^{iv})\}\,dv .                \tag{2491}
$$
对 $\Re z>0$，$\|XR_z f\|\le\|f\|/(2\sqrt{\Re z})$。在外弧应用 (2487) 的恒等式；在内弧写 $D(z)-d_a=(z-a)XR_z u_a$。因 $\int_0^{\pi/2}(\cos v)^{-1/2}dv<\infty$，取 $q=k\delta^2$ 得
$$
 \left\|d_p-d_0-\frac1\theta\int_a^q\Im D(r e^{i\theta})\frac{dr}{r}\right\|
 \le C_\theta(\sqrt q+\delta/\sqrt q)+O_m(n^{-m}) .
 \tag{2492}
$$
特别在虚轴上，令 $B_\sigma=\sqrt n A_\sigma=X^*h_\sigma$，$h_\sigma$ 只取该面、无正负号，$h=(h_L-h_R)/2$。置 $e=(H-\mu H)/(2M\sqrt n)$，$B_+=(B_L+B_R)/2=Ke=K^*e=X^*(h_L+h_R)/2$。镜像给 $\langle B_R,R_zB_L\rangle=\langle B_+,R_z B_+\rangle-\langle B,R_zB\rangle$。因 $XR_zB_+=Xe-zXR_z e$，整个 $(0,q)$ 上 $\Im\langle B_+,R_{i\omega}B_+\rangle$ 的 $d\omega/\omega$ 绝对积分至多 $C\sqrt q\|e\|$。所以
$$
 G-g_p=-\frac{2}{\pi}\int_a^q
 \Im\langle B_R,R_{i\omega}B_L\rangle\,\frac{d\omega}{\omega}
 +O(k^{-1/2})+O_m(n^{-m}).                                         \tag{2493}
$$
方向、系数和负号均取自 (2491)，Fourier 约定为 $e^{-i\omega t}$。这是实际跨面延迟热相关的正弦分量；余弦分量不进入差额。共同温度储能在整个频段上的删除已逐项取绝对值。没有声称中间区间的余弦或正弦振幅逐点小。

## 4. 同时删除许多可能的源端点

令 $V_l=\Pi_{\le l}v,\ Z_l=B-KV_l$ 取 [R91 (2272)–(2273)](ROUND91_FLUX.md) 的全部偶数边 $4\le l\le J_0$。不同 $Z_l$ 各自仅占两阶。这一步仍用 R91 的 $J_0$，不把它扩大到 R99 的 $d$。由指数尾 $\sum_{l>4}\|V_l-V_{l-2}\|\le C$。逐边用预解恒等式，注意 $XV_l$ 为实，然后对这条累加列先作望远镜，再用 (2486) 与 Minkowski，得到
$$
 \int_0^q \sup_l\|\Im XR_{i\omega}Z_l-\Im XR_{i\omega}B\|
                  \frac{d\omega}{\omega}
 \le\sqrt q\left\|\sup_l\|XR_{i\omega}V_l\|\right\|_{L^2(d\omega)}
 \le C\sqrt q .                                                      \tag{2494}
$$
这里积分的右侧 $L^2$ 可在整个实轴取。加入 $V=p,Z=-w$ 仍只付同阶费用。由此在每个频率可独立选择哪条两阶边来读取 (2492)；即使先看信号再选，误差也已经在所有边上同时积分。这比对 $O(n\log n)$ 个等待尺度各付一次固定误差更强。对于标量，令 $b_l(\omega)=\Im\langle h,XR_{i\omega}Z_l\rangle$。取使 $|b_l|$ 最小的首个指标 $l(\omega)$，由 (2492) 和 (2494)
$$
 G-g_p=\frac{2}{\pi}\int_a^q b_{l(\omega)}(\omega)\frac{d\omega}{\omega}
             +O(k^{-1/2})+O_m(n^{-m}) .                              \tag{2495}
$$
只有在各条边都实际传输的频率上，其最小振幅才会大。不能从初始两阶支持互不相交推出传播后的相移互不相交。取 $Z=-w$ 时也保留真实余力的全部回返。

两槽可以分别选边，有一个可求绝对值的做法。取固定 $\theta=\pi/4$，$z=r e^{i\theta}$，对实输入、测试以下用复双线性延拓。因 $\Theta K\Theta=K^*$、$\Theta B=B$，置 $m(z)=\langle B,R_zB\rangle$，两次展开得
$$
 \begin{split}
 m(z)-\langle\Theta Z_i,R_z Z_j\rangle
 ={}&\langle B,V_j\rangle+\langle\Theta V_i,Z_j\rangle
 -z\langle B,R_z V_j\rangle-z\langle\Theta V_i,R_z B\rangle\\
 &+z\langle\Theta V_i,V_j\rangle-z^2\langle\Theta V_i,R_z V_j\rangle .
 \end{split}                                                        \tag{2496}
$$
第一行前两项为实数。另外 $\langle\Theta V_i,R_zB\rangle=\langle B,R_z V_i\rangle$，使用 $\|XR_z\|\le C/\sqrt r$ 及 $\|R_z\|\le C/r$。因此在每个 $r\le q$，右端虚部的绝对值在所有 $i,j$ 上同时至多 $C(\sqrt r+r)$。这些界与 $Z_i,Z_j$ 可能很大的体范数无关，可在两槽逐频率挑选。例如在 $|i-j|\ge4$ 的所有配对中选使 $|\Im\langle\Theta Z_i,R_z Z_j\rangle|$ 最小的一对（同值按字典序）。由 (2492) 得
$$
 G-g_p=\frac4\pi\int_a^q\Im\langle\Theta Z_{i(r)},
                     R_{r e^{i\pi/4}} Z_{j(r)}\rangle\,\frac{dr}{r}
 +O(k^{-1/2})+O_m(n^{-m}).                                          \tag{2497}
$$
也可要求两阶间距随板厚增长，只要候选集非空。增益在于即使每个频率选的两阶不同，**全区间**所有端点更换的总费用只有 $O(\sqrt q+q)$。倾斜射线的核为 $e^{-rt/\sqrt2}\sin(rt/\sqrt2)$，仍是原半群的带号读数。没有在虚轴上使用 $C/r$ 的体预解界。

还有一项对未知量的符号检查。设 $J=(2/\pi)\int_a^q\Im D(i\omega)d\omega/\omega$，$U_p=h-2Xp$。由 (2485) 及逐板 $u_0$ 有 $\|U(0)\|^2=\|h\|^2$，而 $\|U_p\|^2=\|h\|^2+4\langle p,w\rangle$。以 $U(0)=U_p-2J+O(k^{-1/2})+O_m(n^{-m})$ 代入，得
$$
 \langle U_p,J\rangle=\|J\|^2+O(k^{-1/2})+O_m(n^{-m}).             \tag{2498}
$$
特别试探所给的单一浴方向 $U_p$ 测得的累积相移不能有非消失的负极限。若该方向读数趋零，全部浴方向同时接合；这只是充分条件。原目标只要求 $\langle h,J\rangle\to0$，这里没有将更强条件加入验收。

## 5. 在剩余频段内删除不匹配的等待时间

(2493) 仍可能把每个频率与所有等待时间相配。这两种尺度可以在整个中窗同时限制。令 $m(z)=\langle B_R,R_zB_L\rangle$（本节只用跨面读数），$C(t)=n c_{LR}(nt)$，$H(t)=\int_0^t(t-u)C(u)du=tW(t)$。由 (2464) 和 [R98 §4 的储能界](ROUND98_FACE_RETURN.md)，$|W(t)|\le1/2$。固定板的相关可积。令
$$
 g(v)=\frac{e^{\pi^2/8}}{\sqrt{2\pi}}e^{-(\log v)^2/2}
           \cos\!\big(\tfrac{\pi}{2}\log v\big),\quad
 \Psi(x)=\int_0^\infty g(v)\sin(vx)\frac{dv}{v},\quad
 \int_0^\infty v^s g(v)\frac{dv}{v}=e^{s^2/2}\cos(\pi s/2).
 \tag{2499}
$$
最后一式为高斯积分，给单位总质量和所有正奇数阶矩精确为零。$g$ 可取负值，这些消去不能用正的频率平均替代。置 $a'=a/k,\ q'=kq$。在 (2493) 中把频率积分换成下式，误差仍是 $O(k^{-1/2})+O_m(n^{-m})$：
$$
 \int_{a'}^{q'} A(r)\,\frac{dr}{r},\qquad
 A(r)=\int_0^\infty g(v)\Im m(irv)\frac{dv}{v}
     =-r^2\int_0^\infty H(t)\Psi''(rt)\,dt .                      \tag{2500}
$$
确实先扩大到 $[a',q']$。$m$ 与 $F$ 的虚部在 $(0,kq']$ 上的绝对差积分由共同储能界至多 $C\sqrt{kq'}$。用 (2487)、(2490)，$(0,a]$ 以及 $[q,kq']$ 上的 $\Im m$ 绝对对数积分为 $O(k^{-1/2})+O_m(n^{-m})$。对于 $1/k\le v\le k$，对比 $[va',vq']$ 和 $[a',q']$ 的两个端点，所扫的差均在上述两段之内。其余 $v$ 的端点差至多 $2|\log v|\,\sup|\Im m|$；这个上界**不含**中窗长度。由 $B_\sigma=X^*h_\sigma$ 和能量式 $\|XR_z B_L\|\le\|h_L\|$，上确界至多一。高斯尾因此只花 $O(e^{-c(\log k)^2})$。最后用 $H''=C$ 和 $\Im m(i\omega)=-\int C(t)\sin(\omega t)dt$ 分部两次，得 (2500) 的符号。

核有两个决定性性质：
$$
 |x^2\Psi''(x)|\le C e^{-c(\log x)^2},\qquad
                  \int_0^\infty x\Psi''(x)\,dx=0 .                 \tag{2501}
$$
对 $x\le1$，将 $\sin(vx)$ 展开至奇数 $j$ 的前一项。求 $\Psi''$ 引进 $v^2$，所有前项仍由 (2499) 消去。余项至多 $C x^j e^{(j+2)^2/2}/j!$；取接近 $\log(1/x)$ 的正奇数。对 $x\ge1$，把 $\int_0^\infty v g(v)e^{ivx}dv$ 的正实积分路转到角 $\pi/4$。扇形内主支 $\log$ 解析，两端圆弧由对数高斯控制；射线上 $|g(u e^{i\pi/4})|\le C e^{-(\log u)^2/2}$。在 $u\le x^{-1/2}$ 用此高斯尾，其余用 $e^{-\sqrt{x/2}}$。固定的 $x^2$ 可吸收到较小的 $c$。同法处理 $\Psi,\Psi'$（余弦项的相应奇次矩也消去），得分部所需端点为零。再积一次得到 (2501) 第二式。

令 $J=1+\log(q'/a')=O(n\log n)$，$\Lambda=C_0\sqrt{\log(2+J)}$，其中固定 $C_0$ 足够大。代回原差额：
$$
 \boxed{\displaystyle
 G-g_p=\frac2\pi\int_{a'}^{q'}\!\frac{dr}{r}
 \int_{|\log(rt)|\le\Lambda}
    (rt)^2\Psi''(rt)\,[W(t)-W(1/r)]\,\frac{dt}{t}
 +O(k^{-1/2}+J^{-1})+O_m(n^{-m}).}                                \tag{2502}
$$
先在完整内积分中用 (2501) 删掉任何有界的、只依赖 $r$ 的常数。再对补集逐项取绝对值，由 $|W|\le1/2$，总费用至多 $C J\int_{|y|>\Lambda}e^{-cy^2}dy\le C/J$。(2502) 的 $W(t)$ 可直接读同时间段左右两面热量的乘积。不用假设 $W$ 在相邻尺度近似常数。经过 (2499) 指定的频率平均后，原先宽度为 $O(n\log n)$ 的对数时间范围，在每个中心频率只需保留 $|\log(rt)|=O(\sqrt{\log n})$ 的一条带。删除是在这个可复现的平均之后；没有声称每条未经平均的正弦波都只在带内传播。仍须证明带内差的**总和**趋零，即使每个小段分别趋零也不够。

**什么情况仍能留下差额。** 用 $K_0(y)=e^{2y}\Psi''(e^y)$ 表示 (2502) 的固定权重，则
$$
 \int_{\mathbb R}yK_0(y)\,dy
  =\int_0^\infty \Psi(x)\,\frac{dx}{x}=\frac{\pi}{2}.              \tag{2503}
$$
第一步两次分部；第二步先加 $e^{-s x}$，得到 $\int g(v)\arctan(v/s)dv/v$，再用 (2501) 证明中 $\Psi$ 的两端界取 $s\downarrow0$。因此在对数时长 $u=\log t$ 上，若仅作一个有界函数测试，使 $W(e^u)$ 在 $[-\log q',-\log a']$ 匀速改变 $c_0$、两端外保持常数，则 (2502) 的积分趋于 $c_0$（$|c_0|\le1/2$，起点取零）。确实对每个固定 $y$，沿中心 $u$ 积分的 $W(e^{u+y})-W(e^u)$ 趋于 $c_0y$，绝对值至多 $|c_0y|$。这只是对核的辨识力检查，没有把这条曲线作为原模型实验或反例。它说明即使带内每个固定对数跨度上的差都只有 $O(1/J)$，原电导差也未必消失。下一步须从真实非线性板中排除这种累计漂移，或确定其真实带号均值。

### 5.1 在匹配时段里可以逐点选择两条分离阶源

不仅能把两条边代入整个频率积分，时长带内的**每个时间、频率对**也可另选两条边。写
$$
 H_{ij}(t)=\int_0^t(t-u)\langle\Theta Z_i,P_uZ_j\rangle du,\qquad
 H_B(t)=\int_0^t(t-u)\langle B,P_uB\rangle du.
 \tag{2504}
$$
将 (2496) 在正实轴除以 $z^2$ 作 Laplace 反变换，令 $c_{ij}=\langle B,V_j\rangle+\langle\Theta V_i,Z_j\rangle$。得到
$$
 \begin{split}
 H_B(t)-H_{ij}(t)-t c_{ij}={}&-\int_0^t\langle B,P_u(V_j+V_i)\rangle du\\
 &+\langle\Theta V_i,(I-P_t)V_j\rangle,\qquad
 |H_B(t)-H_{ij}(t)-t c_{ij}|\le C(\sqrt t+1).
 \end{split}                                                        \tag{2505}
$$
第一项用 $\int_0^\infty\|XP_uV\|^2du\le\|V\|^2/2$，第二项用收缩。常数同时适用于所有边。若 $i<j$，第二个静态配对本就因次数精确为零。以下取差会对同一对边完全消掉 $c_{ij}$。用 $H_B(t)/t=1/2-V_{nt}$ 和 (2464)，写 $D_{ij}(t)=H_{ij}(t)/t$，便有
$$
 \sup_{i,j}\big|\, [W(t)-W(s)]+[D_{ij}(t)-D_{ij}(s)]\,\big|
 \le C(t^{-1/2}+t^{-1}+s^{-1/2}+s^{-1}).                          \tag{2506}
$$
现在 $s=1/r$。把右端乘 $|K_0(\log(rt))|$，对 $dt/t$ 积分，无论保留全部时长还是只留匹配带，至多 $C(\sqrt r+r)$；(2501) 给所需的全部固定指数矩。对 $dr/r$ 的总费用为 $O(\sqrt{q'}+q')$，不含 $J$。所以在 $i+4\le j$ 的候选中，对每个 $(r,t)$ 可挑取使 $|D_{ij}(t)-D_{ij}(1/r)|$ 最小的首对指标，记该差为 $d_{\min}(r,t)$。可指定更大的阶距，只须集合非空。由 (2502) 得原第⑥行的另一个直接读数：
$$
 G-g_p=-\frac2\pi\int_{a'}^{q'}\frac{dr}{r}
        \int_{|\log(rt)|\le\Lambda}K_0(\log(rt))d_{\min}(r,t)
                    \frac{dt}{t}
       +O(k^{-1/2}+J^{-1})+O_m(n^{-m}).                            \tag{2507}
$$
选择时保留实际正负号，且比较 $t$ 和 $1/r$ 时两端用**同一对**边。这样任何一对分离阶源在某片区域的传输增量很小，都可以用来控制那片区域，即使在相邻区域需要换一对。没有把不同初始总阶的正交性延伸到很晚时长，也未证明这些小传输区域已覆盖全部匹配带。

## 6. 复核与下一步

[复算程序](../scripts/check_common_scales.py)及[逐项输出](../scripts/round100_common_scales.json)保留了归一化、两个随机种子、样本数和误差。

* 在法向键数 3、5 的有限谐板各取一个横向实模。混合频率耗散恒等式、精确余力代换、两槽代换、跨面储能、圆弧积分符号与直流能量等式的最大误差低于 $5\times10^{-15}$；在两个实际时长上核对分离源端点公式 (2505)，误差低于 $10^{-13}$。另外从谐板模态的频率响应独立计算 (2500) 的左边，再从实际二时协方差二次积分得到的 $W$ 计算右边；三个中心频率 $r=0.17,0.8,2$ 均测试，最大差低于 $2\times10^{-12}$。第五阶消矩涉及相消，有限网格上绝对余量约 $10^{-10}$。四个半带宽 $2,3,4,5$ 之外的 $|K_0|$ 数值积分依次约为 $1.37,0.233,0.0307,0.00166$；渐近上界使用 (2501) 的证明。
* 三维非线性板取 $(n,M)=(3,3),(5,4)$，$\epsilon=n^{-1/2}$，各 768 个独立的原 Gibbs 初态，种子 10003、10005。在同浴配对路径中仅重抽左面一点的初动量，按横向平移取和，以右面动量平方差测 $C(t)$。另从 OU 子步的原向内热测 $H(t)=-\mathbb E(Y_LY_R)/2$。两条路径可合并降方差，误差按独立初态计算。取穿板时长 $0\le t\le4$，窗 $b(t)=16(t/4)^2(1-t/4)^2$。分别将 $b(t)\sin(0.7t), b(t)\sin(2t), b(t)\Psi(0.8t)$ 作为测试 $f$，比较 $\int fC$ 与 $\int f''H$。紧支窗的端值及一阶导数为零，无遗漏的端点热量。
* 最后一种窗在两板上的细步配对差为 $0.0216\pm0.0274$ 和 $-0.0284\pm0.0248$（各为一倍标准误）。物理步长由 $1/24$ 改为 $1/12$，复用配对 OU 噪声，两差分别改变 $0.0019\pm0.0019$ 和 $0.0012\pm0.0015$。这些数据可检查有限时段读数，精度和时长不足以从中确定 (2502) 的极限。完整脚本在单线程数值库下运行两遍，保存的 JSON 逐字节一致。

**正确性。** 使用真实 Gibbs 的生成元和实际两面噪声，固定板先取直流，随后才比较随尺寸变化的中窗。沿用 R31、R91、R94、R98、R99 已报告的纸面输入。本轮未独立重审整条历史证明，未运行 Lean 或 CI。

**对主线的作用。** 第⑥行里，两端频带的完整浴面读数误差已可作绝对对数积分。中段只需读相反浴面的正弦分量。再作 (2499) 的指定平均后，不匹配的频率和时长对已在 (2502) 用绝对估计排除。原缺口收缩为匹配时段上 $W(t)-W(1/r)$ 的累计值。第⑥行仍开放，前五行状态不变。

**下一项。** 针对 (2503) 显示的每单位对数时长 $1/J$ 量级漂移，直接估计 (2507) 的真实两阶传输增量。可按实际读数选择分离阶对，需给出它们在匹配带上的覆盖及剩余带号积分，或直接对漂移求和。只再证明局部平坦或再缩窄一个测试核不能解决这一项。
