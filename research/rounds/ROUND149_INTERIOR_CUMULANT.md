# R149　逐板直流的局部四点权与掠射方向

[上一轮 (3207)](ROUND148_SIGNED_HEAT.md) 保留了由全板 Lyapunov 逆产生的四点修正。本轮用格点递推将其替换成靠面指数衰减的系数，在逐板零频也成立。对规定热流，新权对点对间距同样指数衰减。在 $n\le t=o(n^2)$ 可去掉修正；无限等待时仍使用局部修正。再同时估计所有法向间距和横波数，得到真正逐板直流下的三维角度界。法向掠射角宽 $d$ 对晚时电导差的贡献至多 $O(d^{3/2})+o(1)$。

仍是单位参数的真实三维 pinned 四次板，两整面 Langevin 浴、法向自由、横向周期。先在固定板作温差导数和直流，随后 $M\asymp n$、$n\epsilon^2\to\ell\in(0,\infty)$，最后考察大 $\ell$。$N=n+1,D=M^2$。所有下述动力学配对均用实际等温 Gibbs 和实际两浴。$T=\mathcal H+\partial^*\partial$、$\mathcal H=F\cdot\partial_p-p\cdot\partial_q$、$F=K_0q+\epsilon q^{\circ3}$，$\partial$ 只取两面动量。$K=K_0+3\epsilon\operatorname{diag}c$ 用真实方差 $c_i=\Sigma_{ii},\ \Sigma=\mu qq^T$。

## 1. 同时校正所有间距

给定 $1\le m\le n-2$ 的实横向卷积 $s_m$，逐轴反射偶。$S$ 在层差 $m$ 的下三角取 $s_m$，上三角按反对称补齐，包含两面，其余层差取零。写
$$
 \|s\|^2=\sum_{m,y}|s_m(y)|^2=D^{-1}\sum_{m,k}|\widehat s_m(k)|^2,\qquad
 R^0_s=S K_0/(2M),\qquad d(R)_i=\sum_j R_{ij}\Sigma_{ij}.            \tag{3214}
$$
本节矩阵 $R$ 的上标与浴反射率无关。记 $h_i$ 为到最近一面的层深，$|i-j|$ 为含横周期的图距。我们构造关于 $s$ 线性、轴向镜像奇的 $R_s=R^0_s+L_s$ 满足
$$
 \begin{split}
 &\mathrm{sym}(K R_s)+3\epsilon\operatorname{diag}d(R_s)=0,\qquad
 (\mathrm{sym}\, R_s)_{ij}=0\quad(i,j\text{ 均在内部}),\\
 &\left(\sum_{ij}e^{2a\min(h_i,h_j)}|(L_s)_{ij}|^2\right)^{1/2}
       \le C\epsilon\|s\| .                                         \tag{3215}
 \end{split}
$$
固定 $a>0$ 可取足够小，常数对整个间距空间一致。若右侧用 $\|e^{b(m+|y|)}s_m(y)\|_2$，左侧还可在取平方前加权 $e^{b|i-j|}$，$0<b\ll a$。特别地，两点即使同在板中央，也无需任何只按板长负幂缩小的全板权。下面直接解 (3215)，没有把 R148 权差的普通小范数乘未经控制的零频逆。

**需要抵消的矩阵。** $\mathrm{sym}(K_0R_s^0)=0$，而 $\mathrm{sym}\,R_s^0$ 只在至少一指标取面时非零，由常系数换位可验。令 $\bar c$ 取同横截面无限柱真实方差，$K_b=K_0+3\epsilon\bar c I$。初始右侧
$$
 E_s=-3\epsilon\{\mathrm{sym}(\operatorname{diag}(c) R_s^0)
                            +\operatorname{diag}d(R_s^0)\}          \tag{3216}
$$
满足 (3215) 中 $L_s$ 的同一估计。第一项先提出 $\bar c$，余下 $c_i-\bar c$ 指数集中在两面，每行或列的普通二范数至多 $C\|s\|/M$。对第二项，把 $s$ 以零延拓到更大间距。无限柱上 $(S K_{0,\mathrm{cyl}}\Sigma_{\rm cyl})_{ii}=0$，因其核为奇。切回板上，第 $i$ 列的 $K_0\Sigma$ 与柱列之差（板外补零）的二范数至多 $Ce^{-c' h_i}$，由 [R37 (410) 前后](ROUND37_GIBBS_RETURN.md) 的真实切键估计和指数带宽。与 $S$ 的行配对即得。加权版本用一次邻移的固定费用；对角没有额外间距费用。全板求和时每层的 $D$ 与 $M^{-2}$ 抵消。

**常体刚度的局部右逆。** 给实对称输入 $E$，保持横向卷积及逐轴反射。按两点较浅的深度来自左面还是右面拆开，相等时各取半。对在该分配的支撑上，左项权为 $e^{a\min(i,j)}$，此处 $i,j$ 暂指层号。右项反射处理，左右合起来保持镜像奇性。下文各层块为实偶卷积，故横向乘法对易。先构造反对称 $J$。令 $E^o$ 在内部与左项相同，面行列为零。在 $1\le i\le j\le n$ 上置
$$
 D_{ij}=2\sum_{l\ge0} E^o_{i+l,j+l},\qquad
 J_{i-1,i}=-D_{ii}/2,\qquad J_{i-1,j}=J_{i,j-1}-D_{ij}\quad(i<j).
                                                                         \tag{3217}
$$
越界取零，$J_{ii}=0$，由短间距到长间距递推。于是 $J_{i,j-1}-J_{i-1,j}=D_{ij}$；内区 $[K_b,J]_{ij}=D_{ij}-D_{i+1,j+1}=2E_{ij}$，对角也成立。沿副对角展开，每个输出 $J_{ij},i<j$ 的输入来自 $(i+1+r+l,j-r+l)$，其中 $r,l\ge0$，未跨过对角，倍数至多二。固定 $r,l$ 的平移限制不增系数平方和。最小层号增加 $1+r+l$，间距至多缩短 $1+2r$，故算子界至多
$$
                 C\sum_{r,l\ge0}e^{-a(1+r+l)+b(1+2r)}<\infty .     \tag{3218}
$$
这一步避免了按最长间距支付板长因子。

令 $E'=E-\mathrm{sym}(K_bJ)$，其内部块为零。造仅有面列的 $B$，面面块取 $E'$，内行面列取 $2E'$。用 $J+K_b^{-1}B$ 即精确恢复全部对称输入，新增部分依然只有面列。钉扎给 $K_b^{-1}$ 在图距的指数带宽（也可按有界度邻接路展开）；在所用权内左乘有界，因为改变一层或横向一步只付固定指数，$a,b$ 可取充分小。右项同理。记合计右逆为 $\mathscr R$。它把对称矩阵送到内部反对称的矩阵，在 (3215) 两种范数都有一致界。

**回到本板。** 求解
$$
 L_s=\mathscr R\left(E_s-3\epsilon\left[
 \mathrm{sym}(\operatorname{diag}(c-\bar c)L_s)+
                      \operatorname{diag}d(L_s)\right]\right).      \tag{3219}
$$
乘法有界。取 $d$ 再放回对角时，深度权之比至多 $e^{a|i-j|}$，由真实 $\Sigma$ 指数带宽按行 Cauchy–Schwarz 吸收。故反馈范数为 $O(\epsilon)$，小耦合下 Neumann 求和一致，证得 (3215)。这里用真实静态矩，未调用未知的非线性稳态导数。

## 2. 局部连通四点量在原热流中出现的方式

用 [R148 (3194)](ROUND148_SIGNED_HEAT.md) 的真协方差扣除 $C(A)$。设
$$
 U_s=C(-\epsilon R_s),\quad g_s=p^T R_s q,\quad
 \partial^*d_s=(p^T R_s p)^\circ,\qquad v_s=d_s-\partial g_s .
                                                                         \tag{3220}
$$
$d_s$ 是线性面动量行，把 $\mathrm{sym}\,R_s$ 的面行内列加倍，面面块照用，再乘 $p$；存在性由 (3215) 的支撑给出。逐点展开 $\mathcal H g_s$，$q^2$ 系数由 (3215) 精确抵消，常数用平衡居中，得
$$
 U_s=-Tg_s-\partial^*v_s,\quad
 \|g_s\|\le C\sqrt n\|s\|,\quad
 \|v_s\|\le C\|s\|,\quad
 \|U_s-C(-\epsilon R_s^0)\|\le C\epsilon^2\|s\| .                 \tag{3221}
$$
最后一项用 R148 (3194) 后的 HS 界。对 $h=\eta p_F/(2M)$、$b=\partial^* h$、$J_t=\int_0^t(1-r/t)e^{-rT}dr$，令 $J_\infty=(T+0)^{-1}$ 只用于逐板有解的居中源。测量
$$
 m_t(s)=\langle b,J_t U_s\rangle
       =-\epsilon M^{-1}\sum_{ij}(R_s)_{ij}\,
          \overline{\delta\kappa(q_i,q_i,q_i,q_j)}^{\,t}.          \tag{3222}
$$
横线指从等温启动至 $t$ 的时间平均，无穷处取逐板稳态；初始和稳态均同时变号对称。由 [R36 (386)](ROUND36_DC_TRACES.md) 的 $\|J_t^*b\|\le C\sqrt t$，对所有单位 $s$，用 $R_s^0$ 代 $R_s$ 在 $n\le t=o(n^2)$ 的费用至多 $C\sqrt t/n=o(1)$。原 (3206) 给到 $n\exp(a\lfloor\log n/(\log\log n)^2\rfloor)$。逐板零频保留 (3219) 全部局部修正；不能由这一比较在无限时删除它。

## 3. 全部三维方向在任意晚时共享一个平方界

定义系数内积 $W$。在横模 $k_\perp$ 令 $a_k=7-2\cos k_2-2\cos k_3$，$L_c$ 为间距指标 $1,\ldots,n-2$ 上对角 $a_k+2$、相邻 $-2$ 的 Dirichlet 阵。横模按 $D^{-1}$ 平均。记
$$
 W(s,r)=\tfrac12\int_\perp \widehat s^*L_c\widehat r,\quad
 \widehat\beta=L_c^{-1}e_1,\quad C_n=W(\beta,\beta)\to C_{\rm free}.
                                                                         \tag{3223}
$$
$W$ 与 (3214) 范数平方一致等价。$\beta$ 的全图距指数权一致有界。事实上路展开每步权总和至多 $8/9$、图距至多多一；到达上端或超过给定截断阶的尾满足同一几何界。因而 $\beta$ 与 [R35 (372)–(373)](ROUND35_LAYER_REPAIR.md) 及 R102 的增长截断在系数范数下趋近。特别对指定热流，(3215) 的修正同时指数局限于端部及短间距。

面向量的 Gram 在全空间满足
$$
 \langle v_s,v_r\rangle=W(s,r)+O(\epsilon)\|s\|\|r\|,\qquad
 \langle h,v_s\rangle=W(\beta,s)+O(\epsilon)\|s\| .                 \tag{3224}
$$
先去掉 $L_s$，每面向量的费用至多 $C\epsilon\|s\|$。裸左面动量行的系数为 $(s_1,s_2-s_1,\ldots,-s_{n-2},0)/(2M)$，位置行是 $K_0(0,s,0)/(2M)$，另一面镜像变号。动量与位置正交，$\|\Sigma-K_0^{-1}\|\le C\epsilon$，故两面的和给 $W$，其中动量和位置各给一个相邻差。所谓裸行只是在求面范数时去掉修正，未把它送入未知的零频逆。

对 $t\ge n$，含本板 $\infty$，令 $r_t$ 为系数空间中 $-m_t$ 的 $W$ 表示元。令 $V_\infty=G_n$。有
$$
 \begin{aligned}
 V_t&=C_n-W(\beta,r_t)+O_\ell(\sqrt{n/t})+o(1),\\
 \|r_t\|_W^2&\le C_n-V_t+O_\ell(\sqrt{n/t})+o(1),\qquad
 \|\beta-r_t\|_W^2\le V_t+O_\ell(\sqrt{n/t})+o(1).
 \end{aligned}                                                       \tag{3225}
$$
所有小量对时长一致，平方根项在无穷取零。下面在真实半群证明。

置 $K_t=\partial J_t\partial^*$，$J_F=-\Theta$ 在面向量上反演动量并变号。对 $u_s=\int_0^s e^{-rT}\partial^*v\,dr$ 用强迫能量等式后在 $[0,t]$ 平均，
$\|K_t v\|^2\le t^{-1}\int_0^t\|\partial u_s\|^2ds\le\langle v,K_t v\rangle$。故 $2K_t-I$ 收缩，且 $K_t^*=J_F K_t J_F$。于是
$$
 P_t=\tfrac12[I+J_F(2K_t-I)],\qquad 0\preceq P_t\preceq I,\qquad
 V_t=\|h\|^2-\langle h,P_t h\rangle .                                \tag{3226}
$$
这里 $P_t$ 只指面算子。先在光滑行上处理，按收缩延拓；零端取有限组所需的逐板极限，用 [R31 (309)](ROUND31_LOW_FREQUENCY.md) 的多项式积分或 [R37 (425)](ROUND37_GIBBS_RETURN.md) 的解对。$J_F h=h$。由 (3221) 及 $J_t T=I-t^{-1}\int_0^t e^{-rT}dr$，奇性给 $\langle b,g_s\rangle=0$。余下端点配对至多 $C\|g_s\|/\sqrt t$，因 $\int_0^t\|\partial e^{-rT}g_s\|^2dr\le\|g_s\|^2/2$。故
$$
        m_t(s)=-\langle h,P_t v_s\rangle+O(\sqrt{n/t})\|s\| .        \tag{3227}
$$
零端无端点项。另对逐板无穷的自配对，(3221) 与 (425) 同样给
$\langle U_s,J_\infty U_s\rangle=\|P_\infty v_s\|^2$，这里零端用解对投影，因 $v_s$ 的 $J_F$ 负部正好是 $-\partial g_s$。

还要处理 $h$ 在这些行以外的分量。取 [R123 (2883)](ROUND123_HARMONIC_RESISTANCE.md) 已构造的 $w=\partial g+j$，$Tg=\partial^*w$，$g$ 动量偶、$j$ 动量偶，$\|g\|=n^{o(1)}$。该式及 (3224) 的面行比较给
$\|h-w-v_\beta\|=o(1)$，$|\langle w,v_s\rangle|\le o(1)\|s\|$。又 $K_t w=\partial g+O(\|g\|/\sqrt t)$，$J_F$ 在 $\partial g,j$ 上取相反号，故 $P_t w=w+o(1)$，零点为精确等号。这里 $w$ 的近似还用到 $\partial(p^TSF/(2M))$ 与 $\partial g_\beta$ 相差 $o(1)$。立方力的面行用真实三次协方差上界付 $O(\epsilon)$，不同截断用 (3223) 的几何尾。代入 (3226)–(3227) 得
$$
 V_t=C_n-\langle v_\beta,P_t v_\beta\rangle+o(1),\quad
 W(r_t,s)=\langle v_s,P_t v_\beta\rangle+
            [O(\sqrt{n/t})+o(1)]\|s\| .                             \tag{3228}
$$
令 $D:s\mapsto v_s$，伴随取 $W$ 内积。$D^*D=I+O(\epsilon)$，故 $0\le D^*P_tD\le(1+C\epsilon)I$。用该正算子及其与单位阵的差即得 (3225)。证明同时控制所有随板改变的测试方向。它只给每个时长的界，没有假设 $P_t$ 随时长单调。

## 4. 穿板端整个方向向量的识别

令 $t_0=nB_n$，$B_n\to\infty$ 足够慢，使 $B_n\delta_{56}^2\to0$，其中 $\delta_{56}$ 为 [R56 (1019)、(1037)](ROUND56_CROSS.md) 的误差。此处选这段已识别窗口即可；若使用上一轮更长的 R99 窗，仅标量识别可直接沿用。令 $E_L$ 为预定 $A_3$ 输运解在左端的法向偶迹，$w_b=2\sin^2\theta/(a_k+2-4\cos\theta)$。用连续的 $W$ 内积（半无限间距和连续横波数）定义
$$
 d[s]=\frac{\sin\theta}{w_b}\sum_{m\ge1}\widehat s_m\sin(m\theta),
 \quad W(s,r)=2\int w_b d[s]d[r]\,dk,\quad d[\beta_\infty]=1/2 .
                                                                         \tag{3229}
$$
此处 $dk$ 是三维归一 Haar。由正弦正交，存在唯一系数 $r_\ell$ 使 $d[r_\ell]=E_L$。以 $[r_\ell]_n$ 表示先按三轴次数 $\lfloor\sqrt n\rfloor$ 截取系数、再放上板的代表。则
$$
                \|r_{t_0}-[r_\ell]_n\|_W\to0 .                       \tag{3230}
$$
给出与已证高次面响应的接合。取 $K'=nT,X=\sqrt n\partial,B=\sqrt n b$，$K'p=B+w'$ 为 R56 的试探。物理梯度 $\partial J_{t_0} b$ 等于 $X\int_0^{B_n}(1-u/B_n)e^{-uK'}B\,du$。代入试探，所得与 $Xp$ 的差至多 $C(B_n^{-1/2}+\sqrt{B_n}\delta_{56})$。端点用半群耗散，余力用 $\int_0^u e^{-sK'}w' ds$ 的强迫能量式。时间反演给 $\partial J_{t_0}^* b=J_F Xp+o(1)$。在 (3221) 的 $Tg_s$ 项用 (3227) 的端点界，故
$$
 W(r_{t_0},s)=\langle Xp,J_F v_s\rangle+o(1)\|s\| .                 \tag{3231}
$$
[R58 (1082)、(1093)–(1095)](ROUND58_ODD.md) 给 $h-Xp$ 的全部线性面行，恰为 $J_F$ 作用在 $d[s]=1/2-E_L$ 所对应的裸行上，余下的高次行与任意线性行正交，逼近在整个面范数成立。$v_s$ 也是线性行。用 (3224) 及 $J_F h=h$，即得 (3230)，包括 $s$ 随板改变的情形。$\beta$ 对应连续 $\beta_\infty$ 的截断误差趋零，来自 (3223) 的几何尾。特别地，(1019) 与试探梯度逼近给 $V_{t_0}\to G_\ell$。这个强极限没有用于逐板零频的向量。

## 5. 哪些三维方向在无限等待后也可以去掉

对所有 $t/n\to\infty$（包括 $\infty$），由 (3225) 得
$$
 \|r_t-\beta/2\|_W^2\le C_n/4+o(1),\quad
 G_n-G_\ell=m_\infty(\beta)-m_{t_0}(\beta)+o(1).
                                                                         \tag{3232}
$$
还可用 [R94 (2360)](ROUND94_RETURN.md) 的 $T_{\rm dc}$ 替换第二式的无穷端，仅为比较这个标量。相比 (3207)，这里的局部修正在两端都使用。取 $s$ 为有限路截断（邻接级数至第 $b$ 步），重新计算其局部修正，再代替第二式中的 $\beta$，两端合计误差至多 $C(8/9)^{b+1}+o(1)$。这是由方向范数约束得到的逐板零频保证；任意逐项硬截 $L_\beta$ 并没有这个保证。

在间距指标作正交正弦变换，$\theta_j=\pi j/(n-1),\ 1\le j\le n-2$。对任意允许的角度集合 $A$，令 $\beta_A$ 先在正弦和横向 Fourier 坐标选取该集合再逆变换，横向保持各轴反射。其平方费用有精确公式
$$
 \nu_n(A)=\|\beta_A\|_W^2=
 \frac1{D(n-1)}\sum_{(j,k_\perp)\in A}
       \frac{\sin^2\theta_j}{a_k+2-4\cos\theta_j}.
                                                                         \tag{3233}
$$
以下界在所有集合上同时成立。记 $\Delta_n(A)=m_\infty(\beta_A)-m_{t_0}(\beta_A)$，则
$$
 |\Delta_n(A)|\le\sqrt{\nu_n(A)}\min\left\{
 \sqrt{C_n}+o(1),\ \sqrt{G_n}+\sqrt{G_\ell}+o(1),\quad
 \sqrt{(C_n-G_n)_+}+\sqrt{(C_n-G_\ell)_+}+o(1)\right\}.             \tag{3234}
$$
分别用球心、$\beta$ 和原点处的三种范数界。它也给各格点带号变化的总变差在 $A$ 上的同一上界，因为可以逐格乘其符号且不改变 $W$ 范数。极小集合时误差也乘该集合的平方根权。此处划分的是实际连通四点测量的**间距方向**，每份权内部带着 (3219) 的响应修正；没有在非线性演化中把一条波数当作守恒量。

* 对任意占比 $p$ 的三维方向，$\nu_n(A)\le Cp$。这允许轴向集合逐横模改变，扩展了 [R139 (3090)](ROUND139_NONLINEAR_SCATTERING.md) 只选横模的情形。
* 对两端任一掠射带 $\min(\theta,\pi-\theta)\le d$，也可同时选两带，$\nu_n(A)\le Cd^3$。空带显然；否则网格间距至多 $d$，直接和平方角度。故全部此类方向在真实早晚差中至多 $C d^{3/2}$。例如固定个数的最慢正弦读数合计为 $O(n^{-3/2})$。由于钉扎，按小法向群速划带有同阶界。
* 若每横模只取一个宽度至多 $w$ 的完整频率区间（中心可各不相同），则 $\nu_n(A)\le C(w+1/n)$。沿 $\theta$ 单调换元，$\sin^2\theta\,d\theta/d\omega$ 有界，网格误差由被积函数有界变差控制。费用为 $O(\sqrt{w+1/n})$。这不对依赖另外三条内部腿的共振筛选收费。

固定 $\ell$ 时若电导差沿子列不消失，就必须有正权的一组方向留下同号响应。更精确地，在总质量 $C_n$ 的测度 $\nu_n$ 下写 $f_t=1-\widehat r_t/\widehat\beta$，帽号此处同时包含正弦变换，各分母非零。则
$$
 \int f_t\,d\nu_n=V_t+o(1),\qquad
 \int f_t^2\,d\nu_n\le V_t+o(1),\qquad
 \Delta_n(A)=\int_A(f_\infty-f_{t_0})\,d\nu_n .                   \tag{3235}
$$
若 $|G_n-G_\ell|\ge\gamma>0$，将差的方向统一后，密度差至少 $\gamma/(2C_n)$ 的集合权不小于 $\gamma^2/(4C_n)-o(1)$。用 (3232) 得差的二范数至多 $\sqrt{C_n}+o(1)$，拆积分即可。没有假定 $f_t$ 逐点非负或不超过一。

## 6. 厚板首阶无需先假定真实电导的大小

把温差和逐板直流留在板列之前。令 $A_\ell$ 为上段两条掠射带，$d_\ell=o(\ell^{-1/3})$。对每个固定 $\ell$ 先取板列上极限。则
$$
 \lim_{\ell\to\infty}\limsup_n\ell|G_n-G_\ell|=0
 \quad\Longleftrightarrow\quad
 \lim_{\ell\to\infty}\limsup_n\ell|\Delta_n(A_\ell^c)|=0 .
                                                                         \tag{3236}
$$
为核对逆向，在每个固定 $\ell$ 的子列极限 $g$ 上，(3232)–(3234) 给
$$
 |g-G_\ell|\le \limsup_n|\Delta_n(A_\ell^c)|
                   +C d_\ell^{3/2}(\sqrt g+\sqrt{G_\ell}).
                                                                         \tag{3237}
$$
$C$ 为绝对几何常数，先前依赖 $\ell$ 的小量已消失。由 [R27](ROUND27_KINETIC_DC.md) 的 $\ell G_\ell\to K_{3,11}$，若右侧第一项为 $o(1/\ell)$，吸收平方根先得 $g=O(1/\ell)$，再得末项 $o(1/\ell)$。正向直接代回。一般只要所删方向权为 $o(1/\ell)$ 也适用。式 (3236) 处理厚板首阶的误差；固定 $\ell$ 的原极限存在及其识别仍需单独证明。本轮没有把尺度上的上极限替代用户要求的依次极限。

## 7. 有限核验

[原板切向实验](../scripts/check_interior_cumulant.py) 在 $(n,M)=(5,2),(7,3)$ 各用 8192 个独立真实 Gibbs 样本估计静态协方差，另用 768 条独立留出轨道。实现以中层方差作 $\bar c$；与柱值的差指数小，相应微扰仍是收缩。取 $\epsilon=n^{-1/2}$。一次测全 $\beta$ 及只保留第一个轴向正弦标签的读数。检验 (3221) 用原面散度和末态 $g_s$ 温差导数，后者除以 $Mt$。按 $1/12,1/24,1/48$ 三个 BAOAB 步长共用 OU 噪声路径，最后一档条件拆分前一档噪声，已核对粗两档与加密前完全相同。[所有轨道均值及条件标准误](../scripts/round149_interior_cumulant.json) 含同轨道的 $8n$ 减 $2n$ 差值。大板在细步的全方向差为 $(-227\pm42)10^{-6}$，第一正弦方向为约 $(-78\pm24)10^{-6}$。这些小板还看不到无限等待。在 $8n$ 的大板，全方向四点读数的中步减细步是 $-4.2\,10^{-6}$，净热差却有 $0.00104$。从四点量和面端点分别算出的收支残差为 $(-352\pm166)10^{-6}$，仍可见偏差。误差条没有覆盖步长或静态拟合系统误差。保留这些结果，不据此认定两种有限时读法已经数值重合。

[全间距矩阵核验](../scripts/check_cumulant_directions.py) 对三板的完整反射偶实基逐项解 (3217)–(3219)，包括横向多重标签，另用复步微分在真实力上核对 (3221)。[共 88 个基方向](../scripts/round149_cumulant_directions.json)，最大恒等式残差小于 $5.5\,10^{-14}$，裸面 Gram 与独立构造的正弦度量最大元差小于 $7.2\,10^{-15}$。另用完整三维网格算 (3233)。$M=n=512$ 时两端宽 $0.1,0.2,0.4$ 的权分别约为 $0.00003665,0.0002762,0.002137$，总权 $0.063398$。这是几何费用，未将其当成实际电导差。

**主线变化。** 已在逐板零频去掉 R148 延伸到全板的修正方式，改用可在端部指数定位的精确权。对任意收缩掠射带和任意稀疏三维方向，原净热的早晚差都不能由这部分单独承担。还要在其余方向估计 (3235) 中真实稳态与穿板端的带号均值。未独立复核上游完整证明链，未运行 Lean 或 CI。
