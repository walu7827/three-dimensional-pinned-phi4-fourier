# 第一百零五轮　两面热噪声与缓变状态

目标是三维原晶体先逐板取直流，再固定动理学厚度的面积归一电导。

本轮须证 [R104 (2598)–(2599)](ROUND104_CONDITIONAL_HEAT.md) 的偶、奇能量差在所有尺度的带号和趋零。

直接比较两端真实热窗中的驱动与切口处状态，检验缓变状态是否仍能影响浴热。

保留真实 Gibbs、原非线性力、面积因子与固定板的零频顺序。

尝试边界是付清一类真实的慢传递，或给出哪一个条件相关估计仍会积累。

最后将界代回同一原电导差，未取得趋零的总量不记为闭合。

## 1. 在两个受力窗之间得到原生成元的定量界

仍用 [R103 (2568)–(2575)](ROUND103_LAST_FORCE.md) 的真实短块读数 $Z_t$、$\tau=n k^4$，及 [R104 (2592)–(2594)](ROUND104_CONDITIONAL_HEAT.md) 的 $\mathcal Z(f)=\tau^{-1/2}\int f(t)Z_t\,dt$。用 $a=n\delta^{-2}/(2k)$、$b=T_{\rm dc}$，取非负实 $w\in C_c^\infty((1,2))$ 且 $\int w=1$。以下积分均在物理时间或物理时长上。设
$$
 Y_d=\mathcal Z(d^{-1/2}w(\cdot/d)),\qquad
 u_d=\mathbb E[Y_d\mid X_0],\qquad
 c_w=\int_1^2\!\!\int_1^2\frac{w(s)w(t)}{s+t}\,ds\,dt>0 .
                                                                    \tag{2600}
$$
未来块只读 $N_t^+$（带负号），过去取起点 $-t-\tau$，只读 $N^-_{-t-\tau}$。按 (2593)，两个实际块之间的间距至少 $2d$。净热的带号和现在是
$$
 G_n(0)-g_p=-c_w^{-1}\int_a^b
                \langle\Theta u_d,u_d\rangle\,\frac{dd}{d}+o(1).
                                                                    \tag{2601}
$$
为证，把过去块的起点先放在 $-t$，令 $F(r)=\|\mathcal Z(\mathbf1_{[0,r]})\|^2/2=r\tilde V_r$。平稳增量极化给两段的协方差，核在正间距是 $F''$（分布意义）。两次分部后协方差为 $\iint w'(s)w'(t)(s+t)\tilde V_{(s+t)d}\,dsdt$。乘 $dd/d$ 积分；$\iint w'w'(s+t)=0$，故原尺度区间与平移后的区间相减只余两端。由 (2592)、(2463)、(2360)，早端 $[a,4a]$ 上一致为 $g_p+o(1)$，晚端 $[b,4b]$ 上一致为 $G_n(0)+o(1)$。端系数是 $\iint w'w'(s+t)\log(s+t)=c_w$。上式中的 $w'w'(s+t)$ 表示 $w'(s)w'(t)$ 乘 $(s+t)$。把过去起点移回 $-t-\tau$，由 (2592) 的波形范数界只付 $C_w\tau/d$，积分后 $O_w(\tau/a)$。在中点给定 $X_0$，过去未来独立，反演给出负号。误差只用端区的固定对数宽度；$b/a$ 可以极大。

令 $L=\mathcal A-D_F^*D_F$，$\mathcal A=p\cdot\nabla_q-F\cdot\nabla_p$ 为原 Hamilton 漂移，$D_F$ 为两面动量梯度，$F=\nabla U=Kq+\epsilon q^{\circ3}$。平移未来窗口等于对 $u_d$ 作用平稳 Markov 半群。因此在生成元域内逐次求导有
$$
 \|u_d\|\le C_w,\qquad \|L^j u_d\|\le C_{w,j}d^{-j},\qquad
 \|D_F u_d\|^2=-\langle u_d,Lu_d\rangle\le C_w/d .                \tag{2602}
$$
导数恰将 $w$ 换成 $(-1)^j w^{(j)}$ 并乘 $d^{-j}$，用 (2592) 的有界算子范数。若直接以物理净热 $\int w(t/d)\,dQ_t/(M\sqrt d)$ 构造，(2580) 前的鞅界给完全相同的 (2600)–(2602)，且不需 $\tau$ 的移时。这也给出下文原轨道实验的观测量。记 $C_F$ 为给定全体位置及全部内点动量、仅对两面动量作高斯平均。由条件 Gaussian Poincaré，
$$
 \int_a^b\|(I-C_F)u_d\|^2\,\frac{dd}{d}\le C_w/a,\qquad
 |\langle u_d,\mathcal A f\rangle|\le
 C_w\big(d^{-1}\|f\|+d^{-1/2}\|D_F f\|\big).                     \tag{2603}
$$
第二式来自 $\mathcal A^*=-\mathcal A$ 与 (2602)。因此在完整带号总和的中点可一次重抽**全部面动量**，包括以任意方式依赖其余变量的高次混合项。热窗本身和过去未来段上的两面热浴仍然完整。以下用第二式检验内点应力和流。

## 2. 对真实位置 Gibbs 得到尺寸一致的应力估计

配置维数记 $V=(n+1)M^2$。用 $D_i=\partial_{q_i},\ D_i^*=-D_i+F_i$，标量算子 $A=D^*D$，$e(z)_{ij}=(D_i z_j+D_j z_i)/2$，刚体场空间 $\mathcal R=\{b+Tq:T^\top=-T\}$。向量和张量都用真实 $\mu_q$ 的欧氏或 Hilbert–Schmidt 二范数。本节需要的结论是
$$
 \begin{split}
 &\operatorname{dist}(z,\mathcal R)\le C\|e(z)\|,\\
 &h\perp\mathcal R\ \Longrightarrow\
   \exists S=S^\top,\quad (D^*S)_j=\sum_iD_i^*S_{ij}=h_j,\quad
             \|S\|+\|DS\|\le C\|h\| .
 \end{split}                                                       \tag{2604}
$$
常数独立于 $V$ 和充分小的 $\epsilon$。加权 Korn 不等式的一般框架见 [Carrapatoso、Dolbeault、Hérau、Mischler、Mouhot](https://arxiv.org/abs/2012.06347)。这里还需要应力多一个导数的界，以及增长维数下的常数，故给出本板证明。

由 $\nabla^2U\ge I$ 的对数 Sobolev 不等式，各居中 $q_i$ 一致次高斯。熵变分给
$\|q_i f\|^2\le C(\|f\|^2+\|Df\|^2)$，再把它用于 $q_i f$ 和 $Df$，得到 $\|q_i^2 f\|\le C(\|f\|+\|Df\|+\|D^2 f\|)$。可对张量的各个分量使用不同 $i$ 后求平方和。若 $v$ 为带一个待收缩指标的向量，分部给
$$
 \|D^*v\|^2=\sum_{ij}\langle D_i v_j,D_j v_i\rangle+
        \langle v,(\nabla^2U)v\rangle\le C(\|Dv\|^2+\|v\|^2).
                                                                    \tag{2605}
$$
最后用 $I\le K\le13 I$（任取一致上界亦可）及 $\nabla^2 U=K+3\epsilon\operatorname{diag}(q_i^2)$。余下指标只按平方求和，没有取全板最大刚度。

给定 $h\perp\mathcal R$，分量求 $\phi=A^{-1}h$（取零均值），设 $m_{ij}=\mu_q[D_i\phi_j]=\mu_q[q_i h_j]$。因 $h$ 正交旋转，$m$ 对称。再分量求 $\Psi_{ij}=A^{-1}(D_i\phi_j-m_{ij})$。由 (2596) 的静态分部和谱隙，
$\|m\|+\|D\phi\|+\|D^2\phi\|+\|D\Psi\|+\|D^2\Psi\|\le C\|h\|$。还有
$$
                         \|D^3\Psi\|\le C\|h\| .                    \tag{2606}
$$
事实上 $A D_s\Psi_{ij}=D_sD_i\phi_j-\sum_v U_{sv}D_v\Psi_{ij}$。再用标量 Bochner 界，右侧 Hessian 的 $K$ 部分至多 $C\|D\Psi\|$；对角余项按 (2605) 前的二次乘子界，至多 $C\epsilon(\|D\Psi\|+\|D^2\Psi\|+\|D^3\Psi\|)$。最后一项可吸收。为避免先假设三阶导数有限，可把单点四次势的二阶导数平滑截至 $C\epsilon\min(q_i^2,R^2)$，在 $|q_i|\le R$ 保持原值，偶凸延伸。此时 Hessian 有界，分量求导的等式先在分布意义成立，由 (2596) 给三阶可积（固定 $R,V$ 的初界允许依赖 $R,V$）。正当化也可对光滑输入用紧支弱解测试，$C_c^\infty$ 核同 R104 第 5 节。截断后所有乘子、Bochner 及吸收后常数仍一致。用紧支光滑原始输入减去其 $\mathcal R$ 投影，各 $R$ 分别运算；固定有限维下测度、各有限维 Gram 及刚体投影系数收敛（受钉扎高斯矩控制）。局部弱紧性及递增球下半连续性传回应力等式和各界；最后按二范数稠密延拓。这里只截静态估计的证明，没有改热轨道的势。

对任意试场 $z$，两次静态分部给
$$
 \langle z,h\rangle=\langle e(z),m\rangle+
 \sum_{ijk}\langle D_k e_{ij}(z)+D_i e_{kj}(z)-D_j e_{ik}(z),
                                          D_k\Psi_{ij}\rangle .     \tag{2607}
$$
因右端括号是 $D_kD_i z_j$。将三个导数分别搬到 $\Psi$ 侧并对两个自由指标对称化，便得到 $\langle e(z),S\rangle$。这是构造 $S$ 的线性公式。每个收缩散度由 (2605) 控制；对它求一次导数，用 $D_sD_i^*=D_i^*D_s+U_{si}$、(2605)、(2606) 及同样的对角乘子界，得 $\|S\|+\|DS\|\le C\|h\|$。不需知道真实动力学的逆。再对单位 $h\perp\mathcal R$ 取上确界，即得 (2604) 第一式。

刚体旋转仍须单独支付。令 $r=b+Tq\in\mathcal R$，$v_r=D^*r=F\cdot(b+Tq)$。在原 Gibbs 下有
$$
 c\big(|b|+\|[K,T]\|_{\rm HS}+\epsilon\|T\|_{\rm HS}\big)
       \le\|v_r\|,\qquad \|Dv_r\|\le C\|v_r\|,\qquad
                   \|r\|\le C\epsilon^{-1}\|v_r\|.                 \tag{2608}
$$
奇项 $b\cdot F$ 的平方是 $\mu_q[b^\top(\nabla^2U)b]\ge |b|^2$。偶项中最高阶是 $\epsilon\sum_{ij}T_{ij}q_i^3 q_j$，不同有序非对角点对的最高单项式不同。由 [真实四阶 Gram (173)](ROUND20_TRUE_ENDPOINT.md)，最高正交阶范数至少 $c\epsilon\|T\|_{\rm HS}$。独立地，四次项的居中二范数及其梯度至多 $C\epsilon\|T\|_{\rm HS}$：位置 Poincaré 后一项用 $\operatorname{Cov}(q^{\circ3})\le CI$，另一项用 $\mu_q[q_i^4|(Tq)_i|^2]\le C\sum_j|T_{ij}|^2$（线性形式次高斯）。二次项居中后按 (173) 下界为 $c\|[K,T]\|_{\rm HS}$，结合前两界即得第一式。对它求导用 $\operatorname{Cov}(q)\le I$；$b\cdot F$ 的导数再用单点四矩。这证明第二式，第三式由 $\operatorname{Cov}(q)\le I$ 和第一式。

因此对任意向量场 $z$ 有
$$
 \|z\|\le C\epsilon^{-1}(\|e(z)\|+\|D^*z\|) .                     \tag{2609}
$$
取 (2604) 的刚体投影 $r$。因 $\|v_r\|^2=\langle Dv_r,r-z\rangle+\langle v_r,D^*z\rangle$，故 (2608) 给 $\|v_r\|\le C\|r-z\|+\|D^*z\|$；再用前式。这正是四次势破除连续旋转对称性所支付的 $1/\epsilon$。此费用即使在实际镜像奇扇区也不能删去。取法向自由端归一驻波 $e_0,e_1$，$T=(e_0 e_1^\top-e_1e_0^\top)\otimes I_D/\sqrt{2D}$。它横向不变、镜像奇，$\|[K,T]\|_{\rm HS}=2-2\cos(\pi/(n+1))$，$\|T\|_{\rm HS}=1$。由 $\mu[q F^\top]=I,\ \mu[FF^\top]\le CI$ 有 $\mu[qq^\top]\ge cI$，故 $\|Tq\|\ge c$，而 $\|v_{Tq}\|\le C(n^{-2}+\epsilon)$。在谐极限只用一致常数会漏掉这两个相邻驻波的真实近旋转。

## 3. 速度二阶应力与非梯度流的实际去向

对任意位置向量场 $z$，取 $f=p\cdot z(q)$。其 Hamilton 导数为 $(pp^\top-I):e(z)-D^*z$。记 $h_z$ 为此式，条件动量正交给 $\|h_z\|^2=2\|e(z)\|^2+\|D^*z\|^2$。由 (2603)、(2609)，整个值域闭包的真实投影 $P_{\rm bal}$ 满足
$$
 \int_a^b\|P_{\rm bal}u_d\|^2\,\frac{dd}{d}
                       \le C_\ell n/a=O_\ell(k\delta^2).            \tag{2610}
$$
这里 $\|f\|+\|D_Ff\|\le2\|z\|$。特别地，**所有满足 $D^*z=0$ 的构型流场**，其纯应力 $(pp^\top-I):e(z)$ 均可在完整中间配对中合计删去，$z$ 可以非线性依赖全体位置。对 $z=T F$、任意常反对称 $T$ 有 $D^*z=0$，于是原 Hessian 的所有旋转方向在速度应力上的测量均被包含，毋须假定 $T$ 是位移卷积。对 $z=Tq$ 则 $e(z)=0$，所有构型扭矩 $F^\top Tq$ 亦在 (2610) 中。这一统一界不用将大量矩阵元逐项计价。若 $z$ 在面分量恒为零，(2603) 的第二项严格消失，单独该子族的总费用可取 $C_\ell n/a^2$。

为处理动量奇状态，给任意 $h(q)\in L^2(\mu_q;\mathbb R^V)$ 构造**一次速度读数** $p\cdot h$ 的替代量。先在有限维位置空间 $\{v_r:r\in\mathcal R\}$ 取 Riesz 向量 $\psi$，满足 $\langle\psi,v_r\rangle=\langle h,r\rangle$。由 (2608) 它存在且 $\|\psi\|+\|D\psi\|\le C\epsilon^{-1}\|h\|$。故 $h-D\psi\perp\mathcal R$。按 (2604) 取对称应力 $D^* S=h-D\psi$，有
$$
 \|\psi\|+\|S\|+\|DS\|\le C\epsilon^{-1}\|h\|,\quad
 B_3h=\tfrac12:p^{\otimes3}:DS,\quad
 f_h=\tfrac12(pp^\top-I):S-\psi,\quad
               \mathcal A f_h=B_3h-p\cdot h .                      \tag{2611}
$$
冒号中的三阶 Hermite 为 $p_i p_j p_k-\delta_{ij}p_k-\delta_{jk}p_i-\delta_{ki}p_j$，系数自动对称化。直接作用 $\mathcal A$，三阶普通积的收缩与 $-\mathcal A(\operatorname{Tr}S)/2$ 合并为 $p\cdot\operatorname{div}S$；原力项为 $-p\cdot SF$。若 $h\perp\mathcal R$，可取 $\psi=0$，(2611) 的 $1/\epsilon$ 改为 $1$。近旋转例说明在 $h=Tq$、$\|T\|_{\rm HS}=1$ 时，任意 $h=D\psi+D^*S$ 均有 $\langle \psi,v_{Tq}\rangle=\|Tq\|^2\ge c$，因此一般情形不能也取这一改进。上述有限阶恒等式亦对闭包成立：$D^*S$、$DS$ 均在二范数中，$SF$ 作为收缩由二者的差在固定板上可积，$D_F f_h$ 只用 $S$。对原生成元分部可用能量截断再取极限，或先作紧支光滑逼近；固定板光滑截断乘子产生的一阶 Hamilton 误差取总能量的截断时为零，所得面梯度误差由高斯动量和局部逼近消去。

记 $m_1(u)=\mathbb E[p u\mid q]$，$\Pi_j^p$ 为给定位置时的第 $j$ 阶速度 Hermite 投影；$B_3$ 将位置向量场映至第 3 阶。由 (2611)，$\|f_h\|+\|D_F f_h\|\le C\epsilon^{-1}\|h\|$。先在每个 $d$ 对单位 $h$ 取上确界再积分，(2603) 给
$$
 \int_a^b\|m_1(u_d)-B_3^*\Pi_3^p u_d\|^2\,\frac{dd}{d}
                         \le C_\ell n/a .                           \tag{2612}
$$
若先把左端差投到 $\mathcal R^\perp$，右端改为 $C/a$。又因 $\|B_3\|\le C/\epsilon$，(2603) 的第一式允许在 (2612) 中把右边读数的三条速度腿**全部限制到内点**，附加费用至多 $C_\ell n/a$。任何位置权、任意非梯度的一次流、甚至近乎刚性的驻波旋转，都不能额外独立传递那个奇信号。它们仍可由三条内点速度的联合涨落携带。这并未说一次速度读数本身趋零。

## 4. 代回带号电导，保留真实传递的度量

可以将 (2612) 及 [R104 (2596)–(2597)](ROUND104_CONDITIONAL_HEAT.md) 同时代回 (2601)，使剩余量完全由至少两条内点速度的读数决定。具体写法也防止遗漏近旋转的 $1/\epsilon$ 放大。先取 $y=C_Fu_d$，在其空间内令 $\mathcal L$ 为第 0 阶及第 1 阶内点速度，$\mathcal H$ 为其正交补。只需零均值状态（$u_d$ 镜像奇）。低次测试写作 $v(q)+p_I\cdot h(q)$，$\mu_q v=0$，$h$ 只在内点非零。定义 $T:\mathcal L\to\mathcal H$，施以 $C_F[Jv+B_3h]$，其中 $J$ 是 (2596) 的应力算子。它保动量奇偶；$\|T\|\le C/\epsilon$，且以固定板已知的静态算子给出。由 (2603)、(2611)、(2596) 后的 Hamilton 恒等式，及高斯面删除的费用，
$$
 \int_a^b\|y_{\mathcal L}-T^* y_{\mathcal H}\|^2\,\frac{dd}{d}
                  \le C_\ell n/a .                                  \tag{2613}
$$
在偶部用 $\mathcal A(p\cdot D A^{-1}v)=Jv-v$；在奇部用 (2611)。将 $u_d$ 换成 $C_Fu_d$ 时，$\|Jv+B_3h\|\le C\epsilon^{-1}(\|v\|+\|h\|)$，故面误差的平方积分至多 $C_\ell n/a$。静态位置与动力学噪声未作独立近似。

为使最后的带号求和不乘未知的 $\int\|u_d\|^2\,dd/d$，不能只用 (2613) 将低次直接替换后平方。取正交投影到 $\{v-Tv:v\in\mathcal L\}^\perp$，其删去分量的平方是 $\|(I+T^*T)^{-1/2}(y_{\mathcal L}-T^*y_{\mathcal H})\|^2$。此投影和 $C_F$ 均与 $\Theta$ 对易。余下的正交投影在 $\mathcal H$ 的等距坐标中为
$$
 z_d=(I+TT^*)^{-1/2}(Ty_{\mathcal L}+y_{\mathcal H}),\qquad
 G_n(0)-g_p=-c_w^{-1}\int_a^b
       \big(\|z_d^{\rm even}\|^2-\|z_d^{\rm odd}\|^2\big)
                                      \frac{dd}{d}+o(1).             \tag{2614}
$$
这里 $\mathcal H$ 的第 2、3 阶以外 $T^*$ 为零，度量不变。$z_d$ 的定义仍读取低次数据并将其传至高次坐标。实际可以**只测高次原始数据**：令 $y_*=\Pi_{\mathcal H}C_Fu_d$，则与 $z_d$ 比较，
$$
 \widetilde z_d=(I+TT^*)^{1/2}y_*,\qquad
 \|z_d-\widetilde z_d\|
 \le \|y_{\mathcal L}-T^*y_*\|\le C_{w,\ell}\sqrt{n/d} .
                                                                    \tag{2615}
$$
第一界因 $(I+TT^*)^{-1/2}T$ 为收缩，第二界须用 (2613) 证明中的**逐尺度** (2603)，两次面及原导数误差各为 $O(\epsilon^{-1}d^{-1/2})$。关键是 $\int_a^b\sqrt{n/d}\,dd/d\le2\sqrt{n/a}=O(\sqrt k\,\delta)$。而 $\|z_d\|\le\|u_d\|\le C$，故在 (2614) 中以 $\widetilde z_d$ 直接代替 $z_d$ 的带号平方，所有尺度的绝对费用至多 $C_\ell(\sqrt{n/a}+n/a)=o(1)$。这保留了 $TT^*$ 对近旋转的真实放大，无需对其作谱截断。展开后的可测量式为
$$
 G_n(0)-g_p=-\frac1{c_w}\int_a^b
  \left[\langle\Theta y_*,y_*\rangle+
               \langle\Theta T^*y_*,T^*y_*\rangle\right]\frac{dd}{d}
  +o(1).                                                            \tag{2616}
$$
此式右端的中间状态只读至少两个内点动量的条件 Hermite 分量，任意全板位置依赖仍在。权重 $T^*$ 的存在意味着不能把原低次能量直接当作零。两端仍可取 (2600) 各含真实立方力的原块。

若先用 (2610) 的纯应力子空间投影 $P$ 作一次删除，则在 $u'_d=(I-P)u_d$ 上依次进行面删除及上述图空间投影，也可在 (2614) 中使用所得 $z'_d$。这是因为三个删除均是与 $\Theta$ 对易的正交投影，每次作用于已删除的读数时，新增损失的范数不超过该投影在原 $u_d$ 上的损失加此前删去的范数；只重复固定次数即可。**不**要求这些投影彼此对易，也不将大范数 $T$ 用于放大先前删除的误差。R104 的慢时间限制仍可先插入：从 (2602) 得 $\|P_su_d-u_d\|\le C s/d$，故对 (2599) 的同一慢谱投影，损失的平方积分至多 $C S/(\eta a)=o(1)$。

## 5. 原板实验、复用依据与未付的量

[程序](../scripts/check_slow_bath.py)及[参数与独立样本误差](../scripts/round105_slow_bath.json)用原模型 $n\epsilon^2=1$，两块板 $(n,M)=(3,3),(5,4)$ 各 192 个独立真实 Gibbs 初态。每个初态另取一份独立动量，分别只替换面动量及替换全部动量。每组从原初态、两种替换态及动量反演态出发，同组用公共噪声降低方差，独立生成两组。于是两组热差的乘积除二是条件方差的无偏估计（对离散模型真实取样）。物理净热用支在 $[d,2d]$ 的单位积分权 $30x^2(1-x)^2,\ x=t/d-1$；此 $C^1$ 权已足够作一次生成元导数及两窗分部，未调用高次窗导数。并取 $S_{ii}=a_iq_i^2$、面系数为零、内部左右符号相反的具体应力检验 (2611) 中的一次与三次项。用另 4096 个 Gibbs 态校准测试差的二范数，对同一时刻两端的速度 Hermite 和 Hamilton 导数作独立代数核对。以下为细步长的估计及一个中点样本标准误，有限样本的方差估计允许为负。

| $(n,M)$ | 等待 $d$ | 只更换面动量的条件方差 | 更换全体动量的条件方差 |
|---|---:|---:|---:|
| $(3,3)$ | 3 | $0.00108\pm0.00040$ | $0.01372\pm0.00486$ |
| | 12 | $-0.00002\pm0.00011$ | $-0.00006\pm0.00099$ |
| $(5,4)$ | 5 | $0.00025\pm0.00016$ | $0.00989\pm0.00385$ |
| | 10 | $0.00105\pm0.00029$ | $0.01648\pm0.00317$ |
| | 20 | $0.00011\pm0.00008$ | $-0.00010\pm0.00118$ |

细步 $n/64$，粗步 $n/32$，按相同 Brownian 增量配对。第二块板 $d=10$ 的面方差粗细差为 $0.000264\pm0.000084$；有可辨步长效应，未采用该点拟合连续时衰减。小板上面动量和全部动量的重抽结果不同，等待效应不单调，各尺寸最大时长均不足以检验 (2616) 的 DC 总和。离散热量账本的最大绝对误差 $2.47\times10^{-11}$，明确三阶 Hermite 表达与原 Hamilton 导数的差小于 $3.6\times10^{-15}$。对上述相邻驻波实测构型扭矩的均方根分别为 $0.1342$ 和 $0.0651$；解析的 $1/\epsilon$ 代价来自 (2608) 后的跨尺寸示例，两个数值点不构成缩放证明。

本轮从现有统一武器库复用 [ARC-3D-083 的双块受力恒等式](https://github.com/walu7827/hilbert-sixth-fourier/blob/ceff758b/harnessing_framework/archive/lemmas/ARC-3D-083.md) 和 [ARC-3D-088 的任意块权矩界](https://github.com/walu7827/hilbert-sixth-fourier/blob/ceff758b/harnessing_framework/archive/lemmas/ARC-3D-088.md)，以 (2592) 将离散网格转成时间波形。[ARC-3D-085 的秩界](https://github.com/walu7827/hilbert-sixth-fourier/blob/ceff758b/harnessing_framework/archive/lemmas/ARC-3D-085.md) 仅删两点配对，不能直接用于本轮的完整条件热。静态 Korn 文献亦未自动提供 (2604) 所需的统一一阶应力提升。本轮未复核全部上游推导，未运行 Lean 或 CI。

代回第⑥行后，原有的相隔很远、各含真实力的两端都保留；完整面动量、任意位置读数及所有一次内点速度读数不必另行测量。尚须证明 (2616) 两个带号项的总和趋零。下次直接在这两项上估计**仅有两条或三条内点速度时的晚端热响应**与更高阶响应之间的净差，尤其保留二阶应力及近旋转权对返回量的放大。现有界不能将切口的所有内点速度独立重抽。
