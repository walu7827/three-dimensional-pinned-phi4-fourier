# R123　从逐板电阻中分出完整的无碰撞端面电阻

[R122](ROUND122_CONTACT_RESISTANCE.md) 从原电阻中分出了两项接触成本，三维合计约 14.23412。本轮把有限支撑的谐端面试探接到**真实**势的导数上。在逐板零频，原电导由一个非负量决定。它只测两个不同内点动量的四次力，在 [R121](ROUND121_SECTION_REMAINDER.md) 指定的正交传播中计算。端面留下的误差对所有更细频宽有同一个界。由此分出的无碰撞端面电阻约为 15.77335。两数指先后两种分解，不能相加。

## 1. 固定原板与精确通量重叠

用物理时间、真实单位温度 Gibbs 内积、法向层 $0,\ldots,n$ 与横向周期 $M\asymp n$。$H=-p\cdot\nabla_q+F\cdot\nabla_p$，$F=K_0q+\epsilon q^{\circ3}$ 为原力势梯度，$D=\partial^*\partial$ 只在两面动量上，$T=-L=H+D$。温差导数仍在有限板上先取，$n\epsilon^2\to\ell>0$ 前先取该板 DC。所有标量均居中。$J_i$ 是 (2854) 的单位横边长截面热流；$Q$ 同时投去 $\mathcal F=\operatorname{span}(E_2,\ldots,E_{n-2})$ 及 $J_1,\ldots,J_{n-2}$。这些被投去的函数均不含面动量。记 $A=QT|_Q$，$R_z=(A+z)^{-1}$，$\mathcal M_f=\langle f,R_z f\rangle$。取 (2856) 的 $a,u$、$\psi=Tu/a$ 和 (2857) 的 $e$；$\partial e=h$，$Ae=A^*e=b=\partial^*h$，$\langle\psi,e\rangle=-1$（$T^*e$ 对 $u$ 的分量为 $-u$）。由 (2861) 得 $\mathcal M_\psi(0+)=1/G_n^{\rm dc}$。

取 [R35 (370)–(376)](ROUND35_LAYER_REPAIR.md)、[R36 (400)](ROUND36_DC_TRACES.md) 的邻接级数 $\beta=\sum_{k=0}^{m}(9I-L_c)^k e_1/9^{k+1}$，$m=\lfloor\sqrt{\log(n+2)}\rfloor$。横模 $k_\perp$ 上 $L_c=(v+2)I-2(S_++S_+^*)$，$v=7-2\cos k_2-2\cos k_3$。令 $S$ 在层 $i>j$ 的块为卷积 $\beta_{i-j}$，上三角取负转置，对角零。矩阵延伸到两面。在原 Gibbs 中取
$$
 t=\frac{p^\top S F}{2M},\qquad
 d=\frac12\int_n\beta_1(k_\perp)\,dk_\perp,\qquad
 \langle J_i,t\rangle=d,\quad P_{\mathcal J}t=d\,u/a .
 \tag{2881}
$$
$\int_n$ 是横模的归一求和，$\mathcal J$ 张成上述全部截面。事实上逐点对 $J_i=-(p_i+p_{i+1})^\top(q_{i+1}-q_i)/(2M)$ 积去动量，再用 $\mu F_xq_y=\delta_{xy}$。相邻的两块各给一次同横点系数，得到 (2881)。由 (2856) 中 Gram 方程得到投影式。位置分部还给 $\mu FF^\top=\mu\nabla^2 U\le C I$，所以 $\|t\|\le C\sqrt n$、$\|\partial t\|\le C$。关键是这里用真实 $F$，没有把静态配对误差留给零频逆。$d\to C_{\rm free}$，其中 $C_{\rm free}=0.063398080061626\ldots$ 见 (376)。

定义 $S^\circ$ 为两端面的行和列同时置零的矩阵。对这类矩阵令
$$
 B(V)=\frac{3\epsilon}{2M}\sum_{x>_1y} V_{xy}(q_y^2-q_x^2)p_xp_y,
 \qquad B=B(S^\circ),\qquad
 Ht=-\partial^*d_p-B-\partial^*r_e,\quad \|r_e\|\le C\epsilon .
 \tag{2882}
$$
$>_1$ 只比较法向层。力与力的收缩因反对称精确为零。常系数 Hessian 给 $p^\top S K_0 p/(2M)=\partial^*d_p$，采用 [R37 (423)](ROUND37_GIBBS_RETURN.md) 的面行 $d_p=\eta(d^*\!_{\rm diff}\beta)^Tp/(2M)$，其中 $d_{\rm diff}$ 是 (370) 的层差分，$\eta$ 左正右负。其余 Hessian 给 $B(S)$。含面点的项把一个面动量作为 $\partial^*$ 提出，面面项只计一次；每行绝对和有界且有 $2M^2$ 个面点，故得所示估计。$B$ 的两动量不同，因而它对所有中心层能量、所有奇截面流正交，已在 $Q$ 内。独立高斯动量只保留相同无序点对，真实位置四矩一致有界，给 $\|B\|\le C\epsilon\sqrt n$。这里保留同一个量的全部点对交叉传播。

## 2. 把端面试探的误差放进真实的逆

令 $g=\sqrt n f_n$，其中 $f_n$ 为 (373) 取半因子后的真实动量偶试探。$Hg=\partial^*j$，$j$ 对动量为偶，$w_n=\partial g+j$。$g$ 包含 (369) 的非线性薄层修正。由 (371)–(373)、(423)–(424) 及 [R102 (2545)–(2547)](ROUND102_ANGULAR_RETURN.md) 同一个面行计算，
$$
 \|h-\partial g-d_p\|+\|j-\partial t\|\le\eta_n=o(1),
 \quad \|h-w_n\|^2\to C_{\rm free},\quad
 \|g\|\le H_m=\exp(C(m+2)\log(m+3))=n^{o(1)} .                 \tag{2883}
$$
动量行用 $e_0-A_{\rm row}=d_{\rm diff}^*\beta$。位置行用 $S$ 在左面为 $-(0,\beta)^T$、$c=K_0(0,\beta)+O((8/9)^m)$。右面反射变号；真实 $F$ 的立方项以 $\operatorname{Cov}(q^{\circ3})\le CI$ 支付 $O(\epsilon)$。其余薄层修正付 $O(\epsilon H_m)$。两行因动量奇偶分开，均在两面的实际范数中计量。

$t_f$ 为 $t$ 中含面动量的部分，$Dt=t_f$。用只在面动量上的高斯 OU 逆 $l_g=D^+Hg$。给定其余变量后 $Hg$ 的面平均为零，按面 Hermite 次数除以正整数即可。$\partial l_g$ 是 $j$ 在面梯度闭包的正交投影。$l_g$ 和 $t_f$ 均在 $Q$，因为其条件面平均为零。令 $l=t_f-l_g$，则 $\|\partial l\|+\|l\|\le2\eta_n$，用条件高斯 Poincaré 即得。定义
$$
 X=Qt+e-Qg-l,\qquad w=AX,\qquad \Theta w=w,\qquad
 \langle\psi,X\rangle=-1,\quad
 \kappa=\|\partial X\|^2=\|h-\partial g\|^2+\|\partial l_g\|^2
       \longrightarrow C_{\rm free},\quad \|X\|\le C\sqrt n .       \tag{2884}
$$
$\Theta$ 反转动量。$Q$ 不改变面梯度，$QH Qg=Hg$ 因为 $H\mathcal F=T\mathcal F$ 全被投去且 $Hg=\partial^*j$。$QHe=0$，$DQt-Hg-Dl=0$ 使 $w$ 的奇部精确消失。$\langle\psi,Qg\rangle=-\langle u/a,Hg\rangle=0$ 由面分部。$\partial X=h-\partial g+\partial l_g$ 的两部分奇偶正交；(2883) 且 $\partial t$ 是梯度，故 $\|\partial l_g-j\|=o(1)$。这些操作只涉及每块板的多项式及有限维投影。

用 (2881) 计算 $QHQt=QHt-d\psi$，得到
$$
 d\psi+w=-B+E,\quad
 E=\partial^*(h-\partial g-d_p-r_e)-QHl,\qquad
 \sup_{0<z\le 1/n}\sqrt{\mathcal M_E(z)}=o(1).                    \tag{2885}
$$
定义 $\|v\|_z^2=\|\partial v\|^2+z\|v\|^2$，则 $\|R_z f\|_z^2=\mathcal M_f(z)$。在 $Q$ 中任一面散度均满足 $\|R_z\partial^*r\|_z\le\|r\|$。用 $QHl=Al-Dl$ 与 $R_z Al=l-zR_z l$，得 $\|R_z QHl\|_z\le 2\|\partial l\|+2\sqrt z\|l\|$。所以 (2885) 控制的是到达测量槽的误差，包含它同体力的交叉；没有用可能随板厚增长的 $\|R_0\|$ 乘一个静态小量。

## 3. 逐板零频及任意更细的正频宽

以下均取 [R99](ROUND99_DELAYED_HEAT.md) 的 $\delta\to0$ 和 $z_*=\delta/n$。$w,\psi$ 偶，动量反演 $\Theta R_z\Theta=R_z^*$ 使它们两种次序的配对相同。将 $R_z w=X-zR_zX$ 代入平方，
$$
 d^2\mathcal M_\psi(z)=2d-\kappa+\mathcal M_{d\psi+w}(z)
                  +z\langle 2d\psi+w,R_z X\rangle .              \tag{2886}
$$
最后一项绝对值至多 $C(\sqrt{nz\mathcal M_\psi(z)}+nz)$，因为 $\|R_z^*w\|=\|R_z w\|\le2\|X\|$。按 (2864) 的正谱，$z\mathcal M_\psi(z)$ 递增，在 $z_*$ 处由 (2861) 至多 $C_\ell\delta/n$。故对所有 $0<z\le z_*$，此项为 $O_\ell(\sqrt\delta)$。三角不等式及 (2885) 给
$$
 \sup_{0\le z\le z_*}
 \frac{|d^2\mathcal M_\psi(z)-(2d-\kappa)-\mathcal M_B(z)|}
      {1+\sqrt{\mathcal M_B(z)}}=o_\ell(1).                         \tag{2887}
$$
零点在每板先取右极限。为核实它对这里的各个源均存在，用 [R31 (309)](ROUND31_LOW_FREQUENCY.md) 在固定板上先取完整 $U_z=(T+z)^{-1}$ 的多项式配对极限。删除有限维子空间 $P$ 后的逆在正交补上等于 $U_z-U_z P(PU_zP)^{-1}P U_z$，由方程加一个 $P$ 中乘子即得。依次删 $\mathcal F\oplus T\mathcal F$ 和 $u$。第一次零端有限矩阵以 $f_i,Tf_i$ 为基，两个非对角块为 $\pm\operatorname{Gram}(f_i)$，右下为零，因为 $U_zTf=f-zU_zf$、$U_z^*Tf=-f+zU_z^*f$ 且 $\mathcal F\perp T\mathcal F$。第二次分母趋向 (2859) 的严格正 $G_n^{\rm dc}$。不要求这些有限矩阵的逆在板间一致有界。

写 $C=C_{\rm free}$。因 $2d-\kappa\to C>0$，(2887) 可安全地取倒数，即使沿某列 $\mathcal M_B(0)$ 无界也成立：
$$
 G_n^{\rm dc}=\frac{C^2}{C+\mathcal M_B(0)}+o_\ell(1),\quad
 G_n^{\rm dc}\to G_\ell\quad\Longleftrightarrow\quad
 \mathcal M_B(0)\to C^2/G_\ell-C .                                  \tag{2888}
$$
具体地，分母误差是 $o(1)(1+\sqrt{\mathcal M_B})$，除以 $C+\mathcal M_B$ 一致趋零。若 $nz=\beta$ 满足 $\delta^2\ll\beta\ll1$，(2861) 已给有界 $\mathcal M_\psi(z)\to1/G_\ell$，此时 (2886) 的末项仍消失，(2885) 与 (2886) 又给 $\mathcal M_B(z)$ 有界并趋于 (2888) 的右侧。因 [R122 (2878)](ROUND122_CONTACT_RESISTANCE.md) 及 [R27](ROUND27_KINETIC_DC.md) 的厚板律，该目标至少为 $\ell C^2/K_{3,11}>0$，且除以 $\ell$ 后趋于 $C^2/K_{3,11}$。这一步只识别目标值；尚未把固定板零端接到它。

完整真实动力学和 $Q$ 动力学对同一 $B$ 的测量也可对应。令 $\mathcal N_B(z)=\langle B,U_zB\rangle$。由 (2547)，$\mathcal N_B(z)=C-G_n(z)+o_\ell(1)$ 在 $0\le z\le z_*$ 一致。按 (2858)–(2861)，若 $g_0(z)$ 表示那里 $u$ 在只删除 $\mathcal F\oplus T\mathcal F$ 后的自配对，则 $G_n(z)=g_0(z)+o_\ell(1)$，$1/g_0=z/a+\mathcal M_\psi$。$0<g_0\le C_1$ 且 $z/a=O(\delta)$ 给 $\mathcal M_\psi\ge c>0$，故 $G_n(z)=1/\mathcal M_\psi(z)+o_\ell(1)$。代入 (2887) 得
$$
 \sup_{0\le z\le z_*}
 \left|\mathcal N_B(z)-\frac{C\mathcal M_B(z)}{C+\mathcal M_B(z)}\right|
   \longrightarrow0 .                                                \tag{2889}
$$
完整动力学读取的是损失的电导，删去储能和截面流后读取的是剩余电阻所对应的量。两者共有一个确定的四次输入，传播算子不同。

## 4. 远点对可以一致截去，可能发散的方向只有一个

对任意实偶横向卷积系数 $s_j(y)$，按 (2881) 构造反对称 Toeplitz 矩阵 $S_s$，法向支撑小于 $n-1$，设 $b_s=\sum_{j,y}|s_j(y)|$。$d_s=s_1(0)/2$，即法向相邻且横向同点的物理系数的一半。令 $B_s=B(S_s^\circ)$、$t_s=p^\top S_sF/(2M)$。逐项重复 (2881)、(2882) 得
$$
 B_s+d_s\psi=-AQt_s+\partial^*(\partial t_s-d_{p,s}-r_{e,s}),
 \quad \sqrt{\mathcal M_{B_s+d_s\psi}(z)}
      \le C(1+\sqrt{nz})b_s .                                      \tag{2890}
$$
这里的 $d_{p,s}$ 由 [R102 (2544)–(2546)](ROUND102_ANGULAR_RETURN.md) 的面行得到，各面行和至多 $Cb_s/M$。$\|\partial Qt_s\|\le Cb_s$、$\|Qt_s\|\le C\sqrt n b_s$。用 $R_z AQt_s=Qt_s-zR_z Qt_s$ 及面散度收缩证明。逐板零端由 §3 连续延伸。若某列板在 $0\le nz\le1$ 中的 $\mathcal M_\psi(z)\to\infty$，对任意有限组 $b_s$ 一致有界的核，其对称互谱的 Poisson 配对除以 $\mathcal M_\psi$ 后，与矩阵 $(d_sd_{s'})$ 的差逐项趋零。证明是在能量内积中以 $-d_s R_z\psi$ 替换 $R_z B_s$，余项范数一致有界，再作 Cauchy。这一可能的发散是否发生仍未知。只要控制同横点最近邻单位核 $s_1(0)=1$ 的零频读数有界，就足以排除电阻发散；识别有界值仍要保留全部相关系数。

对 (2882) 的实际场，把 $j+\operatorname{dist}_{\mathbb T_M^2}(y,0)>b$ 的系数直接置零，记所得 $B^{\le b}$，距离用图距。对任一 $b\ge1$，被删部分的 $d_s$ **精确为零**。邻接级数第 $k$ 项的支撑距离至多 $k+1$，总绝对和至多 $(8/9)^k/9$，于是
$$
 \sup_{0\le nz\le1}
 \sqrt{\mathcal M_{B-B^{\le b}}(z)}\le C(8/9)^b .                   \tag{2891}
$$
这比重新取前 $b$ 项更适合此投影，后者会改变 $s_1(0)$，因 (2890) 得另外付 $|d_s|\sqrt{\mathcal M_\psi}$。在 (2891) 中先固定精度再取板长，交叉由同一个能量内积估计。它删的是**点对间距**。两点虽都在内层，仍允许其中之一靠近端面；完整动力学中已有的近面删除估计 (2548) 没有在 $Q$ 中自动沿用。

对原点附近的锐频窗也能定位同一个力。记 $D_f(r)=\pi\nu_f([-r,r])/(2r)$，$\nu_f$ 是 $Q$ 传播的偶时间谱。对 $0<r_n\le z_*$，
$$
 \begin{aligned}
 d^2D_\psi(r_n)&=2d-\kappa+D_B(r_n)+o(1)
          &&\text{若 }D_\psi\text{ 或 }D_B\text{ 有界},\\
 d^2D_\psi(r_n)/D_B(r_n)&\to1 &&\text{若 }D_B(r_n)\to\infty .
 \end{aligned}                                                       \tag{2892}
$$
具体地令 $v=d\psi+w$。按 [R122 (2874)](ROUND122_CONTACT_RESISTANCE.md) 对紧支偶光滑测试作两次时间分部，$w,w$ 的缩放谱为 $\kappa\,dx/\pi+O_h(nr)$，$v,w$ 为 $(\kappa-d)\,dx/\pi+O_{h,\ell}(\sqrt\delta)$，因为 $\langle v,X\rangle=\kappa-d$、$r\mathcal M_v(r)\le z_*\mathcal M_v(z_*)=O_\ell(z_*)$、$\|X\|=O(\sqrt n)$。用 $w$ 正谱光滑夹逼区间：边条质量的缩放上极限为 $O(\gamma)$，宽度 $\gamma$；有界的 $D_v$ 与边条 $w$ 作 Cauchy 只付 $O(\sqrt\gamma)$。由 (2885) 有 $D_E(r)\le\pi\mathcal M_E(r)=o(1)$，故 $D_v,D_B$ 的平方根差趋零。有界性也可由 $d\psi=v-w$ 从另一端转回。发散时直接用 $D_w=O(1)$ 及三角式即可。对 $\delta^2\ll nr_n\ll1$，由 (2888) 后的任意倍宽极限和 (2865) 的正谱论证得 $D_B(r_n)\to C^2/G_\ell-C$。同理逐板 $D_B(0+)=\mathcal M_B(0)$。这里只比较对称区间密度，无须假设每板有连续谱密度。

## 5. 核对与尚欠的估计

[真实单列 Gibbs 多项式计算](../scripts/check_bulk_resistance.py)及[输出](../scripts/round123_bulk_resistance.json)采用 $n=6,\epsilon=.2$ 的两种位置求积以及 $n=8,\epsilon=.35$ 的留出板，单独构造 $t,g,l,B,E$。在有限 Galerkin 空间以 $z=0,.001,.02,.09$ 检查 (2881)、(2884)–(2886) 的符号、交叉和归一，最大代数误差 $4.9\times10^{-10}$。该低阶空间中 $B$ 的零宽读数约 $10^{-15}$；正宽读数和误差槽可分别非零。零端使用有限矩阵伪逆，此结果不能决定原板慢返回。

[谐端面计算](../scripts/check_harmonic_wall_cost.py)及[输出](../scripts/round123_harmonic_wall_cost.json)在 $n=56$、$M=8,16,32$，以六个截止阶独立装配两面平方代价、截面重叠与力行偏差。$M=32,m=16$ 时 $\kappa=0.0633982631$、$d=0.0633668690$，代入 $(2d-\kappa)/d^2$ 与该横模网格的无碰撞电阻相差 $4.94\times10^{-5}$。此项只检验显式谐系数。

[三维原轨道与同浴变分](../scripts/check_bulk_rotation_paths.py)及[输出](../scripts/round123_bulk_rotation_paths.json)另用 $(n,M)=(6,3),(8,3),(8,4)$，各有 96 个独立真实 Gibbs 起点，观察到物理时间 $n$。取邻接级数前两项，$V=S^\circ$。真实路径逐点满足
$$
 \frac{d}{dt}\frac{p^\top VF}{2M}
     =\frac{p^\top V K_0p}{2M}+B(V).
 \tag{2893}
$$
因 $V$ 没有面行列，摩擦和随机积分精确消失。步长从 $1/16$ 减为 $1/32$ 时，终值减积分的均方根误差从 $.00288$–$.00349$ 降到 $.000718$–$.000871$。另在相同原 Gibbs 起点、相同两面噪声下，将力写成 $K_Hq+\lambda\epsilon(q^{\circ3}-3c q)$，$c$ 为各点的静态自洽 Hartree 方差。$\lambda=1$ 是原力，$\lambda=0$ 是参考。令 $(v,w)$ 为零点参数切向，则沿参考路径
$$
 dv=w\,dt,\qquad
 dw=-(K_Hv+\epsilon(q^{\circ3}-3c q))\,dt-P_Fw\,dt,\quad
 (v,w)(0)=0 .                                                       \tag{2894}
$$
$P_F$ 是两面坐标投影。力的首变分观测为 $B(V)(0)\,[\nabla_q B(V)(t)\cdot v(t)+\nabla_p B(V)(t)\cdot w(t)]$。以同一离散更新的导数、步幅 $.1,.05$ 的单侧二阶差分及留出 $.0125$ 检查；细时间步三板上差分均方根误差由 $3.42$–$5.87$ 乘 $10^{-5}$ 降为 $.87$–$1.53$ 乘 $10^{-5}$。带号相关的样本误差与均值相当或更大，不能认定其符号。这是原轨道和同浴参考的有限时间检验，没有用普通轨道测量 $Q$ 半群。三项输出均以相同配置重跑并逐字节核对。

**当前关口。** 由 (2888)、(2891)，现在只需在指定正交传播中，证明任意精度的有限间距内点四次力在逐板零频给出 $C^2/G_\ell-C$。先对同横点最近邻源排除零频电阻无界，再控制其与其余短距点对的有限修正。预定 $A_3$、两面浴、单位面积与极限次序均未改变。第六阶段仍开放，未独立复核上游全链，未运行 Lean 或 CI。
