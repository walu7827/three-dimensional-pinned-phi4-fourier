# R143　同一截面的晚时热差需要多少非二次的体内信息

沿用 [R142](ROUND142_CROSS_FACE_MEMORY.md) 的原三维板、真实 Gibbs、两面单位 Langevin 浴和 $D=M^2,\ N=n+1,\ M\asymp n,\ n\epsilon^2\to\ell>0$。以下比较的 $G_n$ 始终是逐板先取的真实直流。[$T_{\rm dc}$ 以后的总热误差已有界](ROUND94_RETURN.md)，本轮处理它以前剩下的带号变化。

## 1. 一段实际热流和逐板直流的差

物理时钟写 $T=-L_{\rm mic}$，$b=(|p_L|^2-|p_R|^2)/(2M)=\partial^*h$，$h=(p_L,-p_R)/(2M)$，$\|h\|^2=1/2$。$P_s=e^{-sT}$。对独立于整条平稳轨道的正读时 $S$，令 $L=\mathbb E S<\infty$。以实际左右浴向内热之差的一半 $Q$ 定义
$$
 q={Q[0,S]\over M\sqrt{2L}},\qquad
 e={\int_0^S b(X_s)\,ds\over\sqrt{2L}},\quad m=q+e,\quad
 V=\mathbb E q^2={\mathbb E[S V_S]\over L}.                       \tag{3132}
$$
$m$ 是正向浴鞅按相同分母的归一，$\mathbb E m^2=1/2$。时间反演并翻动量时 $q$ 奇、$e$ 偶，故两者正交。给定一个内截面 $a$，$q_a=(M\sqrt{2L})^{-1}\int_0^S I_{a,1}\,ds$。按 (3126) 与总能量守恒，$q-q_a$ 是 $\sum_{j\le a}e_{j,1}-H_{\rm tot}/2$ 在两个端点的增量除以 $M\sqrt{2L}$。由强凸方差界
$$
 \sup_{0\le a<n}\|q-q_a\|\le C\sqrt{N/L}.                          \tag{3133}
$$
令 $x=T^{-1}b$ 仅表示已有的固定板居中解。写 $d_x=(x(X_S)-x(X_0))/\sqrt{2L}$。由 [R61 (1191)–(1195)](ROUND61_OVERLAP.md)，或用 $q-d_x$ 和 $e+d_x$ 分别是面行 $h-\partial x,\partial x$ 的正向鞅，逐个确定时长作等距再平均，得到
$$
 \|q-d_x\|^2=G_n,\quad \|e+d_x\|^2=1/2-G_n,\quad
 G_n-V=-\mathbb E[m\,d_x],\qquad \|d_x\|\le\sqrt V+\sqrt{G_n}.    \tag{3134}
$$
第三式由前两式相加消去 $\|d_x\|^2$。原解没有被用作试探。本轮的目的是在 (3134) 里，连同不同时间读数的全部交叉，一起排除确定的一整组状态信息。

## 2. 不按维数付款的状态观测

用真正的空间对称取横移不变、横向逐轴反射不变、法向镜像奇、全体变量变号偶的部分。其余对称分量与 (3134) 中的两个因子正交。$\Pi_j$ 为真实 Gibbs 的正交多项式次数。固定 $d_0\ge4$，取薄层深度 $b_0=\lfloor\sqrt{\log(n+2)}\rfloor$。$Q_{b_0}$ 去掉给定全部位置及深部动量后的条件均值，即保留含至少一个薄层动量 Hermite 指标的项。定义正交直和
$$
 \mathcal S_n=\operatorname{ran}\Pi_2\ \oplus\
       \operatorname{ran}\big[Q_{b_0}\sum_{4\le j\le d_0}\Pi_j\big].
 \qquad A_R={1\over nR}\int_{nR}^{2nR}P_s\,ds.                    \tag{3135}
$$
此处取以上对称部分。$Q_{b_0}$ 与真次数可交换，因动量是与位置独立的标准高斯。对充分大板有
$$
 \|A_R|_{\mathcal S_n}\|+\|A_R^*|_{\mathcal S_n}\|\le
 \eta=C_\ell(R^{-1}+\delta)
       +C_{d_0}L_{d_0,b_0}\big[(nR)^{-1/2}+(nR)^{-1}\big],
 \quad R\ge1,\quad L_{d_0,b_0}=n^{o(1)} .                         \tag{3136}
$$
$\delta=\delta_{99}$ 取 [R99 (2460)](ROUND99_DELAYED_HEAT.md)。对任一真实二次 $f$，按 [R104 (2583)](ROUND104_CONDITIONAL_HEAT.md) 的任意输入试探有 $nT p_f=f+w_f$，$\|p_f\|+\delta^{-1}\|w_f\|\le C_\ell\|f\|$。积分 $P_s T p_f$ 得两端之差，证明二次项；反演给伴随。在薄层部分，用 [R129 (2960)–(2962)](ROUND129_SIXTH_DC_RETURN.md) 对 $y=A_R^*v$ 作有限次数弱导数估计。$\|T^*y\|\le2\|v\|/(nR)$，而 $\|\partial y\|\le\|v\|/\sqrt{2nR}$，由伴随半群的能量耗散及 Jensen 得到。动量 Hermite 指标至少一故该投影范数受上述弱梯度控制；反向同理。两组范数按正交直和合并。这个界取整个空间的算子范数，未对不同截面或横模逐个求和。

## 3. 整个穿板窗内同时读多次状态

取 $k$ 段独立的长度，均匀分布在 $[nR,2nR]$ 且与轨道独立。记确定为零的起点及以后的累加时刻 $S_i$，$S=S_k$，$L=3knR/2$。允许每个时刻选不同的 $f_i\in\mathcal S_n$，所有系数预先固定，不依赖实际抽到的时长。记 $\mathcal U$ 为所有 $\sum_{i=0}^k f_i(X_{S_i})$ 的张成空间。对任意这样的读数，
$$
 (1-2\eta-k\eta^2)\sum_i\|f_i\|^2
 \le\Big\|\sum_i f_i(X_{S_i})\Big\|^2
 \le(1+2\eta+k\eta^2)\sum_i\|f_i\|^2 .                            \tag{3137}
$$
相距 $h$ 段的配对用 $A_R^h$。相邻的至多 $\eta$ 乘两范数，相隔至少两段时从两端分别用 (3136)，中间只用收缩，故至多 $\eta^2$ 乘两范数。对标量 Gram 的非对角行和求界得证。此处随机化保持每段物理过程连续，没有在切口重抽任何状态。

在等温平衡下，正向鞅增量与未来状态的配对由 Gaussian 面动量分部给出。具体地，对确定 $s$，在末时条件下的未归一鞅均值为 $2\int_0^s P_u^*b\,du$；在初态的条件均值为零。若只看 $q$ 或 $e$，对某一读数时刻分开过去与未来两段，对这两侧分别用 $P^*$ 及 $P$ 的同一时间积分，系数至多二。对任何 $s\le2knR$，将 $B_c=\sqrt n\,b$ 和 [R99 (2461)](ROUND99_DELAYED_HEAT.md) 代入 $K=nT$ 的原函数，有
$\|\int_0^s P_u^{(*)} b\,du\|\le C_\ell\sqrt n(1+(s/n)\delta)$。条件于全部段长后平均；平稳性使单个 $X_{S_i}$ 的边缘仍为 Gibbs。由 (3137) 的对偶，当 $2\eta+k\eta^2\le1/2$ 时，
$$
 \|\Pi_{\mathcal U}m\|+\|\Pi_{\mathcal U}e\|+\|\Pi_{\mathcal U}q\|
 \le C_\ell(1+kR\delta)/\sqrt R .                                  \tag{3138}
$$
每个时刻的条件均值范数至多 $C_\ell(1+kR\delta)/\sqrt{kR}$；将 $k+1$ 个范数平方再求和即可。不要求其它端点函数的条件方差小。

特别取 $k=\lfloor\delta^{-1/2}\rfloor$，$R=\delta^{-1/2}$。此时 $\eta=O_\ell(\sqrt\delta)$，$k\eta^2=O_\ell(\sqrt\delta)$，总时长仍在 R99 已识别的窗口内。由 (2463)，$|V-g_p|\le C_\ell\delta$，$g_p\to G_\ell$。直接用于原电导和截面得到
$$
 \begin{split}
 G_n-g_p&=-\mathbb E\big[m(I-\Pi_{\mathcal U})d_x\big]
                    +O_\ell(\delta^{1/4}),\\
 \sup_{a<n}\|\Pi_{\mathcal U}q_a\|&=O_\ell(\delta^{1/4}),\qquad
 \|(I-\Pi_{\mathcal U})d_x\|\ge
       \sqrt2\big(|G_n-g_p|-C_\ell\delta^{1/4}\big)_+ .
 \end{split}                                                       \tag{3139}
$$
在首式用 $\|d_x\|\le\sqrt2$，在下界用 $\|m\|=1/\sqrt2$。这排除原长时差额由整段记录中各时刻的所有二次观测和上述高阶薄层观测的**加和**承担，包括任意多个截面的线性组合。与 [R104 (2582)–(2584)](ROUND104_CONDITIONAL_HEAT.md) 的不同之处是没有维数因子，作用在本次随机穿板记录的准确直流差上。两时刻变量的乘积或依时长选取的读数未由 (3138) 控制。

也有不用 $x$ 的两侧检验。令 $\mathcal A$ 为各 $S_i$ 上任意单态平方可积函数之和的闭包，取居中变量，令 $\Pi'=\Pi_{\mathcal A}-\Pi_{\mathcal U}$。储能增量及 $d_x$ 均在 $\mathcal A$，故由 (3133)–(3134) 及 (3138)，对同一选择的 $k,R$ 有
$$
 \|q_a\|^2-\|\Pi' q_a\|^2-O_\ell(\sqrt\delta)\ \le G_n
 \le V+\|\Pi' e\|^2+O_\ell(\sqrt\delta).                            \tag{3140}
$$
左边直接从 $\|(I-\Pi_{\mathcal A})q_a\|=\|(I-\Pi_{\mathcal A})q\|$ 得到；右边用 $\|e+d_x\|^2\ge\|(I-\Pi_{\mathcal A})e\|^2$。两个剩余预测费用同时很小是充分条件。首式 (3139) 仍允许带号抵消。

## 4. 非零偏差对真正深部稳态导数的定量要求

$E_b$ 记给定距两面都超过 $b=b_0$ 个键的**全部深部位置和动量**后的真实条件期望，与 (3135) 的动量投影不同。令 $x^*=(T^*)^{-1}b_{\rm bath}$，本节 $b_{\rm bath}=(|p_L|^2-|p_R|^2)/(2M)$。真实深部稳态边缘的温差导数相对于等温边缘的密度是 $M E_b x^*$，按 [R50 (865)–(867)](ROUND50_RESONANT_ACTIONS.md) 对每块板读取。R99 给出 $Kp=B_c+w$，$w$ 的真实二次投影为零，$d=\deg_{\max}$ 和 $c>0$ 按 (2460)–(2461)。有
$$
 \begin{split}
 G_n-g_p&={1\over\sqrt n}\sum_{j=4}^{d}
       \langle\Pi_j w,\Pi_j E_b x^*\rangle
       +O_\ell(\delta n^{-1/2+o(1)}),\\
 |G_n-g_p|&\le {C_\ell\delta\over\sqrt n}
     \left(\sum_{j=4}^{d}e^{-cj}\|\Pi_j E_b x^*\|^2\right)^{1/2}
           +O_\ell(\delta n^{-1/2+o(1)}).                          \tag{3141}
 \end{split}
$$
确实，$T(\sqrt n\,p)=b_{\rm bath}+w/\sqrt n$，得准确差为 $\langle x^*,w\rangle/\sqrt n$。用 [R45 (675)–(677)](ROUND45_FACE_RETURN.md) 及 [R112 (2731) 的次数预算](ROUND112_CROSSING_TAIL.md) 对 $w$ 的边层条件涨落作分部。其 $Tj+\partial^*v$ 表示只费 $\exp(C(b+2)\log(b+2)+C(d+2)^6)\|w\|$。它配 $x^*$ 时，$\|T^*x^*\|+\|\partial x^*\|\le C$；$d^6=o(\log n)$，$b\log(b+2)=o(\log n)$，故得到首式误差。然后才对 $E_bx^*$ 取普通 Gibbs 正交次数，不交换空间条件期望与位置次数。$w$ 居中且同时变号偶，最后由其已证加权范数得次式。这里复用了 R45、R112 已有的边层删除。

因而若沿板列 $|G_n-G_\ell|\ge\gamma>0$，则对充分大板，(3141) 中以 $x^*$ 为归一的深部高阶导数加权范数至少为 $c_\ell\gamma\sqrt n/\delta$。少数方向以外的总范数可以很大，必须估计实际带号配对或给出足够的范数界。没有把这一必要条件当作已排除偏差。

## 5. 谐板上整个首末状态能透露多少浴热

在同浴稳定谐板（含横移不变的同浴 Hartree 谐参照）可以允许首末状态的**任意联合函数**。固定时长 $t$，令 $\mathcal B$ 为给定 $X_0,X_t$ 的条件期望，归一 $L=t$。则
$$
 \|\mathcal B m\|^2\le\min(1/2,4N/t).                              \tag{3142}
$$
取平衡能量坐标 $z$，$A+A^*=-2BB^*$，$B$ 为面动量嵌入。底层 Gaussian 空间为初始坐标与 $L^2([0,t];\mathbb R^{2D})$ 中的浴白噪声之和。对确定输入 $(z_0,u)$ 令 $\dot z=Az+\sqrt2 B u$，$C(z_0,u)=B^*z$。能量等式及 $2\sqrt2\langle B^*z,u\rangle\le\|B^*z\|^2+2\|u\|^2$ 给 $\|C\|\le\sqrt2$，与板长、时长无关。记 $J$ 为投到噪声输入，$\eta$ 是两面的正负号。真正的正向鞅 $m=(2M\sqrt t)^{-1}\int(\eta B^*z)\,dW$ 是二阶 Wiener 积分，其对称核 $H=(2M\sqrt t)^{-1}{\rm sym}(C^*\eta J)$。从 Volterra 因果核与独立初态直接用 Itô 等距可核对；有限区间核为 Hilbert–Schmidt。

给定 $X_0,X_t$ 等于给定底层 Gaussian 空间中秩至多 $4ND$ 的线性投影 $P$。故 $\|\mathcal B m\|^2=2\|PHP\|_{\rm HS}^2\le2(4ND)\|H\|^2$，得到 (3142)。对于分段记录，给定各时刻及全体观察状态，Markov 桥逐段分离。每段的两端条件鞅均值在给定其起点时仍为零，故各段在合计中正交。完全相同的估计给总归一的联合预测平方不超过 $4Nk/L$。这控制[两面热的桥方差区间 (1195)](ROUND61_OVERLAP.md) 的整个宽度。真实非线性板中 $X_t$ 不再是这些高斯输入的线性投影；只有 §2–§4 的原板估计在本轮得到证明。

## 6. 穿板时段上，内截面对同浴 Hartree 差的首项

固定板及确定的 $s>0$。另取**谐**自洽方差 $c_i=(K_H^{-1})_{ii}$，$K_H=K_0+3\epsilon\,{\rm diag}(c_i)$。只为提取系数，在原两浴下将力记为 $K_Hq+\lambda\epsilon(q^{\circ3}-3c q)$，各 $\lambda$ 都用其等温 Gibbs 初态。$\lambda=1$ 是原模型。设 $E,F$ 是两组横模的实正交投影，秩为 $r_E,r_F$。从两面沿 $E$ 作相反的半单位温差改变，读原内截面的 $F$ 键流在 $[s,2s]$ 上的平均，温差导数按面积除 $D$，记作 $J_{a,s}^{E,F}(\lambda)$。用 $b_E=(p_L^TEp_L-p_R^TEp_R)/(2M)$，$f=I_{a,F}/M$。则首个力插入准确为
$$
 \left.\partial_{\lambda+}J_{a,s}^{E,F}\right|_0
 ={3\epsilon\over2s}\sum_i\int_0^{2s} x_i^{b_E}(u)
       \int_{\max(0,s-u)}^{2s-u} x_i^f(v)\,dv\,du,\qquad
 x_i^g(v)=\langle q_i^2-c_i,P_v^H g\rangle_H .                     \tag{3143}
$$
固定终时的温差响应为 $\int_0^t\langle b_E,P_r^\lambda f\rangle_{\mu_\lambda}dr$。取右导数时初态分布的导数无贡献：$P_r^H f$ 为二次，对 $b_E$ 作动量积分后只可能留下一个与位置无关的常数。有限时间的 Duhamel 插入及撤除截断使用 [R127 (2938)](ROUND127_SLOW_FACE_RESPONSE.md) 的原力和矩条件。在谐高斯配对中，$q_i^3-3c_iq_i$ 的三条腿两条接到传播后的 $b_E$、一条接到 $\partial_{p_i}P_v^H f$。三种选择给因子三。$x_i^{b_E}$ 的反向读数等于正向，由 $b_E$ 和 $q_i^2$ 动量偶；且 $(x_i^f)'=-2\langle q_i\partial_{p_i}P_v^H f\rangle_H$。先积总迟延再积终时，$x_i^f(0)=0$，即得 (3143)。这是原温差响应相对同浴谐参照的首个系数，未将首个系数外推至 $\lambda=1$。

对任一实际切口，包括随板厚选择的内截面，均有
$$
 \left|\left.\partial_{\lambda+}J_{a,s}^{E,F}\right|_0\right|
       \le C\,{\epsilon N\over s}\,{r_E r_F\over D^2}.             \tag{3144}
$$
证明同时使用两端的能量。$x_i^{b_E}$ 由谐初位移 $K_H^{-1}{\bf e}_i$、零初速在两浴的投影速度平方之差除 $M$ 给出。积分绝对值至多 $C r_E/(MD)$，因为 $E$ 与谐传播对易，均匀横向投影对角元为 $r_E/D$，能量随两浴耗散。对 $x_i^f$ 要控制的是**任意区间上的带号积分**。它等于该初位移在 $F$ 投影后的确定性截面流的两倍除 $M$。截面左侧的能量变化加左浴耗散给该积分的相反数，二者均由这条轨道的初始能量控制，故任意区间的绝对净值至多 $C r_F/(MD)$。对 $ND$ 个物理格点相加得 (3144)，未假定截面流逐时同号。特别地 $s\asymp n$，对全部相同或相反的发射与接收横波数求和，有限重数的共轭轨道只占 $O(D)$ 对，故这部分为 $O(\epsilon/M^2)$。对应的是该一次力插入的外部横模重合，更高阶的内部再碰撞仍须另估。

## 7. 原板与谐参照的检验

[原非线性轨道](../scripts/check_interior_heat_endpoints.py) 与[全部读数](../scripts/round143_interior_heat_endpoints.json) 使用 $(n,M)=(3,2),(5,3)$，每板 3072 条独立平衡轨道，1536 条拟合、1536 条留出。种子及时间网格写在结果中。读时采用九点离散均匀网格，仅有限实验使用。按两步长 $1/16,1/8$ 跑共噪声 BAOAB，真实连续鞅用每个 OU 子步在已知两端动量下的精确条件均值测量：给漂移增加 $\lambda\eta p$、固定噪声，对条件高斯转移求对数导数再除以 $M\sqrt{2L}$ 即得脚本的系数。子步内额外波动未计入，程式未给连续时长的无偏方差。每段另核对内截面键流、两面热和真实储能边差。

两端各取七个观测，含镜像反对称的二次量和薄层动量的四次量。在独立留出集用 $2m\hat m-\hat m^2$ 的均值估计相对预测零的平方损失改善。跨板次数 $R=1$ 至 $8$，小板由 $0.1531\pm0.0142$ 降至 $0.0120\pm0.0059$，大板由 $0.1085\pm0.0113$ 降至 $0.0064\pm0.0059$。误差为给定拟合后留出轨道的一倍标准误。另在四段各约两至四个穿板时长的连续轨道中读五个状态，留出改善为 $0.0829\pm0.0109$ 和 $0.0387\pm0.0080$；有限间隔的中间读数确实能保留信息。它们未检验无限板结论。细步最长窗的截面守恒残差均方根分别为 $0.00183,0.00171$，离散误差未忽略。

[谐转移检查](../scripts/check_harmonic_endpoint_information.py) 及[36 组结果](../scripts/round143_harmonic_endpoint_information.json) 用另一方法计算 (3142) 左端。对漂移加 $\lambda B\eta B^*$，保持初态和扩散固定，条件终态是均值 $F_\lambda z_0$、协方差 $C_\lambda$ 的高斯。对转移密度求导所得 Fisher 信息除以 $2t$（单横模）正是末初状态联合可读的鞅方差。对矩阵指数及 Lyapunov 协方差求导，另与对称参数差分交叉核对。$n=9$、等效刚度 $4$ 的横模，在 $t/n=6,12,24,48$ 得 $0.06655,0.01791,0.00814,0.00400$。36 组差分差最大 $1.54\,10^{-10}$，没有将谐联合预测界移作非线性证据。

[首个插入的独立计算](../scripts/check_section_first_insertion.py) 与[九组带号结果](../scripts/round143_section_first_insertion.json) 一边直接积 (3143) 的两只谐脉冲，一边微分原响应的协方差方程。在 $\lambda=0$ 的响应导数方程中，来自四次力的强迫正比于各站位置方差的温差导数，乘平衡谐协方差；只有这一阶可以这样闭合。两板、三个截面与标签组合的细步最大差为 $8.94\,10^{-9}$。$(n,M)=(3,2)$ 的中央截面上，全标签、$s=n$ 的系数为 $0.00126064$，换成行模发射、零模读出且 $s=2n$ 时为 $-0.00010491$。不同观测的首项可有不同符号。

**主线变化。** 在同一个真正内截面上，已识别的穿板窗和逐板直流之间的差，不能由观察次数随板厚增长的状态记录中全部二次读数及指定高阶薄层读数的加和解释，费用见 (3139)。若仍有固定偏差，真实深部稳态边缘导数在 (3141) 规定的高阶部分必须达到所列尺度。其与 $w$ 的实际带号配对仍未证为小量。未独立复核上游全链，未运行 Lean 或 CI。
