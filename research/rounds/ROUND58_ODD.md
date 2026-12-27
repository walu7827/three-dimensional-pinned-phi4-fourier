# 第五十八轮　把端面响应分成边界通量和体碰撞

目标仍是按原次序证明三维板的真实净热导数和预定厚板系数。

本轮攻[式 (1077)](ROUND57_PAIRED.md)。要知道动量奇力的真实零点返回能在长记录的哪些分量上留下读数。

动作是用任意有限正弦测试读出全部线性面行，用二次输入的多项式修正读出高阶面行。合计检查是否还有平方范数未被读到。

调用 (502)、(542)、(1037) 和端部协方差估计 (411)。须另付正宽度到试探的适配、自由端误差、真实 Gram、完整面范数及厚板缩放。

不对原零点解假设体范数界。先在固定厚度参数上取尺寸极限，再估计厚板误差。有限检查只区分归一、端部修正和投影符号。

代回后，固定厚度参数下的两个面测试都由指定输运解在真实板上的实现给出。厚板首阶只需读一个已知的非线性面方向和奇返回的截面流。它们在真实零点的联合值待证。

## 1. 结果

仍取 $M\asymp n$，$n\epsilon^2\to\ell\in(0,\infty)$，$D=M^2$。在真实同浴 Gibbs 内积下，$K=-nL$，$X=\sqrt n\,\partial_{p_F}$，$\Theta$ 反转动量，$J_F=-\Theta$ 作用于面向量，$J_F X=X\Theta$。$h_i=\eta_i p_i/(2\sqrt D)$，左正右负，$B=X^*h$。$Ku=B$，$G=1/2-\langle B,u\rangle$ 是[式 (830)](ROUND50_RESONANT_ACTIONS.md) 的真实稳态导数。以下 $p$ 单独作标量时指[式 (1037)](ROUND56_CROSS.md) 的试探，矩阵式中的动量列改写为 $\mathbf p$。

记 $A=A_3$，$v=\partial_{k_1}\Omega$，$w_b=|v|(1-R)/(1+R)$，$R$ 为原浴反射率。设 $H=E+O$ 是[式 (257)](ROUND27_KINETIC_DC.md) 在零宽度的解，$E,O$ 为法向偶、奇部分。$x\in[0,\ell]$，波数用归一 Haar。记 $\vartheta$ 为波数法向反射，$E_L$ 为左端迹。置
$$
 d_\ell=1/2-E_L,\qquad G_\ell=G_\ell^{\rm kin}(0+),\qquad
 \psi=A_-^{-1}v,\qquad \kappa=\langle v,\psi\rangle=K_{3,11}.
 \tag{1080}
$$
下面构造两种实际面向量。$\mathcal B_n(d)$ 对面变量作线性读取，$\mathcal Z_n(H')$ 是 (1037) 对指定二次输入所作的四次及以上修正的面梯度，正交于全部线性行。固定 $\ell$ 时，它们的平方范数分别趋于
$$
       2\int w_b d^2\,dk,\qquad
       \int_0^\ell\langle H'(x),A H'(x)\rangle\,dx .
 \tag{1081}
$$
设 $f=h-Xp$，$b=Xp-J_F v_0$，其中 $v_0$ 见 (1011)。在真实端面二范数下有
$$
 \boxed{\begin{aligned}
 f&=\mathcal B_n(d_\ell)-\mathcal Z_n(\vartheta H)+o(1),\\
 b&=\mathcal B_n(E_L)+\mathcal Z_n(\vartheta H)+o(1).
 \end{aligned}}
 \tag{1082}
$$
故这也是 (1076) 后所列两种**原长记录**的强逼近，那里时间取 $\delta^{-1}$ 个穿板单位。特别包括对任何随板变化的单位面向量的读数。(1082) 不断言 $h-Xu$ 与 $f$ 相近。

记 $Z_n=\mathcal Z_n(\psi)$，输入在空间上常值，$\|Z_n\|^2\to\ell\kappa$。则
$$
 \boxed{\displaystyle
 \lim_n\|f-Z_n/\ell\|^2
       =\frac{\kappa}{\ell}-G_\ell
       \le \frac{2B_*}{\ell^2},\qquad
 B_*=\int(v\psi)^2/w_b\,dk .}
 \tag{1083}
$$
右侧常数不随 $\ell$ 变。因而在厚板极限，$f$ 的首阶平方量全部集中在给定的一个高阶面方向上。整个线性槽，包括伸入任意深度、随尺寸漂移的面行，平方量至多为 $O(\ell^{-2})$。只用固定层的弱极限不能得此结论。

对[第 57 轮](ROUND57_PAIRED.md) 的两个真实零点返回 $a_\pm=XK^{-1}(Kp-B)_\pm$，正负指体力的动量奇偶。置
$$
 \mathcal L_n=\ell\langle h,a_-\rangle+
                     \langle Z_n,a_++a_-\rangle .
 \tag{1084}
$$
第一项可以只读原截面流。第 6 节给出
$$
 \limsup_n
 \frac{|\ell(G-G_\ell)-\mathcal L_n|}{1+\ell G}
                      \le C/\sqrt\ell\qquad(\ell\ge1).
 \tag{1085}
$$
所以即使没有预先证明 $G=O(1/\ell)$，也能在厚板首阶比较中消去上述其余分量。固定 $\ell$ 的识别仍要保留 (1082) 两种读数，不能用 (1085) 中的厚板误差替代。下文同时给出这两层所缺的估计。

## 2. 二次修正的面内积和试探的体读数

### 2.1 一个在整个二次空间有界的映射

所有多项式仍取真实正交阶和原空间对称性。记 $P_2$ 为二次投影。用[式 (542)](ROUND42_SLOW_RESPONSE.md) 的记号，令
$$
 K_2=P_2 K|_{P_2},\qquad K_e=K_2+n\epsilon^2 D_n^\natural .
$$
(1036)–(1037) 给每个二次 $T$ 一个线性的高阶修正 $q_T$，
$$
 K(T+q_T)=K_e T+r_T,\qquad
 \|q_T\|+\delta^{-1}\|r_T\|\le C_\ell\|T\|,\qquad P_2 q_T=0 .
 \tag{1086}
$$
这里 $\delta\to0$ 同 (1019)。特别 $p=F+q_F$，$F=P_2p$，$K_e F=B-P_2 r_F$，$\|F\|\le C_\ell$。写 $w=Kp-B$，$\|w\|\le C_\ell\delta$。

面 OU 的自伴性及保次给 $\langle XT,Xq_S\rangle=0$。事实上 $Xq_S$ 与**每个**线性面行正交，对该行作 $X^*$ 至多得到二次，常数也无贡献。用强域实能量和 (1086) 再极化，得到对任意两份二次输入
$$
 \langle Xq_T,Xq_S\rangle
   =\frac{n\epsilon^2}{2}
      \left(\langle T,D_n^\natural S\rangle+
            \langle S,D_n^\natural T\rangle\right)
      +O_\ell(\delta\|T\|\|S\|).
 \tag{1087}
$$
特别 $T\mapsto Xq_T$ 一致有界。即使 $\|KT\|$ 很大，也由 $K_2$ 的对称部分精确扣去 $\|XT\|^2$。

### 2.2 读出 $F$ 时正宽度可以撤去

用[式 (502)](ROUND41_CROSSING_TAIL.md) 的帧量化，置
$$
 T_n(g)=\frac{\mathcal Q_n(g(\ell\,\cdot,k))}{\sqrt{(n+1)D}},
 \qquad \mathcal Z_n(g)=Xq_{T_n(g)} .
 \tag{1088}
$$
采用实、镜像奇、横向各轴反射偶的体符号。若需居中即取居中代表。由[第 12 轮第 5 节的帧构造](ROUND12_TRUE_QUADRATIC.md)及 (173)，该映射到二次量对 $dx\,dk/\ell$ 的二范数一致有界，内积趋于该归一的体内积。反演相当于 $\vartheta$，对固定符号至少在二范数误差趋零的意义成立，先对光滑符号由两支极化验证，再稠密延拓。

下面证明
$$
 \langle F,T_n(g)\rangle
       \ \longrightarrow\ \ell^{-1}\int_0^\ell
                 \langle \vartheta H(x),g(x)\rangle\,dx .
 \tag{1089}
$$
注意试探为正向生成元约定。设 $u_s=(K+s)^{-1}B$。由 (1052)，$\|u_s\|\le C_\ell(1+\delta/s)$。给任意单位二次 $T$，取
$S=K_e^{-1}\Theta T$，由 (556) 范数有界。则
$K^*\Theta(S+q_S)=T+\Theta r_S$。配对 $p-u_s$，使用 $K(p-u_s)=w+s u_s$ 即得
$$
 \|P_2(p-u_s)\|\le C_\ell(\delta+s+\delta^2/s),\qquad 0<s\le1 .
 \tag{1090}
$$
这只对二次读取用。未要求高阶解在零点附近有界。

固定 $s>0$。将 $\langle u_s,T_n(g)\rangle$ 按穿板时间作 Laplace 积分。移半群到测试端产生 $\Theta$，因 $\Theta B=B$，正好使用 (502) 第二行的反演测试。归一因子为 $\sqrt{n/(n+1)}$，来自 $B=\sqrt{n/D}\,\sigma$ 和微观时间积分换元。对时间原函数分部后，权为 $s e^{-sr}$，可由 (742) 的 $O(\sqrt r)$ 界支配。于是极限右槽为 (257) 的 $\vartheta H_{s/\ell}$，这是按 (259) 附近的射线公式将零初值非齐次解作指数平均所得。具体地，时间原函数的归一读数由 (742) 及帧界在极限中也有 $C\sqrt r$ 的体二范数界，故指数平均在正半轴实解析。大参数时对射线 Duhamel 式作 Laplace 变换即得该式。等式另一边亦实解析，由 (256) 的有界形式局部解析依赖参数、齐次强制性和局部 Neumann 展开即得。因此等式延至全部正参数。由 (256) 的强制性，$H_{s/\ell}\to H$ 于体二范数。结合 (1090)，先取板极限再令 $s\downarrow0$ 得 (1089)。

### 2.3 短时返回与任一固定符号配对

还需要把 (1089) 用于 $D_n^\natural$ 及其伴随所给的测试。下列两式对 $\mathcal D=D_n^\natural,(D_n^\natural)^*$ 都成立，
$$
 \begin{aligned}
 \langle F,\mathcal D T_n(g)\rangle
       &\to \ell^{-1}\int_0^\ell\langle\vartheta H,A g\rangle\,dx,\\
 \langle T_n(l),\mathcal D T_n(g)\rangle
       &\to \ell^{-1}\int_0^\ell\langle l,A g\rangle\,dx .
 \end{aligned}                                                     \tag{1091}
$$
这里解释为何 (510) 的计算可以这样用，尤其没有把指定时间测试的弱结论直接升级。

* 在 Hartree 能量坐标中，$F$ 满足 (550)。事实上
$\|P_2 K F\|/n=O_\ell(n^{-1/2})$，由 (1086)、(542) 和 $\|B\|=O(\sqrt n)$。二次块换成无量纲的谐系数作用差 $O(\epsilon)$，可用 (557) 前的真协方差逆坐标表示。具体地对二次测试分部，保守配对只用 $\mu[q_i U'_j]=\delta_{ij}$、独立动量及位置协方差。对应 Gaussian 刚度取 $(\mu qq^T)^{-1}$ 时这些配对相同，真实 Gram 与单位阵差 $O(\epsilon)$，两种刚度和能量变换的算子差也是 $O(\epsilon)$。于是可用 (550)–(552)。特别任一固定宽度面带内任一腿的系数范数趋零，换裸周期后同号极化范数趋零。
* 对固定光滑体符号，$T_n(g)$ 在归一 Hessian 范数下可由有限平移、系数为宏观位置光滑函数的体矩阵逼近，见 (502) 使用的帧证明。换到裸能量坐标时先将有谱隙的刚度幂作固定距离逼近，再去掉固定面带，误差可任意小。该矩阵也满足 (550)。裸周期极化对角与异号两腿是同一部分，因为写成双线性系数时第二个因子取共轭。
* 在 $D_n$ 的定义中先只积到固定 $T_0$。由 (543) 余项在算子范数中的上极限至多 $C T_0^{-1/6}$，伴随亦然。此处按 (173) 可将 $D_n^\natural$ 的真实伴随换成系数伴随，范数误差 $O(\epsilon)$。固定时段用 (508)–(510) 的局部运算，输出仍可由有限平移逼近。确实两次升降均在同点读三腿，单腿传播可在固定时段一致按固定距离逼近，所有腿相距有界。故宏观系数在运算中可冻结，改面的误差在归一 Hessian 范数趋零。同样适用于伴随，四腿传播改用其转置。未调用长时间周期板色散。
* 输出中非对角极化只与测试的同号部分配对，已趋零。对角输出在每一冻结位置是 (509) 的双顶点乘子，伴随交换两顶点。按 (510) 和 (555) 后的零总波数计算，撤去 $T_0$ 时两者都给 $A$，按波数二范数的算子范数收敛。乘法项用 (208)，交叉核用 (252) 的可积时间界。固定时段的对角输出可重新用同一帧量化，因为连续符号由有限平移逼近，归一内积一致。于是与 $F$ 配对时可用 (1089)，与另一固定符号配对用帧内积。最后由一致界延拓到固定平方可积输入。

这证明 (1091)。合并 (1087) 即得 (1081) 的第二式，且
$$
 \langle Xq_F,\mathcal Z_n(g)\rangle
       \to\int_0^\ell\langle\vartheta H,A g\rangle\,dx .
 \tag{1092}
$$
没有假设 $F$ 本身强收敛。

## 3. 读全线性面行

### 3.1 由正弦测试定义面向量

写 $\theta=k_1$，$a=7-2\cos k_2-2\cos k_3$。对任意有限序列 $\beta_j$（$j\ge1$），各项为横向两个余弦的实多项式，令
$$
 l_\beta=\Omega\sum_{j\ge1}\beta_j\sin(j\theta),\qquad
 d_\beta=v l_\beta/w_b .
 \tag{1093}
$$
零速度集上取值不影响任何式子。用 (1008) 的严格下三角卷积和反对称补齐得到 $S$，令
$$
 \begin{aligned}
 W^0&=\mathbf p^T S K_0 q/(2\sqrt{nD}),\qquad d_q=-XW^0,\\
 d_p&=\frac{\eta}{2\sqrt D}(d^*\beta)^T\mathbf p,\qquad
 D_\beta=d_p+d_q,\qquad
 \mathcal B_n(d_\beta)=J_F D_\beta .
 \end{aligned}                                                     \tag{1094}
$$
$K_0$ 为裸自由端刚度。$d$ 在 $d^*$ 中指从各自端向内的差分 $(dA)_j=A_{j-1}-A_j$。$D_\beta$ 为面向量，区别于面积 $D$ 和二次算子 $D_n$。由[式 (1011) 后的行范数计算](ROUND55_UPPER.md)，对任意这样的固定测试，
$$
 \begin{aligned}
 \lim_n\|D_\beta\|^2
  &=\tfrac12\int_{\perp}\langle\beta,L_c\beta\rangle
    =2\int v^2 l_\beta^2/w_b\,dk,\\
 \lim_n\langle h,D_\beta\rangle
  &=\tfrac12\int_{\perp}\beta_1=\int v l_\beta\,dk .
 \end{aligned}                                                     \tag{1095}
$$
这里 $L_c$ 的正弦乘子是 $a+2-4\cos\theta$，而 $w_b/v^2=2\Omega^2/(a+2-4\cos\theta)$。两端的因子已包括在内。

$d_\beta$ 在所用各轴偶的 $L^2(w_b dk)$ 中稠密。等价地对 $(w_b/v)d$ 作奇函数的正弦逼近，因 $v^2/w_b$ 有正上下界且 $\Omega$ 也如此。为固定 $\mathcal B_n$ 的实际实现，可对 $(w_b/v)d/\Omega$ 按每轴 Fourier 次数至 $\lfloor\sqrt n\rfloor$ 正交截取，再用 (1093)–(1094)。充分大板上两面的行支撑分开，横向平方求和无混叠，$K_0(0,\beta)$ 与 $d^*\beta$ 一致有界于序列范数，真实线性行范数的协方差替换误差为 $O(\epsilon)$ 乘相应平方范数。故由稠密性得到 (1081) 第一式及其极化。这里说的两个映射均针对给定的固定函数，不要求逐板在无限维上等距。

### 3.2 自由端修正不能在乘 $n$ 之前直接丢掉

令 $C_q=(\mu qq^T)^{-1}$，把 $W^0$ 的 $K_0$ 换成 $C_q$ 得 $W$。对固定 $\beta$，
$$
 \|W-T_n(l_\beta)\|=o(1),\qquad \|XW+d_q\|=O_\beta(\epsilon).
 \tag{1096}
$$
第二项只读面行，用 $\|C_q-K_0\|=O(\epsilon)$。第一项先换回 $K_0$，再在**没有乘生成元**处用体符号。在能量坐标中动量到位置的双线性项由动量行 $-i\Omega\sum_j\beta_j\sin(j\theta)$ 给出，这是下三角正号和 $1/2$ 共同产生的。与极化 $(1,-is)/\sqrt2$ 配对给 $s l_\beta$，另一极化的交叉为零。有限平移和刚度幂逼近、(173) 与帧归一化给第一项，$\sqrt{(n+1)/n}\to1$。

关键是
$$
             \langle W,K_2 F\rangle
                  =\langle J_F D_\beta,XF\rangle+o(1).
 \tag{1097}
$$
先算 $K_2^* W$ 的保守项。$P_2$ 下势力项
$U'^T S C_q q$ 为零。其均值由迹为零得到。对位置二次分部，导数打在 $S C_q q$ 上仍只给零迹，打在测试上给 $S C_q\mu[qq^T]=S$ 与对称 Hessian 的收缩。含动量测试由独立性同样消失。因此投影后保守项精确为
$\sqrt n\,\mathbf p^T S C_q\mathbf p/(2\sqrt D)$。
其中 $K_0$ 部分等于 $X^*d_p$，由 (1009) 的自由端交换子。耗散项与 $F$ 配对给 $-\langle d_q,XF\rangle+o(1)$，因为 $\|XF\|\le\|Xp\|$。合起来符号为 $d_p-d_q=J_F D_\beta$。

尚余的对称动量矩阵为 $[S,C_q-K_0]/2$。按[式 (410)–(411)](ROUND37_GIBBS_RETURN.md)，每个横模 $C_q-K_0$ 为法向无限卷积限制加端部误差，两者都有因子 $\epsilon$，核分别按层差及到同一端的距离和指数衰减。$S$ 自身是固定范围卷积限制。两无限卷积对易，限制后越界再返回的项和端部误差仍有相同类型的端部界。因此恢复 $\sqrt{n/D}$ 后，该矩阵的 Hilbert–Schmidt 范数至多 $C_\beta\sqrt n\,\epsilon=O_{\ell,\beta}(1)$，去掉两端固定 $m$ 层的贡献后至多再乘 $C e^{-c m}$。与 $F$ 配对只读动量二次系数，由独立 Gaussian 动量，这也是普通能量坐标中的动量块。在固定面带上其范数趋零，见第 2.3 节。先取板极限，再增 $m$，就付清该项。这一步若只用 $\|C_q-K_0\|=O(\epsilon)$ 而忽略交换子的位置，费用不够。至此得 (1097)。

### 3.3 识别长记录的每个边界测试

将 $K_e F=B-P_2 r_F$ 与 $W$ 配对。$\langle W,B\rangle=0$，由 (1091)、(1096)–(1097) 和 $l_\beta$ 为奇，
$$
 \lim_n\langle \mathcal B_n(d_\beta),Xp\rangle
    =\int_0^\ell\langle l_\beta,A H\rangle dx
    =- \int v l_\beta (H_R-H_L)\,dk
    =2\int v l_\beta E_L\,dk .
 \tag{1098}
$$
中间由 (257) 分部，两端迹用 $|v|dk$，末步用镜像奇及 $v l_\beta$ 偶。高阶面行和这里的测试正交。与 (1095) 相减，再稠密延拓，得到
$$
       \langle f,\mathcal B_n(d)\rangle
                     \longrightarrow 2\int w_b d_\ell d\,dk .
 \tag{1099}
$$
这里 $\langle h,J_F D_\beta\rangle=\langle h,D_\beta\rangle$。若把 (1097) 的位置行符号弄反，(1099) 的测试方向就会变。

## 4. 合计平方量后没有未读到的面余项

由 (1092)，$\langle f,\mathcal Z_n(g)\rangle\to-\int_0^\ell\langle\vartheta H,A g\rangle dx$。结合 (1099)，把 $f$ 减去 (1082) 第一行的右端主项。两个构造正交，(1081) 已给出平方范数。又 $\|f\|^2\to G_\ell$，故余项的平方范数趋于
$$
 G_\ell-2\int w_b d_\ell^2\,dk
             -\int_0^\ell\langle H,A H\rangle dx=0 .
 \tag{1100}
$$
等号是 (256)、(259) 的零宽度极小值。具体地 $\vartheta$ 与 $A$ 对易，$O=-A_-^{-1}v\partial_x E$，故 $\langle O,A O\rangle$ 恰是导数项。两端由于镜像给相同费用。由此得到**强**结论，排除了未被固定测试看见的面集中，也给出
$$
 \begin{aligned}
 \lim_n\|h-XF\|^2 &=2\int w_b d_\ell^2\,dk,\\
 \lim_n\|Xq_F\|^2 &=\int_0^\ell\langle H,A H\rangle dx .
 \end{aligned}                                                     \tag{1101}
$$
第二行还识别了实际近似在二次以上支付的全部面耗散。

当 $d=1/2$ 时，(1093) 对应的无限序列恰为 $L_c^{-1}e_1$。确实其正弦和为 $\sin\theta/(a+2-4\cos\theta)$。由 (1011) 及 (1095) 中的行范数界，级数截断和这里的 Fourier 截断都可先与同一个固定有限序列比较，误差按系数二范数支付。因此
$$
                 h-J_F v_0=\mathcal B_n(1/2)+o(1).
 \tag{1102}
$$
由 $b=h-J_F v_0-f$ 即得 (1082) 第二行。

**厚板中只剩的一个面方向。** 由 (257) 及 $A1=0$，$\int vH\,dk$ 在空间上常值，按左面条件及 (258) 等于 $G_\ell$。故 (1092) 给
$$
 \lim_n\langle f,Z_n\rangle
      =-\int_0^\ell\langle \vartheta H,v\rangle dx=\ell G_\ell .
 \tag{1103}
$$
用 (1081) 和 $\|f\|^2\to G_\ell$ 展开距离平方即得 (1083)，末端估计由 (261)。这里同时有一个有用的精确分配式，
$$
 2\int w_b d_\ell^2\,dk+
 \int_0^\ell
   \langle\vartheta H+\psi/\ell,A(\vartheta H+\psi/\ell)\rangle dx
       =\kappa/\ell-G_\ell .
 \tag{1104}
$$
两项均非负。特别若先取 $n$ 极限再令 $\ell$ 大，$f/\sqrt{G_\ell}$ 到 $Z_n/\sqrt{\ell\kappa}$ 的距离为 $O(\ell^{-1/2})$。这一说法包含原长记录的同一归一化，因对每个固定 $\ell$ 的读数误差先消失。对真实零点不能直接作这种替换。

## 5. 代入原动量奇返回，仍按每板先取直流

为明确 (1082) 究竟压缩了哪些读数，先把 (1077) 的列写成原面条件的投影。取[式 (333)](ROUND33_SIGNED_TAIL.md) 的零宽度两个符号空间在面向量槽的闭包，再分别作用 $J_F$。记所得负号空间的正交投影为 $P$。这里的 $P$ 随板变化。两闭包正交且和为整个所用面空间，因为对每个多项式面向量 $v'$，$X^*v'$ 是居中多项式，(309) 使 $Kz=X^*v'$ 可解，(333) 分解其面向量，而多项式稠密。稠密性也可由 Gibbs 指数矩和 Fourier 唯一性直接得到。所有操作可限制到原对称空间。

若 $r$ 为有确定动量奇偶 $\sigma$ 的居中多项式，则 $XK^{-1}r$ 属对应的旋转后闭包。对相反号的可用对 $(z,v')$，有 $K^*z=-\sigma X^*J_F v'$，故与 $J_F v'$ 的面配对为 $-\sigma\langle r,z\rangle=0$。此处可按 (332) 用分布配对。具体地，先在紧支光滑标量上分部，再用 (244) 后的图核逼近 $K^{-1}r$，图收敛由能量蕴含面梯度收敛。对 $(u,h)$ 作 (333) 的负号分解，旋转后得 $Ph=h-Xu$，故 $PXu=0$。于是
$$
 \begin{aligned}
 G&=\|Ph\|^2,\qquad a_- = P Xp=P b,\qquad
                  a_+=-(I-P)f,\\
 x&=\|(I-P)f\|^2,\qquad y=\|Pb\|^2,\qquad
                  t=-\langle f,Pb\rangle+O_\ell(\delta).
 \end{aligned}                                                     \tag{1105}
$$
这里 $x,y,t$ 恢复 (1066) 的标量含义。用到了 $J_F v_0$ 在正号闭包及 $Xp-Xu=a_++a_-$。因此 (1082) 是对这两列本身在**整个端面二范数**下的约化，即令
$$
 F_\ell^n=\mathcal B_n(d_\ell)-\mathcal Z_n(\vartheta H),\qquad
 B_\ell^n=\mathcal B_n(E_L)+\mathcal Z_n(\vartheta H)
$$
就有
$$
 \|a_- -P B_\ell^n\|+\|a_++(I-P)F_\ell^n\|\to0 .
 \tag{1106}
$$
即使 $P$ 读极高阶，也没有乘其维数或某个零点逆范数的误差。两个向量的高阶部分来自同一个指定体符号，符号相反。这些输入可先用有限符号逼近，取板极限后再提高精度，(1081) 给出逼近所用的准确权。

用 (1077) 两次读 $t$，得到对原差的一种线性读法，
$$
 \begin{aligned}
 G-g
 &=\langle h,a_-\rangle+\langle f,a_++a_-\rangle+O_\ell(\delta),\\
 G-G_\ell
 &=\langle h,a_-\rangle+
      \langle F_\ell^n,a_++a_-\rangle+o(1).
 \end{aligned}                                                     \tag{1107}
$$
也可直接核对，$\langle f,a_+\rangle=-x$ 且 $\langle f,a_-\rangle=-t+O_\ell(\delta)$，$\langle h,a_-\rangle=y-t+O_\ell(\delta)$。更精确地，第一行的余项是 $+\langle p,w\rangle$，由 (1059) 分别在两个输入上展开即得。在第二行若需仅用静态回代，$a_\pm$ 可以由 (1071) 分别作用到 $(Kp-B)_\pm$ 后取 $X$，(1072) 控制准确实矩误差。这里没有把未计算的 $P$ 当成已知宏观投影。

**第一项只读截面热流。** 对给定板取任意负号可用对 $(z_j,v_j)$ 使 $J_Fv_j\to a_-$。则按[式 (934)](ROUND53_TRANSMISSION.md) 的约定，对任意内部切口 $s$，
$$
 \langle h,a_-\rangle
       =-\sqrt{n/D}\ \lim_j\langle I_s,z_j\rangle .
 \tag{1108}
$$
无须标量列本身收敛。为核对分布域，令
$g_j=Xz_j-v_j$，则 $\sqrt n\,\mathcal A z_j=\partial_{p_F}^*g_j$。用左侧总能量及全板能量分部，与 (934) 同样得到
$\sqrt n\langle I_s,z_j\rangle=\langle\mathbf p_L,g_{j,L}\rangle=-\langle\mathbf p_R,g_{j,R}\rangle$。能量可先乘总能量截断，因 Hamilton 场保持总能量且 Gibbs 有全部矩，新增面导数项由 Cauchy 消失。$Xz_j$ 对动量为偶，故与 $h$ 正交，得所列负号和面积因子。此式只用于指出真实读数的物理内容。计算左端可直接用前述有限版本。

## 6. 厚板消去的误差可以吸收

将 (1083) 用在 (1107)。固定 $\ell$ 时有
$$
 \|a_++a_-\|=\|Xp-Xu\|\le\sqrt G+\sqrt{G_\ell}+o(1).
 \tag{1109}
$$
因为 $\|h-Xu\|^2=G$，$\|h-Xp\|^2\to G_\ell$。所以
$$
 |\ell(G-G_\ell)-\mathcal L_n|
   \le\sqrt{2B_*}\,(\sqrt G+\sqrt{G_\ell})+o_\ell(1).
 \tag{1110}
$$
右端最后一项在各固定 $\ell$ 下趋零。特别，若把 $\sqrt G$ 粗放到常数就不能消去这一项。除以 $1+\ell G$ 后用
$\sqrt G/(1+\ell G)\le1/(2\sqrt\ell)$ 及 (261) 得 (1085)。

具体地，沿规定的尺寸序列，以下两种厚板比较等价，
$$
 \begin{aligned}
 &\lim_{\ell\to\infty}\limsup_n|\ell G-\kappa|=0,\\
 &\lim_{\ell\to\infty}\limsup_n|\mathcal L_n|=0 .
 \end{aligned}                                                      \tag{1111}
$$
若要求对每个比例和序列一致，则对相应聚点一并取上确界。证明反向时，把 (1085) 的 $C\ell^{-1/2}\ell G$ 移回左边，先得 $\ell G$ 的上极限一致有界，再代一次。正向直接用 (262)、(1110)。所以 (1084) 在该尺度确实只保留一个非线性面读数和一个截面读数，且两者允许相消。此比较没有证明固定 $\ell$ 时 $G$ 有唯一极限。原执行次序继续用 (1107) 要求每个固定 $\ell$ 识别。

还可把第 57 轮的三项分开看。若在一组厚板聚点上 $\ell y$ 有界，则由 (1105)、(1083) 和 Cauchy，
$$
 \begin{aligned}
 \ell x&=\|(I-P) Z_n\|^2/\ell+O(\ell^{-1/2})+o_\ell(1),\\
 \ell t&=-\langle Z_n,a_-\rangle+O(\ell^{-1/2})+o_\ell(1).
 \end{aligned}                                                      \tag{1112}
$$
第一式无需 $\ell y$ 有界，第二式用到了它。这里沿取所述聚点的子列读误差。特别，正号损失的首项只能来自该非线性方向的正号投影。即使线性面行与某个零点方向相关，也不会对这个损失的首项另付费用。对奇返回的截面流则仍须保留 (1108)，那里不能删去线性面行。

### 6.1 对真实零点返回也能删去一段次数

令 $Q_j$ 在面空间逐分量投影到普通次数至 $j-1$，$j\ge2$ 偶。对固定 $\ell$ 有 $C_\ell,c_\ell>0$ 使
$$
 \limsup_n\|(I-Q_j)\mathcal Z_n(\vartheta H)\|
                 \le C_\ell e^{-c_\ell j}.
 \tag{1113}
$$
为免把 (1037) 的标量次数权直接当成面梯度权，另取[式 (711)](ROUND47_GRADE_FLUX.md) 中的旧试探 $\tilde p$。两试探标量范数有界，$K(p-\tilde p)$ 的二范数趋零，故 $\|X(p-\tilde p)\|\to0$。旧试探按 (723) 有所需的面尾界，因为 $X$ 将至 $j$ 次标量送到至 $j-1$ 次面行。结合 (1082) 并去掉线性行即得 (1113)。这里先取尺寸上极限，未对随尺寸增长的阶数声称同样的指数速度。

特别，在 (1107) 的两项和中可将 $a_\pm$ **同时**换成 $Q_j a_\pm$，绝对误差的尺寸上极限至多 $C_\ell e^{-c_\ell j}$，由 (1109) 即得。对 (1077) 四个格也成立。因而即使真实返回把端面范数送至无穷阶，那一段对 $x,y,t$ 的这些线性读法都可以忽略。求低阶返回时仍要保留所有更高阶往返。

厚板时，从 (1082)、(1083)、(1113) 得
$$
 \limsup_n \|(I-Q_j)Z_n\|/\sqrt\ell
        \le \sqrt{2B_*/\ell}+\sqrt\ell\, C_\ell e^{-c_\ell j}.
 \tag{1114}
$$
在 (1084) 第二项中删去两列 $j$ 以上的面行，除以 $1+\ell G$ 后由 (1109) 至多付 (1114) 右端的固定常数倍。故可按每个固定 $\ell$ 先选充分大的有限 $j$ 再取尺寸极限，使第二项费用至多 $1/\sqrt\ell$，仍按 (1085) 吸收。未得到与厚度参数无关的截止。

## 7. 有限核对和剩余问题

[脚本](../scripts/check_odd.py)与[记录](../scripts/round58_odd.json)分三组，分别检验自由端修正、负号投影和两种范数的归一。均为浮点检查，没有区间包围。本轮与第 57 轮脚本在同一环境复跑均与各自记录逐字节一致，其他 NumPy 环境末位可能变化。

* 对单横点真实 Gibbs 小板直接积分 $U'^T S C_q q$ 与常数及所有居中位置二次式的配对。取七层 $\epsilon=0.2$、九层 $\epsilon=0.12$，正弦系数为 $(0.41,-0.19,0.08)$，用 96、128 点求积。若直接用裸刚度替代 $C_q$ 试图得到投影严格为零，最大遗漏分别约为 0.0292、0.0205。使用真实协方差逆后，最大残差低于 $8\,10^{-16}$。另核对自由端的面行符号。这个失败对照说明需要为替换误差给出论证。
* 对两层至八次、三层至六次，按上述两种 $\epsilon$ 分别取值，两档求积，检查 (1105) 的两个向量和 (1107) 第一行的代数。模型以有限方阵作参考，用耗散矩阵正平方根作面因子，此时面反演由 $\Theta$ 实现。用二次压缩作试探，故 $\langle w_\pm,\Theta p\rangle=0$，该例中第一行无余项。最大检查误差低于 $2.4\,10^{-13}$。
* 为了单独检验 (1098)、(1100)、(1104) 的两端因子和厚度尺度，用一个可直接解的离散速度辅助方程。取正角中点网格，六点 $a=5$，另留九点 $a=8$。保留 (255) 的权。偶碰撞块取到 $\{1,\Omega^{-1}\}$ 正交补的投影，奇块取正定对角加秩一，具体系数见脚本。每个 $\ell=1,8,32,128$ 用常系数方程的双曲函数解，两个零根单独用线性函数。空间求积取 160、224 点。共 16 组，功、流和边界测试的最大误差低于 $3.6\,10^{-15}$。第一组网格上，$\ell$ 从 8 到 128 时，端面费用从 $9.32\,10^{-4}$ 降至 $4.53\,10^{-6}$，体费用从 $7.60\,10^{-3}$ 降至 $5.89\,10^{-4}$。这里换过碰撞矩阵，数值只核对代数和尺度，不能验证原 $A_3$ 的微观推导。

~~~sh
set -eo pipefail
export OPENBLAS_NUM_THREADS=1
python3 -B check_odd.py | cmp - round58_odd.json
python3 -B check_paired.py | cmp - round57_paired.json
~~~

**正确性范围。** (1082) 是关于原长记录及其多项式试探的纸面结果。实际使用同浴 Gibbs 和原生成元，未作全体积密度转移。由投影收缩，(1106)–(1114) 可在每板先取的真实零点比较中使用，误差不含未知原解体范数。有限记录本身不能测得 (1108) 的零点投影，本轮未新增微观轨道模拟。未独立审稿，未运行 Lean 或 CI。

**主线变化。** (1100) 在长记录的全部端面耗散中排除了未读到的平方量。对原零点问题，(1106) 把两列所需的输入都换成指定的边界和体符号，(1113) 消去了它们与真实返回在极高面次数上的交叉。对厚板首阶又可由 (1110) 消去单个 $Z_n$ 方向以外的第二项费用。未知的是原零点投影 $P$ 如何作用在这两类指定输入上。尚未证明 (1107) 的两个读数相加趋零，也未证明较弱的 (1111) 第二行。

下一步直接估计 $\mathcal B_n(d)$ 与 $\mathcal Z_n(g)$ 之间经原负号面条件返回的混合内积。先用 (1094) 的反对称二次式及其真实非谐力，追踪该面条件下哪些项可像 (1097) 一样付清，哪些因零点标量可能很大而必须保留。尤其要比较 $d=1/2$、$g=\psi$ 时的带号返回和 (1108) 的截面项。不能把长记录上的两类输入正交直接移到投影以后。
