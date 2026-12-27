# 第十三轮　真实二次响应的弱输运方程与净热共用的高阶返回

目标是 (109) 的带号匹配。该式还含未知的真实响应偏差和另一项四、六阶返回。

本轮从原半群推导任意平滑二次测试的弱方程。测试沿实际开板向前传播，经过多次反射后再与碰撞算子接合。

对端面净热也采用同一展开。用预定输运的伴随 Volterra 方程选择测试，使两处误差在同一配对中合并。

使用 (51)、(80)、(83)–(84)、(88)、(102)–(108)。另证一般测试的端面短项消失和完整二次返回的识别。

沿用固定中窗、单位参数和原次序。有限张量测试逼近只在取尺寸上极限之后撤去，不需要对显式高阶返回假设一致算子界。

代回见 (119)。现在中窗只需对给定的碰撞修正测试证明四、六阶返回消失，无须另行假定真实二次响应收敛。

## 1. 同一种微观返回

采用第十二轮的 $\mathcal Q_n(g),h_n,[\, ,\,]$，$T=Bn,\ \xi=\eta/n$。以下 $F$ 是镜像奇的谐 Wick 二次测试，允许依赖 $\eta$。定义
$$
 S_\eta=\int_0^T e^{i\xi v}P_v\sigma\,dv,\quad
 W_F=BF,\quad G_F(u)=P_u^H W_F,\quad
 D_F=\int_0^T e^{i\xi u}B G_F(u)\,du,\quad
 \mathcal R_n(F;\eta)=[(\Pi_4^H+\Pi_6^H)D_F,S_\eta]. \tag{110}
$$
$\Pi_j^H$ 为谐静态 Wick 投影。$S_\eta$ 用真实传播，$\|S_\eta\|_*\le C$ 由 (102)。$\mathcal R_n$ 对 $F$ 线性，没有复共轭。用两类输入
$$
 F_\partial=\int_0^\infty e^{i\xi s}P_s^H\sigma\,ds,\qquad
 F_g=\frac1n\int_0^T e^{i\xi s}P_s^H\mathcal Q_n(g)\,ds .\tag{111}
$$
$g$ 先取有界光滑符号，交换两面为奇，对横向各反射为偶。此空间的闭包记 $\mathscr X$，内积用 $dX\,dk$。以下对 $U_0$、$A_3$ 和 $h_0$ 仍把 $x=\ell X$ 代入。各算子保持此空间，$\vartheta$ 反转法向波数。$h_n$ 只需读取在此空间上的投影。

对 $\psi\in C_c^\infty(0,\ell B)$，取 Schwartz 密度 $\beta_\psi$ 使
$$
 k_\psi(a)=\int_{\ell a}^{\ell B}\psi(b)\,db
          =\int e^{i\eta a}\beta_\psi(\eta)\,d\eta,\qquad a\ge0 .
$$
这里对 $a>B$ 取零。在零附近常数延伸到负轴再作光滑紧截断即可。端面仍用 (88) 的 $k_n,b_n$。

两种输入共用以下精确计算。先从测试 $Q$ 读
$[P_t Q,\sigma]$。将 $P_t Q$ 按 $P_t^H Q$ 作一次 Duhamel，再将剩余中的 $P_u B P_s^H Q$ 按 $P_u^H$ 展开一次。真实详细平衡把最后的真实半群移到 $\sigma$ 上。结果为
$$
 \begin{aligned}
 &\int_0^\infty k(t/n)[(P_t-P_t^H)Q,\sigma]\,dt\\
 &\quad=c_n\int b(\eta)
 \left\{\epsilon\int_0^T e^{i\xi u}[G_F(u),\sigma]\,du
              +\epsilon^2[D_F,S_\eta]\right\}d\eta .\tag{112}
 \end{aligned}
$$
对 $(Q,k)=(\sigma,k_n)$ 取 $F=F_\partial,b=b_n,c_n=1$。对 $(Q,k)=(\mathcal Q_n(g),k_\psi)$ 取 $F=F_g,b=\beta_\psi,c_n=n$。所有展开时间非负，故可分别截到 $T$ 或在定义 $F_\partial$ 时延至无穷，合成时间超过 $T$ 的部分在 Fourier 积分后自动为零。每板谐稳定和真实平衡矩保证交换合法。

端面情形左边乘 $N$ 恰为 $L_{\rm mid}$，因 $\sigma$ 对二次式只读动量二阶导数，初态用真实或谐 Gibbs 相同。一般测试情形真实项是 $\int\psi(b)(g,h_n(b))_X\,db$，谐项同理只读动量二阶导数，故可在谐态下使用详细平衡。

## 2. 平滑测试的反射与谐源

记 $V_0(w)=U_0(w)^*$，它沿正向镜面射线读终点，乘此前每次反射的能量权重。$F_g$ 在能量坐标中有一致有界的矩阵，按 (51) 归一化 HS 意义的正支符号是
$$
 f_g(\eta)=\int_0^B e^{i\eta a}V_0(\ell a)g\,da .\tag{113}
$$
负支由 $k\mapsto-k$ 给出。说明这里需要的强矩阵结论。固定 $a$，先将 $\mathcal Q_n(g)$ 的矩阵换成光滑有限平移近似，按 (106) 前的论证其误差经 $S(na)$ 两侧作用后仍小。对起点帧波包，$S(na)$ 由 (47)–(49) 送到终点极化包乘相位和反射振幅。对角符号在此包上读终点标量，再由 $S(na)^*$ 送回，(49) 给 $R^j$ 乘起点包，误差在向量范数趋零。撞墙和掠射例外为零测。与逼近终点读数的固定三角多项式作差，帧积分给归一化 HS 逼近，如 (51)。也可直接对起点包先积分 $a$，用收缩支配，再作同一帧比较，即得 (113)。

端面 $F_\partial$ 的正支符号仍记为 $f_+(\eta)$，见第十二轮，含 $e^{i\eta d_j/\ell}$。因此 (112) 中一般测试的谐源项满足
$$
 \int_0^\infty k_\psi(t/n)[P_t^H\mathcal Q_n(g),\sigma]\,dt
 \longrightarrow \int_0^{\ell B}\psi(b)(g,h_0(b))_X\,db .
$$
确实，移槽后可在频率积分中直接用 $F_\partial$，由 (51) 和二次迹公式读到 $(g,f_-)_X$，$f_-$ 是反向撞击测度的变换，其累积为 $h_0$。$\beta_\psi$ 可积，(44) 给支配。

## 3. 一次力直接读端面时的额外小量

写 $Y_F$ 为 $F$ 的物理矩阵动量行，$d_{Fi}=\mu_H[q_i\partial_{p_i}F]$。两种输入矩阵算子范数均有界，且
$$
 \max_i|d_{Fi}|\le C m_F,\qquad
 m_\partial=\min(1,|\eta|/n),\quad
 m_g=\min(1,(1+|\eta|)/n).
$$
端面情形已见 (68)。一般情形取 $x_i(s)=\mu_H[:q_i^2:_H P_s^H\mathcal Q_n(g)]$。由矩阵有界性，$|x_i|\le C_g$。谐反演给 $x_i'=-2\mu_H[q_i\partial_{p_i}P_s^H\mathcal Q_n(g)]$，分部积分，两个端点各付 $O(1/n)$ 即得。常数允许依赖固定 $g$。

在 (112) 中直接与 $\sigma$ 配对有
$$
 \int_0^T |[G_F(u),\sigma]|\,du\le C(m_F+\epsilon^2). \tag{114}
$$
真实动量独立标准 Gaussian。对每个端点动量分部两次，把谐 Wick 测试的两条腿换成相应动量列。二次项只余 $d_{Fi}$，四次项余两行的谐 Wick 对，其真实期望逐元为 $O(\epsilon^2)$，由 (84) 得到。对取走的两条腿按格点和端点用 Cauchy–Schwarz。所得上界为
$C V^{-1}(m_F+\epsilon^2)\|E(u)P_p^T\Gamma\|_{\rm HS}^2$，
其中 $\Gamma$ 投影到两个端面。积分的矩阵平方范数至多 $CV$，由能量坐标、$S^*=\Theta S\Theta$ 及输出耗散 (44) 即得。这证明 (114)。乘 $N\epsilon$ 或 $n\epsilon$ 再对相应频率绝对积分都趋零。直接取两个槽各自的静态范数会丢掉这一端面时间界。

## 4. 两种输入的完整二次投影

在相应频率积分下有
$$
 \int b(\eta)[\Pi_2^H D_F,S_\eta]\,d\eta
 =-\int b(\eta)[\mathcal Q_n(A_3 f),S_\eta]\,d\eta+o(1),
 \qquad f=f_+\ \text{或}\ f_g .\tag{115}
$$
列出第十二轮证明所需的实际适配。

* 四次输入的二次输出仍有 $C(1+u)^{-14/13}$ 的矩阵界，因 $Y_F$ 有界，且另外三行来自位置。二次输入仍给 $-9\sum_{il}d_{Fi}\partial_u H_{il}^2:q_l^2:_H$，积分系数至多 $C m_F\min(T,1+|\xi|T)$。其频率积分趋零，由 (88) 或 Schwartz 支配，另一槽只需 (102)。
* 对固定短 $u$，(113) 给同一归一化 HS 接合。第九轮第 3 节的张量估计只需行矩阵有界和这种逼近。冻结后两支由全波数取负互换，故 (77)–(80) 适用。特别地 (78) 的零端点由联合反演消失，长端点由 (79) 控制，积分的对角符号为 $-A_3 f$。
* 非对角极化仍由有界固定近似的 $L_H U_Q$ 给出。用真实详细平衡得到
$$
 [L U_Q,S_\eta]=[U_Q,e^{i\xi T}P_T\sigma-\sigma]-i\xi[U_Q,S_\eta].
$$
对固定 $\eta$，右边为 $O_Q(N^{-1/2}+|\xi|)$，因为 $\|\sigma\|_*=O(N^{-1/2})$。改回 $L_H$ 再付 $O_Q(\epsilon)$，由 (65)、(102) 得到。撤去近似及频率支配同 (105)–(108)。
* 常数投影由镜像奇性为零。这里 $S_\eta$ 已经是原温差源，(115) 无需对未知 $P_u W$ 的高阶投影作静态替换。

## 5. 真实弱方程

在 $\mathscr Y=L^2((0,\ell B);\mathscr X)$ 上定义
$$
 (\mathcal K h)(b)=\int_0^b U_0(w)A_3 h(b-w)\,dw .
$$
所有配对均用实双线性形式及其复延拓。对积测试 $\phi(b)=\psi(b)g$，有
$$
 \boxed{\displaystyle
 (\phi,(I+\mathcal K)h_n-h_0)_{\mathscr Y}
 =\epsilon^2 n\int\beta_\psi(\eta)\mathcal R_n(F_g;\eta)\,d\eta+o(1).}
 \tag{116}
$$
确实，(112) 左边由第 2 节识别，(114) 去掉一次项。对 (115) 的负号后项，先按 (113) 代入前向传播，按 (106) 用 $dh_n(b)$ 读取源。频率平均给 $k_\psi(a+b/\ell)$。分部积分利用
$-\partial_b k_\psi(a+b/\ell)=\psi(\ell a+b)$ 和 $h_n(0)=0$。于是去掉负号并乘外系数后得到
$$
 \epsilon^2 n\int_0^B da\int_0^{\ell B}
 \psi(\ell a+b)\,(A_3 V_0(\ell a)g,h_n(b))_X\,db
 =(\phi,\mathcal K h_n)_{\mathscr Y}+o(1).
$$
右端用 $w=\ell a$、$\epsilon^2 n/\ell\to1$ 及 (107)。这给出 (116)，含真实初态、端面反射和原来的 $A_3$，所有未识别的微观项在同一类显式配对里。

另一方面，端面选择的 (112)、(114)、(115) 给
$$
 L_{\rm mid}=(p,h_n)_{\mathscr Y}
   +\epsilon^2 N\int b_n(\eta)\mathcal R_n(F_\partial;\eta)\,d\eta+o(1), \tag{117}
$$
其中 $p$ 是已知的端面权，
$$
 p(b)=-\ell\int_{\alpha\delta\ell}^{\alpha B\ell}
 y e^{-y}\frac{{\bf1}_{b\le\tau}}{\tau}
 A_3\vartheta h_0(\tau-b)\,dy,\qquad \tau=y/\alpha .
$$
见第十二轮第 6 节第 3 项的原核计算，因内积用 $dX$，此处显式带 $\ell$。$p\in\mathscr Y$。与 (109) 相比，现在两个高阶返回的右槽都是同一个真实 $S_\eta$。

## 6. 预定的伴随测试使未知二次响应消去

定义
$$
 \phi_*=(I+\mathcal K^*)^{-1}p,\qquad
 (\mathcal K^*\phi)(b)=\int_0^{\ell B-b} A_3 V_0(w)\phi(b+w)\,dw .\tag{118}
$$
此逆完全由预定输运给出。按有序时间单纯形、$U_0$ 收缩和时间平移的 $L^2$ 收缩，
$\|\mathcal K^j\|\le(\ell B\|A_3\|)^j/j!$。故两个逆均由交错 Neumann 级数收敛，且 $(I+\mathcal K)h_1=h_0$ 就是第一轮驱动问题的 Duhamel 式。由 (11)，完整目标为 $(p,h_1)_{\mathscr Y}$。

取固定的有限和 $\phi_m=\sum_j\psi_{mj}g_{mj}\to\phi_*$ 于 $\mathscr Y$，各因子满足上面的光滑要求。可先截断 (118) 的级数，再用光滑紧支时间函数和三角多项式的张量积稠密性，并投影到上述对称空间。所有选择都与真实未知极限无关。定义单个明确输入
$$
 F^{\rm tot}_{m,n}(\eta)
 = b_n(\eta)F_\partial(\eta)
    +\frac nN\sum_j\beta_{\psi_{mj}}(\eta)F_{g_{mj}}(\eta).
$$
两个加数同号，因为 $(I+\mathcal K)(h_n-h_1)$ 正是 (116) 的左侧被测对象。由 (107)，用 $\phi_m$ 换掉 $\phi_*$ 的误差至多
$C\|\phi_m-\phi_*\|_{\mathscr Y}$，常数与 $n$ 无关。对每个固定 $m$ 代入 (116)、(117)，再令 $m$ 增大，得
$$
 \boxed{\displaystyle
 \lim_{m\to\infty}\limsup_n
 \left| L_{\rm mid}
 -\langle\bar J_0-\bar J_1\rangle_{\rm win}
 -\epsilon^2N\int_{\mathbb R}
   \mathcal R_n(F^{\rm tot}_{m,n}(\eta);\eta)\,d\eta
 \right|=0 .}\tag{119}
$$
此处只依次使用固定测试，没有将可能很大的高阶返回按测试的 $L^2$ 范数直接取界。也没有隐含把未知的真实精确逆放入测试中。$n/N$ 的保留确保即使某个单独项只有较粗的界，合并仍按原面积精确计量。

**正确性范围。** (116) 是带显式误差的原链弱方程，其误差尚未证明消失。(119) 同时支付二次响应的传播、端面和全阶预定碰撞权，允许两种高阶误差带号抵消。它没有从弱紧性直接推断 $h_n\to h_1$。

**对主线的作用。** 中窗匹配现在等价于
$$
 \lim_{m\to\infty}\limsup_n
 \left|\epsilon^2 N\int\mathcal R_n(F^{\rm tot}_{m,n}(\eta);\eta)\,d\eta\right|=0 .
$$
这是 (110) 中仅含四、六阶谐投影与真实温差源的相关。二次投影已在所有时间上消去，且不再另需未知响应的收敛假设。下一步应直接对这两个投影求与 $S_\eta$ 的相关，尤其检查六阶无收缩项的长外段。不能从 $\|S_\eta\|_*\le C$ 直接推出小量。完整 DC、NESS 与大厚度仍未由中窗推导解决。
