# R147　原热源的两种频率取向与连通四阶动量

[三维 R94 (2360)](ROUND94_RETURN.md) 已给真实热流的极晚截断。一维固定非线性链的衰减和可逐横模引用的谐链尾见 [R126 §1](ROUND126_BULK_HEAT_RETURN.md)。这里估截断前仍可能积累的响应。所有真实配对均在原三维板、两面 Langevin 浴、面积归一及先逐板 DC 的次序下进行。

## 1. 原热源能激发哪种近等频取向

取 $N=n+1,D=M^2,\epsilon^2 n\to\ell>0,M\asymp n$。$b=(|p_L|^2-|p_R|^2)/(2M)$，$T=-L$，$D_F=\partial^*\partial$ 仅含浴面动量。$x_\infty=(T^*)^{-1}b$，$x_t=\int_0^t(1-s/t)e^{-sT^*}b\,ds$。在真实等温 Gibbs 下，[R36 (386)](ROUND36_DC_TRACES.md) 给 $\|T^*x_t-b\|\le C/\sqrt t,\ \|\partial x_t\|\le C,\ \|x_t\|\le C\sqrt t$，前两式对固定板 $t=\infty$ 也成立。轴向镜像使 $b$ 变号。

沿用 [R102 (2542)–(2543)](ROUND102_ANGULAR_RETURN.md) 的整组 Neumann 系数 $V=S^\circ$，浴面行列置零；$W$ 取 [R124 (2897)–(2899)](ROUND124_LOCAL_RESISTANCE.md) 由本板真实 Gibbs 决定的反对称最近邻矩阵。$K_0$ 是裸刚度。$f=\Phi_V$ 与 R102 原源之差是 $TY$，$Y$ 动量奇、无面梯度且 $\|Y\|=O_\ell(1)$。于是
$$
 \begin{split}
 f&={\epsilon\over2M}\big[q^T(K_0V+\epsilon W)q^{\circ3}-q^TK_0Wq\big],\\
 V_{Bn}&=C_{\rm free}+\langle x_{Bn},f\rangle+O_\ell(B^{-1/2})+o(1),\\
 G_n&=C_{\rm free}+\langle x_\infty,f\rangle+o(1)
     =C_{\rm free}-N_{ff}(0)+o(1).                                  \tag{3183}
 \end{split}
$$
$N_{uv}(z)=\langle u,(z+T)^{-1}v\rangle$，最后一式用 [R126 (2924)–(2925)](ROUND126_BULK_HEAT_RETURN.md)，或用 R102 (2547) 和无面梯度的 $Y$。反对称性准确消去表观六次项。$B\ge1$ 的误差一致。未将真实 Gibbs 换为谐 Gibbs。

令 $K_H=K_0+3\epsilon\operatorname{diag}c^H_i$，$c_i^H=(K_H^{-1})_{ii}$，$\Omega=K_H^{1/2}$；在其正交本征模中 $Q=\Omega q,P=p$。固定 $a=1/50$。$H=-p\cdot\partial_q+K_Hq\cdot\partial_p$，在 $Q_i+i\sigma P_i$ 上的本征值为 $i\sigma\omega_i$。对于 (3183) 中次数 $j=2,4$ 的每个普通齐次位置张量，在 $\sigma$ 上的系数相同。而把每个 $Q$ 换成 $P$ 后相对系数是 $d_j(\sigma)=(-1)^{j/2}\prod\sigma_i$。写 $s_\sigma=\sum\sigma_i\omega_i$。若 $j=4$ 且两符号型的乘积不同，则它们在一个或三个位置不同。它们的和或差有模 $2\omega_i\ge2$，故不可能同时有 $|s|<2a$。对两对近等频、组间距任意，反转其中一对的两个符号不改变 $d_4$。R146 的角动量反例仍是有效测试；它的反向差在此指定的位置源上为零。

取实偶光滑 $\phi$ 在 $[-a,a]$ 上为一，在 $[-2a,2a]$ 外为零，$0\le\phi\le1$。定义对称乘子及奇原函数的系数
$$
 m_2=1,\qquad m_4=2\prod_{\#\{i:\sigma_i=-1\}=1}(1-\phi(s_\sigma))-1,
 \qquad d^v_{j,\sigma}={1-d_j(\sigma)m_j\over i s_\sigma}.         \tag{3184}
$$
零点附近的分子恒零，此处分式延为零。单对三的近零符号取 $m_4=-1$，两对两的近零符号取 $+1$。所有乘子在共同的紧频段内有与板长无关的各阶光滑界。以 $f$ 的 $Q$ 张量乘 $m_j$ 再换为 $P$ 得纯动量 $m$；乘 $d^v$ 作用在 $f$ 的带号展开得 $v$。复共轭符号相配使 $v$ 实且动量奇，空间对称性与 $f$ 一样。真实微分给
$$
 f=m+Hv=m+r_0+(T-D_F)v,\qquad
 r_0=-\epsilon\sum_i(q_i^3-3c_i^H q_i)\partial_{p_i}v .            \tag{3185}
$$
构造未使用未知的真实动力学逆，$r_0$ 的力系数就是原板与同浴 Hartree 的力差。

## 2. 空间费用及低阶动量

给局部多项式系数指定一个求和中心，比较其余格点至中心的最大图距 $d$。下述核在每个中心的系数绝对和乘 $(1+d)^s$ 后有界，对每个固定 $s$ 成立。$f$ 的每站整体因子为 $\epsilon/M$；R102 (2548) 前的邻接展开第 $k$ 层有范围 $O(k+1)$、绝对和 $O((8/9)^k)$。$W$ 的键系数与常数体值之差由 [R125 (2911) 后的比较](ROUND125_POSITION_RETURN.md) 指数集中在面附近。$c^H_i$ 的同类估计见 [R137 (3074) 后](ROUND137_SIGNED_INTERIOR.md)。由此可与同横截面、法向平移不变的体核比较。

说明 (3184) 保留上述性质。在固定紧谱区间以 $K_H$ 的本征值为变量展开多元 Chebyshev 级数，包括 $Q\to q$ 的逆平方根及 $v$ 所需的正平方根。以余弦角重复分部，对任意阶均有可求和的加权系数。第 $k$ 次 Chebyshev 算子范数至多一，传播半径至多 $k$，行绝对和至多 $C(1+k)^{3/2}$。比较深度 $h$ 处与体核，先保留各条腿次数和小于 $h/4$，并将附近半层的对角势与体值相配。在共同板几何上，用 Chebyshev 二阶递推的变参数式及 $\|U_j\|\le j+1$ 得 $\|T_k(A)-T_k(B)\|\le Ck^2\|A-B\|$（仿射谱缩放可统一留余量）。故这部分至多多项式乘 $e^{-ch/2}$；其余次数给任意负幂。比较几何时局部相同的有限路完全相同。输入核从中心伸出半层的部分也可用更高权的系数尾估。得到带上述固定权的深度误差 $O_s((1+h)^{-s})$，必要时先取更高阶。乘以单站 $\chi$ 及对一条腿微分仍有同样性质。

对这类中心和，若每站因子为 $A$，固定次数下每一格点的各梯度 $L^2$ 范数至多 $C A$，由单点一致矩与上述绝对和转移求和中心即可。真实强凸 Gibbs 的 Poincaré 给总居中范数 $C A\sqrt{ND}$，两面动量梯度至多 $C A M$。仅有快速衰减边层时总居中范数为 $C A M$；若距边超过 $h$ 还可取任意幂尾。总场的轴向镜像奇性在真实板上保证均值为零。特别地
$$
 \|m\|+\|v\|\le C_\ell,\qquad
 \|\partial v\|\le C\epsilon,\qquad \|r_0\|\le C_\ell\epsilon .    \tag{3186}
$$
$r_0$ 逐站因子为 $\epsilon^2/M$，为动量偶且次数不超过六。对 $m$ 在真实标准 Gaussian 动量上取 Wick 次数，写成 $m^{[4]}+m^{[2]}$，常数精确为零。平移不变体内任一实对称二次核满足 $K(h)=K(-h)$；本题轴向镜像奇、两横轴反射偶，要求 $K(h)=-K(-h)$。故体内二次核为零，包括四次 Wick 收缩所得项。有限板的 $m^{[2]}$ 范数至多 $C\epsilon$。

用至少一条动量腿距面不超过 $h$ 的项定义 $m^{[2]}_{\rm near}$。给定其余坐标作静态条件平均时此 Wick 二次式均值为零。由 [R45 (675)–(676)](ROUND45_FACE_RETURN.md) 得 $m^{[2]}_{\rm near}=(T-D_F)l+\partial^*d$，其中对每个固定 $h$ 有 $\|l\|+\|\partial l\|+\|d\|\le C_h\epsilon$。二次 Hermite 形式的固定阶 Sobolev 范数由同一系数 HS 范数控制。余下 $m^{[2]}_{\rm far}$ 的范数至多 $C_s\epsilon(1+h)^{-s}$；所有腿都深时，由上段的有权边层估计，也涵盖原求和中心留在边层的长腿。可令 $h=h_n\to\infty$ 足够慢，使 $C_{h_n}\epsilon=o(1)$。

## 3. 真实余项可在穿板窗口消去多少

对 $r_0$ 使用孤立谐流 $U_s=e^{-sH}$ 来构造测试。扩散与摩擦仍用原浴。定义
$$
 R_S=S^{-1}\int_{-S/2}^{S/2}U_s r_0\,ds,\quad
 z_S=S^{-1}\int_{-S/2}^{S/2}\int_0^s U_a r_0\,da\,ds,\quad
 Hz_S=r_0-R_S,\qquad
 \lim_{S\to\infty}\limsup_{n\to\infty}\|R_S\|_\mu/\epsilon=0.    \tag{3187}
$$
最后的范数取真实 Gibbs。给出极限依据。对每个固定 $S$，谐演化的余弦、正弦算子在三维带状刚度上保持 §2 的加权局部性，常数允许依赖 $S$。同样适用于对称平均。比较 $R_S/\epsilon$ 的方差时，每站因子为 $\epsilon/M=O_\ell((ND)^{-1/2})$。先把腿截到固定半径 $R$，遗漏部分在两种 Gibbs 下的居中总范数由 §2 一致趋零。对相距 $r$ 的两中心，用 [R7 (58)](ROUND7_STATIC_GIBBS.md) 的累积量展开控制连通部分；固定 $R$ 有可求和界 $C_{S,R}e^{-c_R r}$，固定相对位移时沿 R7 的 Gibbs 插值得到真实与谐的差 $O_{S,R,r}(\epsilon)$。常数项由镜像居中处理。有限边层占比为 $O(R/N)$，也可先固定更宽的层、再移远边界。故比较不涉及整个 Gibbs 密度的相对误差。对体核随尺寸变化，可用任意固定局部系数子列和统一尾界取预紧极限。

在该极限上，先对 $r_0/\epsilon$ 本身作谐 Wick 展开。零次由镜像消失，二次的 $QQ,PP$ 体核由 §2 的反演消失，$QP$ 由动量偶性消失。只余四、六次。由于平移不变，每体积的平方范数是守恒面 $k_j=-\sum_{a<j}k_a$ 上有界密度的 Fourier 积分（在周期盒对平移和作正交展开，然后取网格极限）。定域性和钉扎保证有界，无额外对角集中。每个符号型经对称平均乘 $\operatorname{sinc}(S\sum\sigma_a\omega(k_a)/2)$，$\omega(k)^2=1+2\sum_{b=1}^3(1-\cos k_b)$。对 $j\ge4$，该相位不恒为零：对前两独立动量取混合导数只剩最后一腿的 Hessian，非恒零。非零实解析函数的零集为零测。支配收敛给 (3187)，体密度界对所有子列一致，故上极限也成立。该论证只需无零频原子，未用定量散射速率。

$z_S$ 为动量奇。固定 $S$ 时 $\|z_S\|\le C_S\epsilon,\ \|\partial z_S\|\le C_S\epsilon^2,\ \|\epsilon\chi\cdot\partial_p z_S\|\le C_S\epsilon^2$，用 §2 的每站因子与镜像。由 (3187) 可先选递增 $S$ 再取足够大的板，使 $S_n\to\infty$、$C_{S_n}\epsilon\to0$ 且 $\|R_{S_n}\|=o(\epsilon)$。不宣称所选 $S_n$ 具有指定幂次。代回真实生成元得到
$$
 \begin{split}
 u&=m^{[4]}+r,\qquad
 r=R_{S_n}-\epsilon\chi\cdot\partial_p z_{S_n}+m^{[2]}_{\rm far},
 \quad \deg r\le8,\quad \|r\|=o_\ell(n^{-1/2}),\\
 f-u&=(T-D_F)(v+z_{S_n}+l)+\partial^*d .                         \tag{3188}
 \end{split}
$$
诸项都按真实 Gibbs 解释。$v+z$ 动量奇，$l$ 无需另有奇性；其整个范数为 $o(1)$。总原函数范数 $O_\ell(1)$、面梯度及 $d$ 的范数均为 $o(1)$。

## 4. 原热流在穿板时间实际读到的四阶累积量

以 $x_t$ 测 (3188)，$\langle b,v+z\rangle=0$，$l$ 用其小范数。用面梯度合同估计处理 $D_F$ 及 $d$。对于逐板零频的平方，$N_{gg}(0)^{1/2}$ 等于耗散梯度范数；对 $(T-D_F)y$ 用 [R126 (2924)](ROUND126_BULK_HEAT_RETURN.md) 的 $I-K_z$ 收缩，令 $z\downarrow0$ 得上界 $\|\partial y\|$，而 $\partial^*d$ 费用至多 $\|d\|$。故同一个真实剩余源同时满足
$$
 G_n=C_{\rm free}+\langle x_\infty,u\rangle+o(1)
     =C_{\rm free}-N_{uu}(0)+o(1),\qquad
 V_{Bn}=C_{\rm free}+\langle x_{Bn},u\rangle+O_\ell(B^{-1/2})+o(1). \tag{3189}
$$
由 [R99 (2461)、(2463)](ROUND99_DELAYED_HEAT.md) 取 $B_n\to\infty$ 足够慢，使 $B_n\delta_{99}^2+B_n n\|r\|^2\to0$。$t_0=nB_n$。用 $\|x_{t_0}\|\le C\sqrt{t_0}$，得
$$
 \langle x_{t_0},m^{[4]}\rangle\to G_\ell-C_{\rm free}<0,\qquad
 G_n-G_\ell=\langle x_\infty-x_{t_0},m^{[4]}\rangle+
                    \langle x_\infty,r\rangle+o(1).                \tag{3190}
$$
严格符号用 [R137 (3073)–(3074)](ROUND137_SIGNED_INTERIOR.md) 的预定 $A_3$ 电导损失。等价地先固定 $B\ge1$ 再令 $n\to\infty$，四阶读数与该常数之差的上极限至多 $C_\ell/\sqrt B$。温差在时刻零从等温初态启动，$\langle x_t,m^{[4]}\rangle$ 正是 $1/(Mt)$ 乘有限时段上 $m^{[4]}(p_s)$ 温差导数的积分。逐板导数来自 Duhamel 的同一浴源 $M b$。由于平衡动量恰为独立标准 Gaussian，四阶 Wick 矩的一阶变化等于连通四阶累积量的一阶变化，任意协方差的纯 Gaussian 一阶变化给零。这里得到的非零符号针对指定的加权和，不是每个动量分量均有相同符号。$\|r\|=o(n^{-1/2})$ 在极晚直流不能与未经证明的 $\|x_\infty\|=O(\sqrt n)$ 相乘；(3190) 的两项之和仍开放。

## 5. 两组分离频带在两面和截面之间的交换

现在取 [R143 (3143)](ROUND143_INTERIOR_CURRENT.md) 中真内截面对温差的响应，求相对同浴 Hartree 的首个力插入。设 $P_g$ 将全部单腿频率分到宽 $\eta$ 的箱。对每站 $i$、每个 $g$，取谐初位移 $K_H^{-1}P_g e_i$、零初速，随后完全按双浴漂移传播。令 $X=X_L-X_R$，$X_b(u)_{gh}$ 是第 $b$ 面两条速度的内积除 $M$。$Y(u)_{gh}$ 是两条轨道的截面流极化（两倍、除 $M$），在 $[\max(0,s-u),2s-u]$ 上带号积分。置 $W_i=\operatorname{diag}w_g$，$w_g=\|P_g e_i\|^2$。整面耗散和截面一侧的能量守恒分别给
$$
 X_b(u)\succeq0,\qquad
 \int_0^{2s}(X_L+X_R)_{gg}du\le Cw_g/M,\qquad
 -CW_i/M\preceq Y(u)\preceq CW_i/M .                              \tag{3191}
$$
末项对任意线性组合的初位移使用带号流积分。初能量为 $\frac12\sum_g|a_g|^2\langle P_g e_i,K_H^{-1}P_g e_i\rangle$，正交性在开始处已经给定；其余时刻没有重新投影。截面一侧取非负局部能量、把截面键能分半，其变化和该侧的浴耗散之和精确等于带号通量。因此 $Y=M^{-1}W_i^{1/2}BW_i^{1/2}$、$\|B\|\le C$，对零权行列也成立。

在插入的 Wick 势中保留每种两对标记 $6:(P_g q)_i^2(P_h q)_i^2:_H/4,\ g<h$，这只是原势按全频率分箱展开中的一部分。由 (3143) 完全极化，每对的两种直接配对与四种交换配对给
$$
 {3\epsilon\over2s}\sum_i\int_0^{2s}\sum_{g<h}
       (X_{gg}Y_{hh}+X_{hh}Y_{gg}+4X_{gh}Y_{gh})\,du .             \tag{3192}
$$
$X,Y$ 均依赖 $i,u$。不施加额外间距截取时，直接项之和为 $\operatorname{tr}X\operatorname{tr}Y-\sum_gX_{gg}Y_{gg}$。对交换项，先将 $Y$ 的对角置零，再写迹。因 $X_b\succeq0$ 和 $\|B-\operatorname{diag}B\|\le2C$，时间积分的绝对费用每站至多 $C M^{-2}\sum_g w_g^2$。对指定两个不交频段分别选行列，只在 $B$ 两边乘投影，费用同阶。若只按箱距 $|g-h|\ge k$ 截取，Schur 乘子 $1_{|g-h|<k}$ 是 $B\mapsto e^{ig\theta}B e^{-ih\theta}$ 的 Dirichlet 核平均；其归一 $L^1$ 范数 $O(\log(2+k))$ 由 $\min(2k, C/|\theta|)$ 积分得出。用原箱编号（空箱可补零），$k$ 超过全频带长度时余项为零。由 [R146 (3182)](ROUND146_FOURTH_RESPONSE.md) 在真实板位点一致的谱重合界，得无间距附加截取时
$$
 |\text{(3192) 的全部交换配对}|\le
 C\,{\epsilon N\over s}\min(1,\eta+M^{-1}).
                                                                         \tag{3193}
$$
对任意选定的两个不交箱集合仍有同阶；上述硬间距掩模至多另乘 $C\log(2+k)$。$s\asymp n,\ \eta=\epsilon\log n$ 时全交换费用为 $O_\ell(n^{-1}\log n)$。直接配对仍需保留，估计不把四个不同箱的项或非线性全过程包含在内。它消去了两对各自同箱、两组可相隔任意远时的交叉传播首项；这比只计四腿同箱所需的谱重合多处理了实际热响应中的一项。

## 6. 原模型和独立检验

[原板温差切向轨道](../scripts/check_momentum_heat_reading.py) 从真实 Gibbs 的拒绝样本出发，三维开板 $(n,M)=(3,3),(4,3)$ 各 1024 条独立留出轨道，左右浴温度改为 $1\pm\Delta/2$。每板另用两批各 2048 个独立位置样本拟合 (2897) 的 $W$，并施加镜像对称；核采用 Neumann 展开至第八步。两板均有 $3\omega_{\min}-\omega_{\max}>0.04$，因此 $m_4=1$，在物理动量上用 $x=\Omega^{-1}p$ 精确作四阶 Wick 扣除。按 $1/12,1/24$ 两步长共噪声积分，在 $t/n=1,2,4$ 记录按 $1/M$ 归一的温差导数及原面积归一截面热流。[细步全部读数](../scripts/round147_momentum_heat_reading.json) 中 $t=4n$ 的四阶读数（第一批拟合）分别为 $-0.0001388\pm0.0000221,-0.0001963\pm0.0000214$。两板粗步减细步分别为 $0.0000044,0.0000048$。误差条为条件于训练样本的独立轨道标准误；第二批拟合列于同一文件。连续时间证明中的零温差平衡动量恰为 Gaussian；离散积分有步长误差，有限样本也没有测到逐板 DC。

[两对频带的双算法](../scripts/check_crossed_frequency_heat.py) 同时从未再投影的全板脉冲与独立的协方差温差变分得到直接、交换两列。[四组结果](../scripts/round147_crossed_frequency_heat.json) 以 $1/24,1/48$ 两种步长积分，细步两算法最大绝对差小于 $3.3\,10^{-9}$。三乘三横截面、$n=3$ 处直接与交换系数分别为 $0.00012228$ 和 $0.00011633$；另一板上二者均可为负。在有限尺寸并不把交换项当成零。

[相位与时间平均检查](../scripts/check_position_momentum_symbol.py) 用实旋转数值微分 (3184) 的原函数，包含严格共振、两对近简并、单对三及平滑过渡。[代数和动量采样](../scripts/round147_position_momentum_symbol.json) 还在连续三维动量上独立抽 16384 组守恒标签，用镜像奇权 $|\sum\sin k_{i,1}|^2$ 分别测四、六腿谐平均的方差比。每阶两个种子，从 $S=4$ 到 $256$，方差比分别由约 $0.19,0.14$ 降到约 $0.0039,0.0025$。这组权只检验无原子的谐机制，未冒充 $r_0$ 的真实动力学测量。

**主线变化。** 指定原热源在两对的反转差上没有首阶输入；穿板时间积累的非零电导损失可以只用给定的连通四阶动量读出。原截面首系数中两对间的交换配对得到 (3193) 的尺寸增益。逐板零频尚须证明 (3190) 右侧的带号和趋零；(3188) 的小范数本身做不到。未独立复核上游完整证明链，未运行 Lean 或 CI。
