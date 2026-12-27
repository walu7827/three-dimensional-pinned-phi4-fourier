# 第四十一轮　真实四次相关的整个穿板极限和晚时尾

目标是[式 (498)](ROUND40_RESONANT_SOURCE.md) 中有限板先取零频的差。仍取 $D=M^2,\ N=n+1,\ V=ND,\ M\asymp n,\ n\epsilon^2\to\ell\in(0,\infty)$。微观时间记为 $t$，动力学时间为 $\tau=\epsilon^2 t$。

本轮关口是只知道穿板前后的两个值，未识别它们之间的真实相关，也未区分已知输运尾和可能在更晚时刻出现的额外项。

动作是先证明体内二次观测量到体内、及温差源到体内的传播极限。再从 (426) 的精确投影读出四次自相关，证明其穿板极限的常规部分指数衰减。

调用 (51)、(102)–(113)、(173)–(176)、(194)–(226)、(235)、(251)–(259)、(373)、(421)–(430)、(474)–(479)。新增的第一层下降含全部碰撞交叉项，不能用单腿损失替代。最后用带相位的真实多项式估计处理时间硬截断。

这里的指数界先作用于已识别的穿板极限。对真实板另给出与截断时刻无关的高频费用。保留可能从更窄频窗返回的部分。

代回后可在一整段晚时截断点上按均方读出真实剩余尾，无须 (498) 的时间过渡权。仍须控制板厚增长时，任意多倍穿板时长之后的额外读数。

## 1. 主结论和记号

沿用 $Y=Y_n$、$C_n^Y$ 和 $A_n$。写 $A=A_3$，$h=h_{\rm bal}$ 为 (471) 的空间常值、动量奇函数，$b_A=Ah$。在 $[0,\ell]\times\mathbb T^3$ 上记
$$
 \mathcal T=v\partial_x+A,\qquad U(\tau)=e^{-\tau\mathcal T},
 \qquad k_\ell(\tau)=\langle b_A,U(\tau)b_A\rangle .
 \tag{499}
$$
齐次边界为入射等于 $R$ 乘镜面反射后的出射。记 $\Pi$ 为逐位置投影到 $\ker A$ 的正交投影。这里以及涉及该算子的内积均用 $dx\,dk$，$dk$ 是归一 Haar。$U$ 是自由反射衰减射线半群加有界碰撞项的收缩半群。用 (257) 的非齐次数据时会明确写出。记 $B_\ell=\langle h,Ah\rangle$，$c_\ell=C_{\rm free}-G_\ell^{\rm kin}(0+)$。

要证明对每个 $\alpha>0$，
$$
 \boxed{\displaystyle
 \lim_n A_n(\alpha\epsilon^2)
   = B_\ell-\langle b_A,(\alpha+\mathcal T)^{-1}b_A\rangle .}
 \tag{500}
$$
因而正时间的极限相关由 $-k_\ell$ 给出，零时另有 (472) 的直接项。更精确地，对原相关作没有平滑权的时间积分，
$$
 F_n(\tau)=\int_0^{\tau/\epsilon^2} C_n^Y(t)\,dt,\qquad
 F_n\ \longrightarrow\
 F_\ell(\tau)=B_\ell-\int_0^\tau k_\ell(u)\,du
       \quad\text{于每个有界正时间区间的 }L^2(d\tau).
 \tag{501}
$$
可包括区间左端零。这里是均方收敛，不能由此逐点指定任意单个截断时刻。下文还证明 $F_\ell-c_\ell$ 指数衰减，以及把 (501) 代回零点后的精确结论。

## 2. 所需的两个微观二次传播

用 [第十二轮](ROUND12_TRUE_QUADRATIC.md) 的 $\mathcal Q_n(g)$，空间坐标 $X=x/\ell$，符号内积 $(\, ,\,)_X$ 用 $dX\,dk$。测试取镜像奇、横向逐轴反射偶，先取光滑有界，再按平方范数延拓。矩阵写成能量坐标下的 Hessian，即二次式含 $1/2$。以下 $\langle\, ,\,\rangle_\mu$ 为普通真实 Gibbs 内积，除体积时明写。$P_t$ 是原微观半群。记 $H(\tau)$ 为零初值、两浴给定温差系数 $t_L=1/2,t_R=-1/2$ 的非齐次输运解。我们需要
$$
 \begin{aligned}
 V^{-1}\langle P_{n r}\mathcal Q_n(g),\mathcal Q_n(d)\rangle_\mu
     &\longrightarrow (g,U(\ell r)d)_X,\\
 V^{-1}\int_0^{n r}\langle P_t\mathcal Q_n(g),\sigma\rangle_\mu\,dt
     &\longrightarrow (g,H(\ell r))_X .
 \end{aligned}                                                    \tag{502}
$$
第一行只要求对 $r$ 的紧支光滑积分，第二行在紧时间上逐时成立。这里没有把净热这一个标量的 (233) 提升成所有测试的收敛。下面直接证明 (502)。

固定终时 $B>0$，取两个右端之一
$D_n=\mathcal Q_n(d)$ 或 $n\sigma$，并置
$$
 \mathcal F(Z)=V^{-1}\int_0^B
  \langle P_{n(B-r)} Z(r),D_n\rangle_\mu\,dr,\qquad
 \mathcal F_j(Z)=\mathcal F(O_j Z).
$$
$j$ 阶张量仍用 (215) 的阶乘权，平方范数除 $V$。本节到第 5 节用 Hartree 能量坐标。对真实多项式族，
$$
 \begin{aligned}
 |\mathcal F(Z)|&\le C_B\|Z\|_{H^1(0,B;L^2(\mu)/\sqrt V)},\\
 \mathcal F((\partial_r-nL)Z)
 &=V^{-1}\big(\langle Z(B),D_n\rangle_\mu
                 -\langle P_{nB}Z(0),D_n\rangle_\mu\big).
 \end{aligned}                                                    \tag{503}
$$
范数记号表示先将函数除以 $\sqrt V$。第一界对体源由收缩，对面源用反演和 (102) 对原函数分部，正是 (212) 的估计。两种右端归一化范数分别为 $O(1)$、$O(\sqrt n)$。因此对每个固定阶、$H^1$ 有界的张量族都有 (213) 的两个结论，
$$
 \mathcal F_j(\mathsf C_j Z)=o(1),\qquad
 \mathcal F_j(Z)=o(1)\quad
 \text{若有三条固定偏移同点腿，按基点堆叠的其余系数在 }H^1\text{ 有界}.
 \tag{504}
$$
第一式将 $\mathsf C_j$ 换为真实 $L$，由 (176) 含升阶的误差是 $O_j(\epsilon)$。对 $L$ 用 (503) 除 $n$，端点与只在 $L^2$ 中计的时间导数至多付 $O(n^{-1/2})$。第二式先作固定时长的谐平均，差在第一式内，平均项由 (167) 的三腿证明付时长的负半次幂。这里及以下 $\mathcal F$ 直接用真实内积。若用反演配对记号，另一槽要同时反演。

取光滑时间依赖测试 $g(r)$，在零附近为零，先取有限个时间与空间动量积函数。用 $G(r)$ 记 $\mathcal Q_n(g(r))$ 的二阶系数。写
$$
 F(r)=\int_0^r e^{n(r-u)\mathsf C_2}G(u)\,du,\qquad
 f(r)=\int_0^r U_0(\ell(r-u))^* g(u)\,du ,                       \tag{505}
$$
$U_0$ 是无碰撞、齐次反射射线半群。故 $(\partial_r-n\mathsf C_2)F=G$。由 (113) 的波包证明，$F$ 在归一化 Hilbert–Schmidt 范数中具有两支对角符号 $f$，即与 $\mathcal Q_n(f)$ 的系数差趋零。对任意固定次时间导数也成立，只须对 $g$ 求导。用时间支配可在 $H^1$ 中读取，也可在固定终时读取。$F$ 及所用导数的 Hessian 算子范数一致有界，$\mathsf C_2 F=O(n^{-1})$，这是 (505) 的方程给出的强范数界。

以下要证一个弱式，
$$
 \mathcal F(\mathcal Q_n(g+\ell A f))
   = V^{-1}\langle O_2 F(B),D_n\rangle_\mu +o(1).                \tag{506}
$$
面源在右侧有 $\sqrt n$ 的范数费用，故这一步不把右端替换成符号近似。

## 3. 真实二次对角块与一次完整下降

先核对实际同阶误差
$$
                 n\mathcal F_2((\mathsf L_{22}-\mathsf C_2)F)=o(1).
 \tag{507}
$$
令 $\Sigma=\mu qq^T$，$\widetilde K=\Sigma^{-1}$。按 (434)，二次对二次的生成元型与刚度 $\widetilde K$ 的高斯型精确相同。因此在当前坐标中
$\mathsf L_{22}=M_2^{-1}M_G(\mathsf C_2+\epsilon^2 E_{[2]})$。
$M_2,M_G$ 分别是真实和该高斯的二次 Gram。$E$ 是把位置力刚度从 $K_H$ 换为 $\widetilde K$ 所加的单腿系数漂移除 $\epsilon^2$，下标表示对两条腿分别作用再加和。$M_2^{-1}M_G=I+O(\epsilon)$。由 (84)、(95) 及 $K_H\Sigma=I-\epsilon\mu[\chi q^T]$，
$$
 (\widetilde K-K_H)/\epsilon^2
             =-6(K_H^{-1})^{\circ3}+O_{\rm op}(\epsilon).
$$
这里 $\circ3$ 为逐元三次方。故 $E$ 有界，体内裸周期乘子只有实的从动量列到位置列的一项。由 (505)，Gram 乘在 $\mathsf C_2 F$ 上的误差乘 $n$ 仍消失。余下 $E_{[2]}F$ 的体内 Hessian 符号为 $E F_{\rm sym}+F_{\rm sym} E^*$，其中 $F_{\rm sym}$ 是 $f$ 的两支对角矩阵。每个极化上的 $E$ 对角元纯虚，故此和的对角元为零。

说明这里及下文从体符号读配对的依据。固定距离矩阵与光滑慢位置的有限平移测试相乘，体内逐项冻结位置，固定宽度的面带在归一化 HS 中消失。刚度幂、逆及固定时间传播可由一致算子近似换成这类矩阵，逐元幂可由张量积压缩处理。一般符号先按 (51)、(106) 前的逼近换成有限平移，再用算子界撤近似。时间导数同算。两支非对角符号可由 $\mathsf C_2$ 作用在另一有界归一化 HS 测试上给出，先在体内除以 $\pm2i\Omega$ 再作相同逼近，见 (105)–(108)。由 (504) 非对角配对消失。这证明 (507)。此处 (505) 的**系数**强近似只在已无 $n$ 放大的项上使用。

接着考虑从二次升至四次，传播后立即回到二次的算子
$$
 \mathcal D_n(t)=\mathsf R_2^* e^{t\mathsf C_4}\mathsf R_2 .
 \tag{508}
$$
伴随取带阶乘权的系数内积。由 (474) 的两种配对及 $\mathsf R_2$ 的三腿形式，$0\le t\le Bn$ 上算子范数至多 $C_B(1+t)^{-7/6}$。该处 (26) 对任一固定 $B$ 成立。对固定 $t$，这个算子作用于 $F$ 后也有上述体符号近似。具体地，对有限距离的单腿矩阵，$\mathsf R_2$ 只在一处换出三条腿，$\mathsf R_2^*$ 在一处读三条，若输入 Hessian 是有限平移，所有标签相距有界，故输出仍是有限平移。矩阵替换误差用升降算子和单腿算子界控制，位置行堆叠的替换也如此，因为行张量积是普通张量积的限制。这样先在固定时间段计算，再按可积界撤段。

把 (508) 积到 $Bn$，输出体符号的对角部分恰为 $A f$。给出系数核对。固定宏观位置，测试另一实符号 $d$，使用四腿极化 $e_s=(1,-is)/\sqrt2$。输入 Hessian 在单腿极化上取值 $f(sk)$。升阶把动量导数换成负的三条同点位置腿。对四条波矢和为零、符号为 $s_i$ 的组合，对称化顶点为
$$
 \frac{i}{16}\,
      \frac{\sum_i s_i\Omega_i f(s_i k_i)}{\prod_i\Omega_i}.
 \tag{509}
$$
这是四个导数位置取平均、四个 $1/\sqrt2$、三条位置腿各除一个频率的结果。二次式的半因子被求导消掉。另一顶点用 $d$ 并取共轭。时间相位为 $\exp(\pm it\sum_i s_i\Omega_i)$，同一符号约定下整体正负不影响实部。所有 $(k_i,s_i)$ 同时取负，两个分子同时变号，故只剩余弦。用 (53) 后的撤宽论证，仅二入二出六项留下，翻转负号动量，系数 $4!\,6\pi/16^2=9\pi/16$。对任意 $d$ 即得 (251) 的极化形式。两支对角的二次配对是 $(d,Af)_X$，因为两支抵消二次迹配对中的 $1/2$。有界性和逼近把该计算推广至 (505) 的符号。结合非对角消去，得到
$$
 \mathcal F_2\left(\int_0^{Bn} \mathcal D_n(t)F\,dt\right)
       =\mathcal F(\mathcal Q_n(Af))+o(1).                         \tag{510}
$$

## 4. 首层强迫改变后的所有更高返回

要在 (503) 中合法保留 (510)，需证明
$$
 n\epsilon\mathcal F_4(\mathsf R_2 F)
     =-n\epsilon^2\mathcal F_2\left(\int_0^{Bn}\mathcal D_n(t)F\,dt\right)+o(1).
 \tag{511}
$$
以下沿用[第二十四轮](ROUND24_DRESSED.md)的增长层证明，但改变首层。原 (211) 只对其中指定输入给出，不能直接对这里的强迫调用。下面核对改变的首层、下一层与邻层能量常数。

记 $b=n\epsilon^2$，$P$ 为 (206) 单腿乘子 $D$ 的多项式逼近，裸周期误差不超过 $\delta$。它由 $C^T$ 和两个横向余弦平移构成，故与单腿系数传播 $U_{\rm leg}(t)=\exp(t C^T)$ 对易。置 $A'=C^T+\epsilon^2 P$，$j_k=4+2k$。给定固定整数 $K$，取 (214) 的 $s_k$，即 $k\le K$ 时零，$s_{K+h}=j_{K+h}\exp(2(7/5)^{h-1})$。用零初值解
$$
 (\partial_r-n A'_{[j_k]}+s_k)Z_k=
 \begin{cases}
 n\epsilon\mathsf R_2 F,&k=0,\\
 n\epsilon\mathsf R_{j_{k-1}}Z_{k-1},&k\ge1 .
 \end{cases}                                                      \tag{512}
$$
时间导数也解同一递推，右边从 $F'$ 开始。可重复至任意所需固定阶。所有输入在零附近为零。

**统一费用。** 写 $q_k=(1+s_k)^{-1/2}$，$Q_k=\prod_{i=1}^k q_i$。如 (215)，包括时间导数，
$$
 |Z_k|_V\le C_k Q_k,\qquad
 \sup_h p_e(Z_k;h)\le C_k n^{-1/2}Q_k/q_k,\qquad
 |\mathsf C_{j_k} Z_k|_V=O_k(n^{-1/2}) .
 \tag{513}
$$
前两界取 $C_k\le\exp(C_{B,P}(k+1)^6)$，可含固定输入费用。$p_e$ 允许两条腿按固定偏移读取和预算内的额外时长 $h$，如 (193)。末界只对固定层，直接用 (512)。新首层是
$$
 Z_0(r)=\epsilon\int_0^{nr} e^{t A'_{[4]}}\mathsf R_2 F(r-t/n)\,dt .
$$
其三条新腿由 (167) 支付，$\epsilon\sqrt n$ 有界，余下一条腿的堆叠范数由 $F$ 控制。两腿读取必含新腿，按 (177) 留一个新腿维持标签，费用至多
$C_{B,P}\epsilon\int_0^{nr}(1+t+h)^{-14/13}dt$。
额外指数按 (216) 在外侧展开，因 $\epsilon^2(t+h)$ 有界且矩阵有指数行列界，这些费用一致。接着原 (215) 的递推原样适用，沿一条链只积到 $Bn$。由同一两腿界，固定层在 $h\to\infty$ 时有 $\sqrt n p_e\to0$ 一致成立。两条旧腿时，在前层追加 $t+h$ 作读取，新三腿照用时间平方界，故由 Cesàro 平均得 $o(n^{-1/2})$。一新一旧时先用可积界截去大 $t$，在固定时段用有限距离逼近，旧腿与前层的升阶位置构成一对读取，于是对 $k\ge1$ 也得 $o(n^{-1/2})$。对 $k=0$ 不使用这一加强。

**下降。** 由 (513) 各固定层都是 (194) 意义下的分离张量，故 (194)、(195) 的二阶误差适用，包括时间导数。由 (195) 和 $\mathsf D_4^\downarrow=-\mathsf R_2^*$，
$$
 n\mathsf L_{2,4} Z_0
       =-b\int_0^{Bn}\mathcal D_n(t)F(r)\,dt+o(1)                         \tag{514}
$$
于归一化 $H^1$。事实上先把 $F$ 向负轴补零。带 $e^{\epsilon^2 tP}$ 的夹心核仍有可积界，常数在此步可依赖 $P$。由对易性，把额外指数放在系数传播的输出侧。它有一致指数行列界。输入侧的三条指定腿仍是位置腿，输出侧允许混合位置和动量。因此由 (83) 和能量坐标变换的指数行列界，每条指定腿之间的配对最大元至多 $C_{B,P}(1+t)^{-14/13}$，行列平方和有界。三条都配上时取一个最大元，另两条用行列平方和。只配上两条时取两个最大元，两个交叉矩阵按 (474) 用 HS 配对。固定时段可撤去额外指数，$F(r-t/n)$ 和导数都可换为当前值，随后撤截断。**此处所有四腿配对都保留**，没有对首层只取同组三腿。

对 $k\ge1$，从 $Z_k$ 回到 $Z_{k-1}$ 的情形不同。任何含旧腿的三腿读取都有上一段的加强，故按 (197)、(218) 只有最新三腿一起返回。由 (513) 末界，(202) 的其余腿替换和 (204) 的面带小量都适用。记
$T_{\rm ret}=6\int_0^{Bn}K(t)U_{\rm leg}(t)^*dt$
为 (203) 的返回部分。于是
$\mathsf D_{j_k}^\downarrow Z_k=-\epsilon(T_{\rm ret})_{[j_{k-1}]}Z_{k-1}+o(\epsilon)$。
这里也只在固定短时段更换旧腿传播，长时由可积界撤去。

**同阶。** (194) 的 $\epsilon\mathsf P_j Z_k$ 乘 $n$ 后在 $\mathcal F_j$ 中消失。对 $k\ge1$，仅两条被读腿都新时还需处理，(218) 的第三式用 (504) 即可。对 $k=0$，可能只有其中一条新。先按 (513) 证明中的可积界截短时，再把两条被读腿及剩余新腿的固定时间矩阵作有限距离逼近。$\mathsf P_j$ 送回两条同点位置腿，至少一条未读新腿也在该点固定偏移内。由于乘系数是 $n\epsilon^2$，余张量按共同基点的堆叠范数和时间导数有界。用 (504)，再撤逼近和截断即可。这一步替代旧 (217)，不需要声称首层的两腿范数是 $o(n^{-1/2})$。

由 (194)、(203)–(207)，对固定 $k$，写
$E_k=n(A'_{[j_k]}-\mathsf L_{j_k,j_k})Z_k-n\mathsf L_{j_k,j_k+2}Z_{k+1}$，则
$$
 \begin{aligned}
 \mathcal F_{j_k}(E_k)
    &=b\,\mathcal F_{j_k}((P_{\rm per}-D)_{[j_k]}Z_k)+o(1),\\
 \Re\langle Z_k,(T_{\rm ret})_{[j_k]}Z_k\rangle_{j_k}
    &=\langle Z_k,\Lambda_{[j_k]}Z_k\rangle_{j_k}+o(1),\\
 \Re\langle Z_k,P_{[j_k]}Z_k\rangle_{j_k}
    &\le-\langle Z_k,\Lambda_{[j_k]}Z_k\rangle_{j_k}
                    +j_k\delta\|Z_k\|_{j_k}^2+o(1).
 \end{aligned}                                                    \tag{515}
$$
$P_{\rm per}$ 是裸周期乘子，$\Lambda$ 是 (208) 的单腿损失。能量两行对导数同样成立。具体地，静态项给 $6K_q$，和下一次下降合为 $6K_q-T_{\rm ret}$。非对角交换子在泛函侧用 (504)、(513)，在能量侧用 (204)、(513)，正如 (220)。所以 (515) 没有从弱配对推出强范数小量。

**撤去全部层。** 取 (221) 的同一 $m_n=O_K(\log\log n)$，使 $Q_{m_n}\le n^{-3/4}$。对 (512) 的真实多项式和用 (503)。因两个右端都是二次，终端与所有 $O_{j_k}Z_k$ 正交。故
$$
 0=n\epsilon\mathcal F_4(\mathsf R_2 F)
     -n\mathcal F_2(\mathsf L_{2,4}Z_0)
     +\sum_{k=0}^{m_n}\mathcal F_{j_k}(E_k-s_k Z_k)+o(1).       \tag{516}
$$
末层在 $E_k$ 中置 $Z_{m_n+1}=0$，最末升阶误差至多 $\sqrt n\,C_{m_n+1}Q_{m_n}=o(1)$。对固定 $K,P$，由 (176)、(503)、(513) 和第 21 轮的增长阶 Gram 界，按输入层计的各项费用至多
$C_k(Q_k/q_k+Q_k+s_kQ_k)$，可求和如 (221) 后的证明。故可先在固定层使用 (515)，再控制所得极限和。

明确首层的能量输入。沿子列取 (222) 前的 $N_k,L_k$，即 $Z_k,Z_k'$ 的 $e^{-2ar}$ 加权时间平方积分的极限及相应的 $b\Lambda_{[j_k]}$ 积分极限。这里 $a>0$ 固定。首层右端的功为
$$
 n\epsilon\Re\langle Z_0,\mathsf R_2 F\rangle_4
   =b\Re\left\langle\int_0^{Bn}\mathcal D_n(t)F\,dt,F\right\rangle_2+o(1).
$$
与 (514) 同一证明，导数版本用 $F'$。故极限费用有**独立于 $K,P$** 的上界。其后每层用 $\mathsf R_j^*=-\mathsf D_{j+2}^\downarrow$，上面的同组下降和 (515) 给 (223) 的准确系数一。取 (512) 的实能量式，得
$$
 (a+s_k-\ell\delta j_k)N_k^2+L_k
 \le\begin{cases}C_{B,g,\ell},&k=0,\\ L_{k-1},&k\ge1,\end{cases}
 \qquad L_k\le c j_k N_k^2,\quad c=\ell\|\lambda\|_\infty .     \tag{517}
$$
取 $a>40c+1$，再令 $\delta\le (K+1)^{-2}$ 足够小以吸收每层的一半。由 (225)–(226) 的乘积估计，前 $K$ 层 $L_k\le C(1+k)^{-10}$，其后
$\sum_{k>K}(s_k+\ell\delta j_k)N_k\le C\sqrt{(1+K)L_K}$。
而 (516) 的和在极限中至多是
$C_B e^{aB}\sum_{k\ge0}(s_k+\ell\delta j_k)N_k$，因为 (503)、(173) 在固定阶取极限后的泛函常数与阶数无关。令 $K\to\infty$ 得零。结合 (514) 证明 (511)。这保留了从第四阶向上任意多次再回来的项。

对 $O_2 F$ 用 (503)，并代入 (505)、(507)、(510)、(511)，即得 (506)。

## 5. 识别两个响应

写 $y_n(r)$ 为符号泛函的时间原函数，
$$
 (d',y_n(r))_X=V^{-1}\int_0^r
       \langle P_{nt}\mathcal Q_n(d'),D_n\rangle_\mu\,dt .
$$
由帧界、(173)、(102) 和收缩，体源有一致 Lipschitz 界，面源有 (107) 的一致半次 Hölder 界，且初值为零。取弱收敛子列。在 (506) 取 $g(r)=\int_0^r\psi(u)\,du$，$\psi$ 为光滑紧支积测试的有限和。则 $f'$ 由 (505) 用 $\psi$ 代替 $g$。将左侧分部一次再交换时间积分，得到极限 $y$ 对测试 $\psi(B-r)$ 满足
$$
 y(r)+\ell\int_0^r U_0(\ell(r-v))A y(v)\,dv
  =\begin{cases}
    \displaystyle\int_0^r U_0(\ell t)d\,dt,&D_n=\mathcal Q_n(d),\\
    H_0(\ell r),&D_n=n\sigma .
   \end{cases}                                                    \tag{518}
$$
右端在体源情形由 (505) 终时符号及二次迹公式给出。面源情形用 $O_2 F(B)$ 的原谐时间卷积。两种居中相同，因为镜像奇。与 $\sigma$ 配对只读动量 Hessian，真实与谐配对相同。于是分部后用 (230) 的谐协方差响应和 (51) 的帧读数，得到截至 $\ell r$ 的逆行注入 $H_0$，正如 (113) 后的谐源计算。这里保留了 $n$，它正好把 $dr$ 变成微观时间。收缩给谐响应矩阵的一致界，故在时间测试中可支配取极限。

(518) 的 Volterra 逆由有序时间单纯形估计唯一。这里 $H_0$ 表示无碰撞时的非齐次零初值解。两种解分别为 $\int_0^r U(\ell t)d\,dt$ 与 $H(\ell r)$，即带 $A$ 的 Duhamel 式。故所有子列给同一值。体源取分布导数，面源用等度连续性，得 (502)。再用帧界按 $L^2$ 稠密延拓。取 Laplace 权时可以撤去时间紧截断，因为体源的原配对一致有界，面源的原函数至多按 $\sqrt r$ 增长。

## 6. 将同一个真实四次量接到整个输运半群

恢复 $T=-L$，$R_z=(z+T)^{-1}$，$b_F=\sigma/\sqrt D$。将 (421)–(426) 的奇二次式记为 $f_n^\circ=p^TMq/(2\sqrt D)$，这里 $M$ 为 (421) 的矩阵。它满足
$$
 \|f_n^\circ-\mathcal Q_n(h)/\sqrt D\|=o(\sqrt n).                \tag{519}
$$
事实上 (409) 中 $\epsilon J$ 的归一化 HS 范数趋零。其余矩阵按 (480) 前的固定距离逼近，$M$ 的体符号为 $-2i\Omega h$。在能量坐标中，$\sqrt D f_n^\circ$ 的 Hessian 的位置到动量行是 $-ih$，另一行 $ih$，极化对角正好为 $h(k),h(-k)$。用帧逼近及 (173) 即得。

取 $z=\alpha\epsilon^2$，固定 $\alpha>0$，写
$\mathcal R_\alpha=(\alpha+\mathcal T)^{-1}$，
$H_\alpha=\alpha\int_0^\infty e^{-\alpha t}H(t)\,dt$，即 (257) 的解。由 (502)、(519)，
$$
 \begin{aligned}
 z\|f_n^\circ\|^2&\to\alpha\|h\|^2,\\
 z\langle f_n^\circ,\Theta R_z b_F\rangle&\to\alpha\langle h,H_\alpha\rangle,\\
 z^2\langle f_n^\circ,R_z f_n^\circ\rangle
            &\to\alpha^2\langle h,\mathcal R_\alpha h\rangle .
 \end{aligned}                                                    \tag{520}
$$
第二行 $\Theta R_z b_F=R_z^* b_F$，用的是面源原函数的指数平均。第三行在体源配对中从微观时间换到 $\tau$ 付 $\epsilon^{-2}$。以上各行体积除面积给 $N$，$N\epsilon^2\to\ell$ 正好把 $dX$ 变为 $dx$。替换误差用 $\sqrt z\|R_z b_F\|\le1/\sqrt2$、$\|zR_z\|\le1$ 和 (519)。

现在使用 (425)–(426) 的正号投影 $\mathcal P_+$。将其中的源面向量记为 $\mathbf h$，区别于 $h(k)$。由 (373)、(424)，(426) 中被投影向量为
$$
     \mathbf h-v_w-(0,\sqrt z f_n^\circ)+o(1)
$$
于完整两槽范数。这里 $v_w$ 是真实正号对，标量槽趋零，因为 $zn$ 有界。(425) 给
$\|\mathcal P_+(\mathbf h-v_w)\|^2=C_{\rm free}-G_n(z)+o(1)$。
$\mathcal P_+\mathbf h$ 的标量槽是 $\sqrt z\,\Theta R_z b_F$。由于 $f_n^\circ$ 为奇，直接将 $(0,\sqrt z f_n^\circ)$ 代入 (425)，其正投影平方范数为
$z\|f_n^\circ\|^2-z^2\langle f_n^\circ,R_z f_n^\circ\rangle$。故 (426)、(235)、(520) 给
$$
 \lim_n A_n(z)
 =C_{\rm free}-G_\ell^{\rm kin}(\alpha)
 -2\alpha\langle h,H_\alpha\rangle
 +\alpha\|h\|^2-\alpha^2\langle h,\mathcal R_\alpha h\rangle .
 \tag{521}
$$
这一步保留了 (427) 在固定正 $\alpha$ 时不能抛掉的全部宽度项。

为化简，注意 $h$ 自身满足非齐次反射边界，因为 $h=(1-R)/(2(1+R))$ 在正向速度上，反射变号。故
$H_\alpha=h-\mathcal R_\alpha(A+\alpha)h$。
另外 (404) 的正宽度版本为
$$
 C_{\rm free}-G_\ell^{\rm kin}(\alpha)
       =\langle(A+\alpha)h,H_\alpha\rangle .
$$
确实 (258) 将左侧化为 $\int w E_{\alpha,L}\,dk$。对 (257) 的奇方程沿板积分得
$2v E_{\alpha,L}=\int_0^\ell(A_-+\alpha)O_\alpha\,dx$，乘 $h=w/(2v)$ 即得。齐次射线传播的伴随由法向动量反转 $\vartheta$ 共轭，因为逆行逐次乘同样的 $R$，碰撞也保持这个关系。因此 $\mathcal R_\alpha^*=\vartheta\mathcal R_\alpha\vartheta$，两槽都是奇函数时可交换。代入 (521) 后，含显式 $\alpha h$ 的各项相消，证明 (500)。

## 7. 输运返回的指数尾

这里直接从两面损失和 (253) 推出含掠射的半群范数界。存在仅依赖固定模型的 $C,c>0$ 使
$$
 \|U(t)\|\le C e^{-\gamma_\ell t},\qquad
 \gamma_\ell=c/(1+\ell)^2,\qquad
 |k_\ell(t)|\le C\|b_A\|^2 e^{-\gamma_\ell t}.                    \tag{522}
$$
取固定 $v_0>0$ 使 $E=\{|v|\ge v_0\}$ 含开集。核 $\{1,1/\Omega\}$ 的线性张成限制到 $E$ 仍单射，故对某个 $d>0$，$\|{\bf1}_E p\|\ge d\|p\|$ 对逐空间点属于该核的 $p$ 成立。设 $T_0=1+\ell/v_0$，在 $E$ 每条射线至少碰壁一次，且由 (255) 有 $R\le r_0<1$。因镜面保持 $E$，
$$
 \|U_0(T_0)g\|^2\le\|g\|^2-(1-r_0^2)\|{\bf1}_E g\|^2 .
$$

对单位初值写 $f(t)=U(t)f(0)$ 和 $d_0=1-\|f(2T_0)\|^2$。耗散式给
$2\int_0^{2T_0}\langle f,Af\rangle\,dt\le d_0$。可先在齐次射线生成元域应用收缩和有界扰动，再按稠密推广。若 $d_0$ 已大于小的固定常数，下面所需下界成立。否则由 (253)，在 $[0,T_0]$ 中可取 $t_0$ 使
$\|(I-\Pi)f(t_0)\|^2\le d_0/(2c_A T_0)$。
又 $\|f(t_0)\|\ge\sqrt{1-d_0}$，故 $\|{\bf1}_E f(t_0)\|\ge d/2$。因此 $\|U_0(T_0)f(t_0)\|\le\sqrt{1-(1-r_0^2)d^2/4}<1$。实际解与自由传播的差至多
$$
 \int_{t_0}^{t_0+T_0}\|Af(t)\|\,dt
       \le\sqrt{T_0\|A\|d_0/2}.
$$
而实际末范数至少 $\sqrt{1-d_0}$。将初选小常数再减小可知差有固定正下界，所以 $d_0\ge c'/T_0$。对每 $2T_0$ 一段迭代得 (522)。没有对微观生成元采用这个衰减率。

由 (430)、(500)、(522)，
$$
 \int_0^\infty k_\ell(t)\,dt=B_\ell-c_\ell,\qquad
 |F_\ell(t)-c_\ell|\le C\gamma_\ell^{-1}\|b_A\|^2 e^{-\gamma_\ell t}.
 \tag{523}
$$
又 $k_\ell(0)=\|b_A\|^2>0$，由 (472) 及 $A\ge0$ 即知。这会在正时间极限给出靠近零右侧的一整段负相关，含义是时间测试。

## 8. 对全部频率及任意晚时都可用的区间估计

写 $\rho_n$ 为 (428) 的微观双侧频率正测度，动力学频率测度记为
$$
 \nu_n(I)=\epsilon^{-2}\rho_n(\epsilon^2 I).
$$
故 $\int\alpha/(\alpha^2+x^2)\,d\nu_n=A_n(\alpha\epsilon^2)$。要撤去时间过渡权，仅有正实轴上的极限还不够。这里证明三个同时成立的区间上界，常数可依赖固定 $\ell$，
$$
 \begin{aligned}
 \sup_x\nu_n([x-1,x+1])&\le C,\\
 \nu_n([x-u,x+u])&\le C(u+x^2),\qquad 0<u\le1,\\
 \nu_n([-u,u])&\le C u,\qquad u>0 .
 \end{aligned}                                                    \tag{524}
$$

**第一行。** 在 (475) 的每段积分中将指数改为 $e^{-(s+i\omega)t}$，选择足够大的固定 $b_0$ 并令 $s=b_0/n$，使 (478) 中的 $p=\epsilon/\sqrt s\le1$。相同分部把左侧变为 $(s+i\omega+T)Z-Y$。把 $b_0$ 也取到至少为二，则 (475) 的总时长仍小于 $2n$。这里用 (478) 的定量界，只需有界，允许 $ns=b_0$ 固定。分部时相位导数恰被 $i\omega$ 项消掉，(474)、(477) 的时间平方估计、两腿绝对积分和所有次数费用不变。故一致于 $\omega\in\mathbb R$ 有
$$
 \sqrt s\|Z\|+\|(s+i\omega+T)Z-Y\|/\sqrt s\le C,\qquad
 |\langle Z,Y\rangle_\mu|\le C .
$$
最后一项只读首层，由 (474) 第一行和 (173) 付至多 $C(1+\epsilon/\sqrt s)$。此处在复化空间用通常内积和实部能量。于是
$$
 \begin{aligned}
 \int\frac{s}{s^2+(\xi-\omega)^2}\,d\rho_n(\xi)
 &=\|(s+i\omega+T)^{-1}Y\|_{E,s}^2\le C,\\
 \|v\|_{E,s}^2&=s\|v\|^2+\|\partial v\|^2 .
 \end{aligned}                                                    \tag{525}
$$
确实，先对 $Z$ 用方程取实部，再对误差用能量逆界。$s/\epsilon^2$ 介于两个固定正常数间，故得 (524) 第一行。这一步只在一个穿板宽度上做，中心频率完全任意。

**第二行。** 在更窄的宽度上直接用 (423)。记 $d=d_p+d_q$，则 $Y=-T f_n^\circ-\partial^*d$，$\|d\|+\|\partial f_n^\circ\|\le C$，$\|f_n^\circ\|\le C\sqrt n$。对 $\zeta=s+i\omega$，$s>0$，
$$
 \|(\zeta+T)^{-1}Y\|_{E,s}
 \le \|f_n^\circ\|_{E,s}
      +|\zeta|\,\|f_n^\circ\|/\sqrt s+\|d\|
 \le C\big(1+\sqrt{ns}+|\omega|\sqrt{n/s}\big).
 \tag{526}
$$
面散度项只需取实部后按梯度配对。将 $s=\epsilon^2 u,\ \omega=\epsilon^2 x$ 代入 (525) 的等号，中心区间上的核至少 $1/(2s)$，得第二行。取 $x=0$ 并在大区间使用第一行即得第三行。特别地，当 $x$ 很小时，即使区间宽度已经远小于 $|x|$，仍可控制质量直到宽度约为 $x^2$。

## 9. 真实谱的穿板极限及直接时间截断

由 (500)、(522)、(524)，$\nu_n$ 在任意紧频窗上弱收敛（也可在任何有界区间读取质量）到连续密度
$$
 p_\ell(x)=\frac1\pi\left[B_\ell-
                 \int_0^\infty k_\ell(t)\cos(xt)\,dt\right]\ge0 .
 \tag{527}
$$
确实第一行 (524) 保证局部紧性并一致控制 Poisson 核尾。右端的带号密度具有 (500) 给出的全部正实轴 Poisson 积分，使用
$\int\alpha\cos(xt)/(\alpha^2+x^2)\,dx=\pi e^{-\alpha t}$。
偶测度的唯一性由 (431) 中的加权紧化证明，带号差也适用。故该密度必非负。它在 $|\Im x|<\gamma_\ell$ 有解析延拓，
$$
 p_\ell(0)=c_\ell/\pi,\qquad
 |p_\ell(x)-c_\ell/\pi|\le C\|b_A\|^2 x^2/\gamma_\ell^3
 \quad(x\in\mathbb R).                                           \tag{528}
$$
这些是极限密度的性质。没有以有限板密度在零点逐点收敛为前提。

给出用于时间硬截断的平方估计。对复测度 $m$，若
$m_j=|m|([j,j+1))$ 平方可和，则对任一长度至多 $L$ 的时间区间 $I$，
$$
 \left\|\int e^{itx}\,dm(x)\right\|_{L^2(I)}^2
      \le C_L\sum_j m_j^2 .                                     \tag{529}
$$
先取有限个格子，用平移到 $I$ 的非负光滑紧支上界函数覆盖区间指示。展开平方，格子间的 Fourier 核绝对值至多 $C_L/(1+|j-k|^2)$。用 Schur 界再取极限。长度至多 $LR$ 的区间上若用平均测度 $dt/R$，同式将格宽换为 $1/R$。

逐板有
$$
 F_n(\tau)=\int \frac{\sin(\tau x)}x\,d\nu_n(x) .
$$
零处连续延拓。由 (524) 第一行和 (529)，对 $K\ge2$，$|x|>K$ 的部分在任何长度至多 $L$ 的区间上的二范数至多 $C_L/\sqrt K$。低频部分由 (527) 在有界时间上一致收敛。对极限密度同样可撤去高频。常数项给 $B_\ell$（正时间的 Dirichlet 积分）。余项给 $-\int_0^\tau k_\ell$，例如先将 $k_\ell$ 偶延拓并用 Fourier 的 $L^2$ 配对测试区间指示，(522) 保证合法。这就证明 (501)。

分布求导后，对任意正半轴上的光滑紧支测试 $\varphi$（允许在零处非零），
$$
 \lim_n\int_0^\infty\varphi(\epsilon^2 t) C_n^Y(t)\,dt
   = B_\ell\varphi(0)-\int_0^\infty\varphi(u)k_\ell(u)\,du .       \tag{530}
$$
这识别了 (497) 中的全部穿板时间测试。对支撑在充分靠近零的开正时间段内的非零非负测试，极限严格为负。对支撑远离零的测试，(522) 给出按支撑起点指数衰减的积分界。此处的符号是对测试极限的陈述。

## 10. 在原零点差中撤去过渡权

令 $D_\ell^{\rm gap}=\limsup_n|G_n^{\rm prep}-G_\ell^{\rm kin}(0+)|$。由 (430)，它等于 $\limsup_n|A_n(0)-c_\ell|$。令
$$
 T_n^{\rm tail}(\tau)=\int_{\tau/\epsilon^2}^\infty C_n^Y(t)\,dt
                     = A_n(0)-F_n(\tau).
$$
于是
$$
 \boxed{\displaystyle
 \left|\limsup_n\left(\int_R^{R+1}|T_n^{\rm tail}(\tau)|^2d\tau\right)^{1/2}
           -D_\ell^{\rm gap}\right|
 \le C\gamma_\ell^{-1}\|b_A\|^2 e^{-\gamma_\ell R}.}              \tag{531}
$$
证明是在固定的 $[R,R+1]$ 上先用 (501) 撤去 $F_n-F_\ell$，再用 (523) 和三角不等式。这里整个微观尾从所标时刻直接积到无穷，对截断时刻取均方。尾积分内没有缓变权重。按 (309) 同样可以将上限截在 $\exp(C N\log(2N))$。若原差非零，则在实现它的子列上，充分晚的每个固定穿板区间中，尾积分必须在均方上接近同一个非零常数（再取子列固定符号）。不能将 (522) 的指数界直接移到 (531) 中未减常数的微观尾上。

## 11. 当观察时长也随板增长时，只需其倒数附近和更低的频率

对任意 $R_n\to\infty$，还可以一致排除远高于 $1/R_n$ 的频率对直接时间积分的贡献。下面的内层极限允许任意快慢的增长。对每个固定 $L>0$，
$$
 \boxed{\displaystyle
 \lim_{K\to\infty}\limsup_n
 \left\|F_n(R_n r)
    -\int_{|x|\le K/R_n}\frac{\sin(R_n r x)}x\,d\nu_n(x)
          \right\|_{L^2(0,L;dr)}=0 .}                            \tag{532}
$$

* 固定 $0<d<1<H$。在 $|x|>H$ 使用 (529) 的单位区间版，切开长区间后按 $d\tau/R_n$ 累加，二范数至多 $C_L/\sqrt H$。
* 对 $d\le |x|\le H$ 使用宽度 $1/R_n$ 的格子。由 (527) 的无原子极限，最大格质量趋零。否则沿子列格中心收敛，在任意固定小闭邻域内留下正质量。总质量有界，且 $1/|x|\le1/d$，故 (529) 给这一段趋零。
* 对 $K/R_n\le|x|<d$ 取倍频带 $q\le |x|<2q$，最末一段可截短。宽度 $1/R_n$ 的格质量由 (524) 第二行至多 $C(1/R_n+q^2)$，整带质量由第三行至多 $Cq$。故除以 $x$ 后各格变差平方和至多 $C(1/(R_n q)+q)$。按 (529) 取平方根，再用三角不等式对各带求和，至多 $C_L(K^{-1/2}+\sqrt d)$。不出现带数因子。

先撤 $H$ 与 $d$，得到 (532)，并给内层上极限 $C_L/\sqrt K$ 的界。这一步需要 (526) 中的 $x^2$ 收益，单有中心区间的线性质量界不足以证明以上格子估计。

**剩余读数的约束。** 置 $\nu_n^{(R)}(I)=R_n\nu_n(I/R_n)$。由 (524)，任意子列可再取局部弱极限，因为 $\nu_n^{(R)}([-u,u])\le Cu$。每个这样的极限都有偶密度 $p$，满足
$$
 0\le \pi p(x)\le C_{\rm free}\quad\text{几乎处处},\qquad
 F_n(R_n r)\longrightarrow
     \int_{\mathbb R}\frac{\sin(rx)}x p(x)\,dx
                \quad\text{于 }L^2(0,L)\text{，沿该子列}.          \tag{533}
$$
末项按对称频窗的均方极限解释。为核对密度上界，取真实面源 $b_F$ 的双侧平稳谱测度。由 $b_F=\partial^*h_F,\ \|h_F\|^2=1/2$ 及复能量式，对任意 $\Re\zeta>0$，
$$
 0\le\Re\langle b_F,(\zeta+T)^{-1}b_F\rangle_\mu
   \le1/2 .
$$
这里采用首槽共轭的复内积。于是它的谱测度至多为 $dx/(2\pi)$（归一 Poisson 核逼近恒等）。以与 $Y$ 完全相同的两次频率和质量缩放处理，仍有同一上界。取共同子列极限 $\beta$。由 (427)、(433)，对所有固定 $\alpha>0$，$\nu_n^{(R)}$ 与相应面源测度的 Poisson 积分之差趋于 $C_{\rm free}-1/2$，因为物理宽度是 $\alpha\epsilon^2/R_n$。两边的尾由中心线性质量界一致支付。偶测度唯一性给
$p(x)\,dx=\beta+(C_{\rm free}-1/2)dx/\pi$，
特别地没有奇异部分。具体说，常密度 $1/\pi$ 的每个中心 Poisson 积分都是一，故减去所示常密度后可用与 (527) 相同的唯一性。于是每个固定 $K$ 的中心窗可直接取极限，再用 (532) 即得 (533)。

(533) 同时适用于使原板已经达到直流的极晚序列。比如由 (309) 可取 $R_n=\exp(C N\log(2N))$，$C$ 充分大，在 $1\le r\le2$ 上 $F_n(R_n r)-A_n(0)$ 一致趋零。事实上对每个固定 $r>0$ 都如此。若 $A_n(0)\to a_*$ 沿子列成立，则此极晚缩放只能给常密度 $a_*/\pi$，由同一混合界比较全部正宽度 $\alpha\epsilon^2/R_n$ 与零点后用唯一性即得。尚未排除 $a_*\ne c_\ell$，也未将所有中间缩放都等于常密度列为原目标的必要条件。

## 12. 直接代回原浴净热，对所有增长时长给出误差

以 $V_t$ 表示 (1) 的原单位面积响应。设
$$
 W_n(t)=\frac1{2t}\mathbb E_\mu
       \left(\int_0^t Y(X_u)\,du\right)^2
       =\int_0^t(1-u/t)C_n^Y(u)\,du .
$$
下文的 $h_F$ 是第 6 节 $\mathbf h=(h_F,0)$ 的面槽，$\partial$ 沿用原浴梯度。这里可把 (427) 的比较直接放到时间记录中。存在 $\delta_n\to0$，对全部 $t\ge n$ 一致有
$$
 \boxed{\quad |V_t+W_n(t)-C_{\rm free}|
               \le C_\ell\sqrt{n/t}+\delta_n .\quad}              \tag{534}
$$

给出从精确投影撤去 Laplace 权的证明。记 $w,r_0$ 为 (373)、(425) 中按物理时间计的正号对，即 $v_w=(w,\sqrt z\,r_0)$，$\|r_0\|=o(\sqrt n)$。令 $e=d-(h_F-w)$，$l=f_n^\circ-r_0$，则 $\|e\|=o(1)$，$\|l\|\le C_\ell\sqrt n$。面向量上的反演记为 $J=-\Theta$。写
$$
 v_0=(h_F-w,-\sqrt z\,r_0),\qquad v_1=(e,-\sqrt z\,l),\qquad
 R_z=(z+T)^{-1}.
$$
(426) 是 $A_n(z)=\|\mathcal P_+(v_0+v_1)\|^2$。按 (425) 准确展开，
$$
 \begin{aligned}
 \|\mathcal P_+v_0\|^2
   &=\|h_F-w\|^2+z\|r_0\|^2-G_n(z),\\
 \langle\mathcal P_+v_0,v_1\rangle
   &=\langle J\partial R_z b_F-w,e\rangle
       -z\langle\Theta R_z b_F-r_0,l\rangle,\\
 \|\mathcal P_+v_1\|^2
   &=\|(I-J)e/2\|^2+z\|(I-\Theta)l/2\|^2\\
   &\quad+\langle\partial^*J e-z\Theta l,\,
                 R_z(\partial^*e-zl)\rangle .
 \end{aligned}                                                    \tag{535}
$$
这里对 $z>0$ 使用 $\mathcal P_+v=(I-\mathcal J)v/2+\mathcal J X_zR_zX_z^*v$，其中 $\mathcal J=(J,\Theta)$。又 $Jh_F=h_F$，且 $\mathcal P_+v_w=v_w$。进入预解算子的源均为每板多项式，面散度自动均值零。

对每项按 $F(z)=z^2\int_0^\infty e^{-zt}t F_t\,dt$ 读取 $F_t$。常数照抄，$z$ 读为 $1/t$。对配对 $\langle a,R_z b\rangle$ 及其乘 $z,z^2$ 三种情况，分别读取
$$
 \int_0^t(1-u/t)\langle a,P_u b\rangle\,du,\qquad
 t^{-1}\int_0^t\langle a,P_u b\rangle\,du,\qquad
 t^{-1}\langle a,P_t b\rangle .
$$
逐项可由正宽度积分验证，再用唯一性和正时间连续性。特别 $A_n,G_n$ 读为 $W_n,V_t$。

若 $b=\partial^*p$，$v(t)=\int_0^t P_u b\,du$ 满足
$\frac12\partial_t\|v\|^2+\|\partial v\|^2=\langle\partial v,p\rangle$。
故 $\int_0^t\|\partial v\|^2\le t\|p\|^2$，$\|v(t)\|\le\sqrt t\|p\|$，对伴随也成立。于是两槽都是面散度时第一种读数至多为两面向量范数之积（分部成 $v$ 的时间平均）。只有一侧面散度时第二种读数至多为两种范数乘积除 $\sqrt t$，用伴随可任选方向。第三种只需收缩。代入 (535) 后除 $C_{\rm free}-V_t$ 外只需
$$
 C_\ell\left(\left|\|h_F-w\|^2-C_{\rm free}\right|
       +\|e\|+\|e\|^2+\sqrt{n/t}+n/t\right).
$$
这证明 (534)，没有将正实轴上的不等式当成可逐点逆变换的等式。

例如对第 11 节的任一收敛子列，任意固定 $r>0$，
$$
 \boxed{\displaystyle
 V_{R_n r/\epsilon^2}\longrightarrow
 C_{\rm free}-\int_{\mathbb R}
          \frac{1-\cos(rx)}{r x^2}\,p(x)\,dx .}                   \tag{536}
$$
在紧正 $r$ 区间上一致。由 (534) 和平稳方差公式直接取极限，核在零点连续延拓且尾由 (524) 的第三行按倍频可求和。故任意增长时长上的原热响应都只需同一个有界密度，若它是常数 $a_*/\pi$，读数就是 $C_{\rm free}-a_*$。在达到每板 DC 的极晚序列上，仍须证明 $a_*=c_\ell$。

## 13. 固定穿板尺度内，原热的有限记录偏差

还有一个针对真实净热的可独立检验的速率结论。记 $H_*=H_{\alpha=0}$ 为 (257) 的静止解，$E_*,O_*$ 为其偶、奇部分。则
$$
 \begin{aligned}
 t\bar J_1(t)
   &=t G_\ell^{\rm kin}(0+)+\|E_*\|^2-\|O_*\|^2
                         +O_\ell(e^{-\gamma_\ell t}),\\
 \limsup_n
 \left|2V_{2t/\epsilon^2}-V_{t/\epsilon^2}
                 -G_\ell^{\rm kin}(0+)\right|
   &\le C_\ell e^{-\gamma_\ell t}/t\qquad(t\ge1).
 \end{aligned}                                                    \tag{537}
$$
此节 $t$ 为动力学时长。证明中 $H(t)=H_*-U(t)H_*$，由反射条件和零初值。对 $\chi(x)=1/2-x/\ell$，局部输运能量守恒给
$$
 t\bar J_1(t)=\langle\chi,H(t)\rangle+
           \ell^{-1}\int_0^t\langle v,H(r)\rangle\,dr,\qquad
 \ell^{-1}\langle v,H_*\rangle=G_\ell^{\rm kin}(0+).
$$
也可先用 (257) 乘 $\chi$，按 (258) 读边界项，再由 (235)、(259) 的 Laplace 唯一性得到时间式。守恒用 $A1=0$。代 (522) 给出线性项加常数加所示指数余项。由 (235) 的变换，常数恰是 $\partial_\alpha G_\ell^{\rm kin}(0+)$。在 (256) 对 $\alpha$ 取右导数，以两个极小元交叉试探并用其强收敛，得到
$\|E_*\|^2-\|A_-^{-1}v\partial_x E_*\|^2$，即所示常数。用 (233) 相减得第二行。两个记录的组合消去了启动偏差。这里每个 $t$ 先取尺寸极限，不承诺 (537) 第二行可直接用 $t=t_n\to\infty$。

## 14. 有限计算与主线核对

[脚本](../scripts/check_crossing_tail.py)在有限速度网格上分别计算 (521) 和 (500) 的右端，检验端面符号、半因子、穿板体积及宽度项。三维角网格为 $4\times4\times4$ 和 $6\times4\times4$，法向移半格以避免速度恰为零。用动量守恒和宽度 0.25、0.12 的高斯能量核构造四腿差平方阵。对 $\ell=1,6,12$ 和 $\alpha=0,0.01,0.07$，由常系数矩阵指数解两端射入条件，并同时积出体内配对。端面读数直接用两面出射通量。算法为确定性计算，需 NumPy。

[逐组结果](../scripts/round41_crossing_tail.json)的 36 组中两种读数的最大绝对差低于 $2.3\,10^{-16}$。网格与能量平滑改变读数本身。例如 $\ell=12,\alpha=0$ 时较大网格的体读数从约 0.00647 变为 0.00819。这个核对只检验代数与归一化。平滑碰撞矩阵不保证保留所有连续碰撞不变量，未用它测定实际极限或证明微观衰减。未新增微观轨道模拟。

**正确性范围。** (502) 的推导保留实际 Gibbs 分阶、原端面、第一层全部交叉和其后任意多次返回。没有转移全局密度，没有对真实半群加入额外阻尼。指数衰减是齐次输运半群的结论，(501)、(531)、(537) 明确了它能传给原热的范围。(524)、(532)、(534) 分别由真实板估计控制全部频率、增长时长的高频部分和原净热。以上是纸面结果，未运行 Lean 或 CI。

**剩余任务。** 原 (498) 的时间过渡权已可按 (531) 撤去，并且知道固定穿板尺度上的完整返回函数。随尺寸增长的直接时间积分按 (532) 只可能由倒数频率附近及以下留下额外贡献。下一步应检验 (533) 的密度在向更窄窗口过渡时能否改变极晚常数，或直接控制 (531) 的真实剩余尾。固定异温下的[深层储能](ROUND30_HIGH_ENERGY.md) (299) 仍须另证。
