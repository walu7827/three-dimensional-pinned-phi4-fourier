# 第一百零一轮　原板热流的慢漂移

目标是原三维晶格逐板先取直流，再取固定动力学厚度并接到预定电导。

原关口为 [R100 (2502)–(2507)](ROUND100_COMMON_SCALES.md) 的跨尺度累积。

本轮检验真实板是否能维持各尺度同向的小漂移，并直接比较可能传递它的源。

保留实际平衡、两浴面和完整生成元。只将能在整个区间求和的估计代回。

若小的单尺度振幅仍能累积，就记录其适用边界，改测能区分两种机制的量。

最后核对逐板直流与动力学电导之差实际减少了哪项负担。

## 1. 同浴 Hartree 差的一阶系数，包括非等时部分

本节用物理时间 $t$，$D=M^2$，$N=(n+1)D$ 为格点总数。单位参数同 R99。固定板和目标 $\epsilon$，以[原同浴 Hartree 板](ROUND1_CROSSING.md)的 $K_H$ 为参照，$c_i=(K_H^{-1})_{ii}$，$\chi_i=q_i^3-3c_i q_i$。插值势为 $q^\top K_Hq/2+\lambda\sum_i(q_i^4/4-3c_iq_i^2/2)$，$0\le\lambda\le\epsilon$。终点恰为真实板。每个 $\lambda$ 都用自己的平衡 Gibbs 初态；两面 Langevin 摩擦和温度准备不变。这里的一阶指这次有限时间插值在零点的右导数，不能据此将整个动力学尺度响应作一阶截断。

记 $S_t=e^{tA}$，$A=\left(\begin{smallmatrix}0&I\\-K_H&-\Gamma\end{smallmatrix}\right)$，$C=\operatorname{diag}(K_H^{-1},I)$。对只在两面取非零的实向量 $\gamma$，令浴温由 $1$ 变为 $1+d\gamma_a$，$U=(0,I)^\top$ 表示把向量放入动量槽。写
$$
 P_{ia}(t)=(S_t)_{q_i p_a},\quad L_i(t)=\sum_{a\in L}P_{ia}(t)^2,
 \quad R_i(t)=\sum_{a\in R}P_{ia}(t)^2,\quad
 K_i^\gamma(t)=\sum_{a\in F}\gamma_a P_{ia}(t)^2 .                 \tag{2508}
$$
令 $C_{\lambda,d}(t)$ 为真实插值板 $(q,p)$ 的二阶矩，均值由全场反号为零。协方差方程中三次力的插入是 $-\lambda[U\mathbb E_{\lambda,d}(\chi X^\top)+\mathbb E_{\lambda,d}(X\chi^\top)U^\top]$，此处 $X=(q,p)$。余下为 $A C_{\lambda,d}+C_{\lambda,d}A^\top$ 及浴的扩散矩阵。温差导数的初值为零。在 $\lambda=0$，$\partial_d C_{0,d}(t)|_0=V(t)=2\int_0^t S_s U\operatorname{diag}(\gamma)U^\top S_s^\top ds$。Gaussian 配对准确给
$$
 \partial_d \mathbb E_{0,d}(\chi_i X_j)|_0=3V_{q_i q_i}(t)C_{q_i j},
 \qquad \partial_t V_{q_i q_i}(t)=2K_i^\gamma(t).                  \tag{2509}
$$
不只是等时初态需要配对。第一式中的 $3c_i\partial_d C_{q_i j}$ 与 Hartree 已精确相消。

具体地，对每个 $\lambda$ 先对 $d$ 在零点求导再解协方差方程。插入项的温度响应可由 $\int_0^t\langle \sum_{a}\gamma_a(p_a^2-1),P_s^\lambda(\chi_i X_j)\rangle_{\mu_\lambda}ds$ 读取。固定板、固定终时，该式在 $\lambda\downarrow0$ 连续：共同 Brownian 驱动下在有界能量区有常微分方程稳定性，平衡边缘和有限时能量停时给一致可积。具体地所有插值势均强凸，$e^{bH_\lambda}$ 在同浴生成元下至多增长 $C_{n,b}e^{bH_\lambda}$（固定 $0<b<1$）；初态可耦合收敛，由 Gaussian 可积控制位置密度。取停时去掉紧区后用较高矩作 Cauchy。故差协方差除以 $\lambda$ 真收敛到 (2509) 决定的量。无需先对稳态或尺寸极限求导。

置 $D_1(t)=3\operatorname{diag}V_{q_i q_i}(t)$，$H_1(t)=\operatorname{diag}(-K_H^{-1}D_1(t)K_H^{-1},0)$。上段混合响应 $M(t)=\partial_{\lambda+}\partial_d C_{\lambda,d}(t)|_{0,0}$ 满足
$$
 M'=AM+MA^\top-(AH_1+H_1A^\top),\quad M(0)=0,\qquad
 M(t)=H_1(t)-\int_0^t S_{t-s}H_1'(s)S_{t-s}^\top ds .             \tag{2510}
$$
$H_1$ 的动量块为零。由平衡反演 $(S_t)_{pq}K_H^{-1}=-(S_t)_{qp}^\top$，读单点得到 $M_{p_b p_b}(t)=6\sum_i\int_0^t P_{ib}(t-s)^2 K_i^\gamma(s)ds$。这一步包含全部非等时传播和两个真实自由面。

记 $W_\lambda^{\rm ph}(t)=W_\lambda(t/n)$ 为 [R99 (2464)](ROUND99_DELAYED_HEAT.md) 的跨面三角读数。只升左浴温时，右侧动量平方和除 $D$ 的线性响应为 $\int_0^t c_{LR}^\lambda(s)ds$，初始真实平衡中的源为 $\sum_{a\in L}(p_a^2-1)$。对原净热用 $\gamma=\eta/2$，读出向内热差的一半。由 (2510) 得到两个**完整**的一阶系数：
$$
 \begin{aligned}
 A_{LR}(t)&=\partial_{\lambda+} W_\lambda^{\rm ph}(t)|_0
 =\frac{6}{Dt}\sum_i\int_{s+u\le t} L_i(s)R_i(u)\,ds\,du,\\
 A_Y(t)&=\partial_{\lambda+}(V_t^H-V_t^\lambda)|_0
 =\frac{3}{2Dt}\sum_i\int_{s+u\le t}
              [L_i(s)-R_i(s)][L_i(u)-R_i(u)]\,ds\,du .
 \end{aligned}                                                       \tag{2511}
$$
所有时间非负。第一式非负，第二式保留符号。在 $t=\tau n$ 仍可直接用 (2511)，包括两面前沿相遇以后的所有项。净热式与 [R1 (2) 后的卷积导数](ROUND1_CROSSING.md) 一致。这里新增的是相反单面的一阶正核、对真实温度准备的直接推导，以及下一节全部晚时尺度的绝对删除。它也给出 [R98 (2459)](ROUND98_FACE_RETURN.md) 单列静态储能后所需的完整净热导数；并没有说明在 $\epsilon^2 n\to\ell$ 时所有二次及更高插入较小。

## 2. 直接从全部晚时漂移去掉完整谐传播和一次非线性插入

先不付逐板谐谱隙。有限板 $A$ 稳定：虚轴本征模的面动量由能量恒等式为零；非零频率时自由面及向内逐层的方程迫使本征向量全零，零频率由 pinning 排除。$A C+C A^\top=-2U\Gamma U^\top$ 及 $A^\top C^{-1}+C^{-1}A=-2U\Gamma U^\top$ 给出
$$
 2\int_0^\infty [L_i(t)+R_i(t)]\,dt=c_i,\qquad
 0\le t A_{LR}(t)\le\frac{3}{8D}\sum_i c_i^2,\qquad
 t|A_Y(t)|\le\frac{3}{8D}\sum_i c_i^2 .                           \tag{2512}
$$
第一上界将正的三角形放进全象限，用 $ab\le(a+b)^2/4$；第二个直接用 $|L-R|\le L+R$。$c_i$ 一致有界。特别 $tA_{LR}(t)$ 随 $t$ 单调，整个一次插入的响应没有可跨无限多对数时间累积的常数尾。

对谐板完整的跨面相关，记 $U_L,U_R$ 为两面动量嵌入。Gaussian 公式给 $c^H_{LR}(t)=2D^{-1}\|U_R^\top S_t U_L\|_{\rm HS}^2\ge0$。把 $t=u+s$，在两个时间上分别使用上面的观测与扩散恒等式，有
$$
 \int_0^\infty t c^H_{LR}(t)\,dt=
 \frac{2}{D}\operatorname{Tr}\!\left[
  \left(\int_0^\infty S_u^\top U_RU_R^\top S_u du\right)
  \left(\int_0^\infty S_s U_LU_L^\top S_s^\top ds\right)\right]
 \le \frac{N}{D}.                                                   \tag{2513}
$$
两个正因子分别小于等于 $C^{-1}/2$、$C/2$，相空间维数为 $2N$。这对完整三维自由板成立，包括极慢的谐模。

取 $d_j=a\varphi^j$、$a=\delta^{-2}/k$ 及 R99 的终点 $J$。在 (2466) 的线性四端点组合上分别作用于 $W^H$、$A_{LR}(n\,\cdot)$，称为 $C_j^H,C_j^{(1)}$。对第一项由 (2469) 的非负三角形及有界覆盖，第二项由 (2512) 逐端点计费，得到
$$
 \sum_{j=0}^{J-1}|C_j^H|\le C/a,\qquad
 |C_j^{(1)}|\le C/d_j,\qquad \sum_{j=0}^{J-1}|C_j^{(1)}|\le C/a.
 \tag{2514}
$$
于是原模型中**每个尺度**的谐项和一次插入可各自作绝对值删除。可在真实 Gibbs 下直接测剩余量，不必取差分导数。以 $\gamma={\bf1}_L$，令 $T_\lambda(s)=\partial_d\mathbb E_{\lambda,d}(\chi X^\top)|_{d=0}$，由第 1 节的真实相关定义。令 $A_R=U_RU_R^\top$ 在下式中仅表示读动量的矩阵。精确剩余为
$$
 W_\epsilon^{\rm ph}(t)-W_H^{\rm ph}(t)-\epsilon A_{LR}(t)
 =-\frac{\epsilon}{Dt}\int_{s+u\le t}
 \operatorname{Tr}\{A_R S_u[U(T_\epsilon-T_0)(s)
                 +(T_\epsilon-T_0)(s)^\top U^\top]S_u^\top\}\,ds\,du .
 \tag{2515}
$$
这是从真实协方差方程直接相减，无未知精确逆。真实温差导数 $T_\epsilon$ 包含轨道与平衡的全部变化，不能把它换成 Gaussian 配对。由 (2468)、(2514)，在 (2515) 上作几何端点和后除 $\sqrt5$ 即得 $G-g_p+o(1)$。这一步不会将 $\partial_\lambda$ 与逐板 DC 互换，也没有以谐直流代替预定碰撞算子。

## 3. 哪些真实传输还能携带这个差额

还可以在原轨道上作正的分解，排除未贯穿板的局部储能和同面返回。下面只在确定的原轨道上分配已经发生的键热流，不对生成元加入随机跳跃。所有 $t,s$ 在构造中是物理时间。以 $E_x$ 表示本点动能、格点势能及相邻每根键势能的一半，对有向键置
$$
 I_{xy}=-(p_x+p_y)(q_y-q_x)/2=-I_{yx}.
 \quad dE_x=-\sum_{y\sim x}I_{xy}\,dt+dQ_x^{\rm bath}.           \tag{2516}
$$
自由面按其实际邻点，横向绕圈；此处 $M\ge3$。局部能量守恒也是[Maes、Netočný 与 Verschuere 的局部热流公式 (3.3)–(3.5)](https://fys.kuleuven.be/english/staff/christ/files/pdf/pub/2003/dircur-work.pdf)所用的出发点；以下估计针对本板。把两层浴面外壳留作外界，取法向层 $1,\ldots,n-1$ 为内部。左、右进出口为紧邻两浴面的真实内部键；它们的通量是连续的，不需要对浴的白噪声热作正负变差分解。由 (2516)，物理时间段上左面浴热与左口向内通量的差就是左层储能变化，右面同理。

将内部划为 $P$ 个连通小块。对相邻块 $C,B$ 求所有跨块有向键流的和 $I_{CB}$，保留横向键；两口可按各块分别读。对一段观测窗 $I$，置
$$
 H_C=\sum_{x\in C} E_x,\qquad
 m_C(t)=1+H_C(t)-\min_{s\in I}H_C(s),\qquad
 a_{CB}(t)=[I_{CB}(t)]_+/m_C(t).                                  \tag{2517}
$$
$m_C$ 是本段选的库存基准，块的能量变化完全不变。允许用全段记录求最小值；这不是在线预报。对于出口同样用向外流的正部除 $m_C$，从外界到块则以正的向内键流实际注入。在固定轨道的有限时间内系数连续有界且 $m_C\ge1$。给三类能量分别作线性方程。初始类的初值为 $m_C(\inf I)$，左、右输入类从零开始，各取其所属进口。每类按 $a_{CB}$ 送出其在 $C$ 的现有质量乘相应速率。该有限方程保持非负，由 (2516) 和唯一性，三类总和在每块恰为 $m_C(t)$。

记 $T_{LR},T_{RL}$ 为本段中从一口进入、最终在另一口流出的两类能量，以 $Z_I=(T_{LR}-T_{RL})/(M\sqrt n)$ 记净贯穿量。作用时间有真正的先后次序：将保留在一块的对角系数用指数积分因子解出，再逐次代入非负的入项，每个路径积分都在严格次序的时间单形上；有限段速率有界保证级数收敛。回到原口的质量在该口的净热中准确相消。令 $F_L,F_R$ 为两口向内的积分通量。左口账为 $F_L=T_{LR}-T_{RL}+m^{L}_{\rm final}-m^0_{\rm exit,L}$，右口类似。因此
$$
 |F_L-M\sqrt n Z_I|+|F_R+M\sqrt n Z_I|
       \le\sum_C[m_C(\inf I)+m_C(\sup I)] .                         \tag{2518}
$$
曾返回某块、随后仍能贯穿的路径保留其全部权重；这一步只删掉实际返回同一口的整次传输。$Z_I$ 是指定分配规则的轨道函数，不能将其标签解释为可以辨认的单个声子。

## 4. 在所有迟延上同时支付分块的库存

以下 $d$ 表示窗的穿板时长，物理时长 $nd$。有与块数、体积无关的 $C$，使任一固定分块满足
$$
 \|Y_L(I)-Z_I\|_2+\|Y_R(I)+Z_I\|_2
   \le C\!\left[1+\min\{\sqrt N,\sqrt{P L}\}\right],
 \qquad L=\log(2+N(1+nd)).
 \tag{2519}
$$
首先，任一块体积 $v$，对 $|s|\le1/2$ 用 $H-sH_C$ 作静态势。各动能、格点势和键势的系数保留至少一半，故在相空间一致强凸、中心反号对称。真实及倾斜 Gibbs 的坐标固定阶矩一致有界（强凸 Poincaré 或对线性函数的指数矩）。$\nabla H_C$ 只涉及块及其一层邻点，它的平方期望至多 $Cv$，含 $\epsilon^2 q_x^6$ 和边界处的半键项。所以倾斜方差至多 $Cv$。对对数配分函数两次积分得 $\log\mathbb E e^{s(H_C-\mu H_C)}\le C v s^2$。两个外壳在各端点的储能变化归一化后亦据此为 $O(1)$。

为处理整个窗的极值，取物理网格间距至多 $N^{-2}$，末段可以更短。静态尾和并合给格点最大偏差的二范数至多 $C(\sqrt{v L}+L)$，因为网格数至多 $2+nd N^2$，其对数至多 $C L$。在每个小段内，内部块没有直接浴噪声，变化不超过 $\int\sum_{\partial C}|I_{xy}|ds$。对 $p\ge2$，单根键流的 $L^p$ 范数至多 $Cp$，由动量和位置的次高斯界。取 $p=\max(2,\log(2+nd N^2))$，所有小段的这一变差的最大值在二范数下至多 $C N^{-2}v p\le C L$。故 (2518) 的归一化库存至多 $C(\sqrt{P L}+PL/\sqrt N)$。另有 $m_C\le1+H_C$，按两端总能量直接计费至多 $C\sqrt N$。当 $PL\le N$ 取前一界，反之取后一界，即得 (2519)。此处使用真正的三维横截面体积 $N=(n+1)M^2$。

现取 (2466) 的两个长度 $\varphi d_j$、中空 $d_j$ 的观测窗 $I_j^1,I_j^2$。在 $d_j<Nk^2$ 时将内部三方向各近似等分，使总块数 $P_0\asymp a/[k^2\log(2+n)]$（取立方根的整数部分，充分大板时趋于无穷）。从第一个 $d_j\ge Nk^2$ 起，**每个真实格点单独一块**。对最初一段 $L\le C\log n$，对其余段用 $\sqrt N$。几何级数直接给
$$
 \sum_j d_j^{-1/2}\big[1+\min\{\sqrt N,\sqrt{P_j L_j}\}\big]
     \le C/k .                                                       \tag{2520}
$$
若截止落在区间外，只取非空部分。依 (2471) 附近的正反向浴鞅界，$\|Y_\sigma(I)\|_2\le C\sqrt{d_j}$，故这些 $Z_I/\sqrt{d_j}$ 也一致有界。对两个槽分别用 Cauchy，恢复原电导：
$$
 G-g_p=\frac1{\sqrt5}\sum_{j=0}^{J-1}
       \frac{\mathbb E\!\left[ Z_{I_j^1}Z_{I_j^2}\right]}{d_j}
       +O(k^{-1})+O_m(n^{-m}).                                     \tag{2521}
$$
这里 (2468) 的 $a^{-1}+\delta+a\delta^2=O(k^{-1})$。因 (2514)，若在每项再减去 $C_j^H+\epsilon C_j^{(1)}$，总误差只多 $C(1+\epsilon)/a$，而这两个参照量有明确的有限谐板读法。最初只有 $O(\log n)$ 个几何尺度需要分块，其余都可以只读逐格点、按时间先后完成的跨板传输。即使每段内部存在很大的循环或两口均有很大的同面返回，这些量均未进入 (2521) 的带号项。尚未证明两个相隔时窗中贯穿方向与大小的相关在求和后消失。

### 4.1 哪一种贯穿方向的记忆仍需检验

对同一记录反转时间和动量，$m_C^{\rm rev}(T-t)=m_C(t)$，所有通量取反。正分配有一个有用的检验。令 $U(t,s)$ 为内部标签的传播矩阵（列为出发块，两个出口都吸收），$D_m(t)=\operatorname{diag}m(t)$。反向传播满足
$$
 U^{\rm rev}(T-s,T-t)
       =D_m(s)U(t,s)^\top D_m(t)^{-1}.                              \tag{2522}
$$
对右端在 $s$ 求导；非对角元由 $a_{BC}m_B=[I_{BC}]_+$，对角项由 $m_C'$ 的连续性方程给出，包含外界注入。起点矩阵为单位阵。将 (2522) 放入从注入时刻至退出时刻的两重正积分，正向的 $T_{LR}$ 恰为反向的 $T_{RL}$，故 $Z_I$ 为时间反演奇读数。

对左、右镜像对称的分块（整数分块可取对称端距），$Z$ 也随镜像变号。事实上时间反演已保证平衡时均值为零。设 $v_j(x)=\mathbb E[Z_{[0,\varphi d_j]}\mid X_0=x]/\sqrt{\varphi d_j}$，$P_d$ 恢复为穿板时钟的真实半群。由平衡反演和两段间的 Markov 性，
$$
 \frac{\mathbb E[ Z_{I_j^1}Z_{I_j^2}]}{d_j}
 =-\varphi\langle\Theta v_j,P_{d_j}v_j\rangle
 =\frac1{d_j}\mathbb E\!\left[|Z_{I_j^1}Z_{I_j^2}|
       ({\bf1}_{\rm 同向}-{\bf1}_{\rm 反向})\right] .                \tag{2523}
$$
同向和反向按两段的净贯穿方向划分，有一段为零时乘积为零。两个正量可能都大；原关口只问它们的**差**。条件期待是在真实板状态上作，不能以两个独立平衡状态代替间隔 $d_j$ 的传播。

### 4.2 可从哪些记录中删掉共同方向

还能排除单段净贯穿特别弱的全部记录，不损失随尺度增长的总误差控制。令 $U_j=Z_{I_j^1}/\sqrt{d_j},V_j=Z_{I_j^2}/\sqrt{d_j}$。取 $\beta_j=[k(1+j)^2]^{-1}$，删去 $\min(|U_j|,|V_j|)<\beta_j$ 的记录，因 (2519)–(2520) 与浴二矩给 $\mathbb E|U_j|+\mathbb E|V_j|\le C$，其全尺度绝对费用至多 $C\sum\beta_j\le C/k$。很强的单段记录也可一并删去。具体地，上述静态倾斜与小段并合给 (2519) 的同一界在固定四范数下仍成立；把最大值证明中的 $p$ 取 $\max(4,\log(2+ndN^2))$，两壳端点照样控制。真实浴鞅四矩界于是给 $\|U_j\|_4+\|V_j\|_4\le C$。阈值 $b_j=\sqrt{k}(1+j)$ 以上任一槽由 Hölder 和 Markov 不等式给 $\mathbb E|U_jV_j|{\bf1}_{\max(|U_j|,|V_j|)>b_j}\le C/b_j^2$。所以 (2523) 成对读数可同时只取
$$
       [k(1+j)^2]^{-1}\le |U_j|,|V_j|\le\sqrt k(1+j),
 \quad
 \sum_j \mathbb E\!\left[|U_jV_j|{\bf1}_{\rm 删除}\right]\le C/k .
 \tag{2524}
$$
尤其零贯穿及孤立极大传输均不能单独留下非消失差额。中间记录的方向记忆仍可能很弱而遍布许多尺度。

## 5. 直接核对的一处早期归一化

[R24 (212)](ROUND24_DRESSED.md) 定义 $\mathcal F(Z)=n\int[Z(r),P_{n(B-r)}\sigma]dr$，因此对 $(\partial_r-nL)Z$ 分部后右端也必须乘 $n$。已在原处改正。用于 (213) 时两边除以 $n$，保留的端点配对由 $\|\sigma\|=O((n+1)^{-1/2})$ 及 $H^1$ 迹界趋零；用于 (221) 的两端均准确为零。(212) 的范数上界未改。[R41 (503)](ROUND41_CROSSING_TAIL.md) 在右端 $D_n$ 中已放入 $n$，其分部式无需二次改动。这项订正与第⑥行的新增估计分开记账，不据此声称已重新审核前五行。

## 6. 在实际非线性强度删除整项位置方差反馈

(2514) 控制一次插入。下面在 $\lambda=\epsilon$ 的原板上直接删除一整类反馈，包括其任意多次真实演化。令 $C_q=\mathbb E_\mu qq^\top$、$c_i^\mu=(C_q)_{ii}$、$K_*=C_q^{-1}$。定义
$$
 H_{ij}^{(4)}=\mathbb E_\mu q_i^3q_j-3c_i^\mu (C_q)_{ij},
 \qquad R=H^{(4)}C_q^{-1},\qquad
 g_i(q)=q_i^3-3c_i^\mu q_i-(Rq)_i .
 \tag{2525}
$$
真实 Gibbs 分部给 $(K_0+3\epsilon\operatorname{diag}c^\mu+\epsilon R)C_q=I$。所以真实力严格等于 $K_*q+\epsilon g(q)$，并且 $\mathbb E_\mu[gq^\top]=0$。$K_*$ 只用作解二阶矩方程的线性矩阵；它不是替换微观板的碰撞算子或改变了自洽 Hartree 的定义。强凸性给 $C_q\le CI$，反向界由 $\mathbb E[(v\cdot\nabla V)(v\cdot q)]=1$、$\mathbb E(v\cdot\nabla V)^2=\mathbb E v^\top V''v\le C$ 对单位 $v$ 得到。因此 $C_q^{\pm1}$ 一致有界。$R$ 也有一致算子界：对 $v\cdot q^{\circ3}$ 用 Poincaré 和一致四矩可知其方差至多 $C|v|^2$，再对 $H^{(4)}$ 用 Cauchy。

左侧浴升温，设 $v_i(s)=\partial_d\mathbb E_{\epsilon,d}q_i(s)^2|_0$，用 $\Sigma=\operatorname{diag}(C_q,I)$ 记真实等时协方差。置 $X=(q,p)$，定义可按原轨道读取的多项式及其响应
$$
 F_{ij}= g_i(q)X_j-3\Sigma_{q_i j}(q_i^2-c_i^\mu),\qquad
 T_{ij}(s)=\int_0^s
 \langle S_L,P_b^\epsilon F_{ij}\rangle_\mu db,\quad
 S_L=\sum_{a\in L}(p_a^2-1).
 \tag{2526}
$$
本段的 $P_b^\epsilon$ 用物理时间。实际 $\partial_d\mathbb E(g_iX_j)=T_{ij}+3 v_i\Sigma_{q_i j}$。等价地，$T$ 是四点连通累积量 $\operatorname{cum}(q_i,q_i,q_i,X_j)$ 的温差导数，减去 $R$ 乘 $\operatorname{Cov}(q,X_j)$ 的温差导数。这个静态修正不能省略。特别当 $X_j=p_j$，$F_{ij}=g_i p_j$ 在真实 Gibbs 中为纯四阶：因动量独立，和低阶配对后最多留下 $g_i$ 对一次位置的配对，恰为零（其余由总奇偶性）。对 $X_j=q_j$ 未作相同断言。

有一个对全部时间和层均有效的估计：
$$
          |v_i(s)|\le C\sqrt{s} .                                   \tag{2527}
$$
先用平衡反演把 $\|\int_0^s(P_b^\epsilon)^*S_L\,db\|_2$ 界为 $CM\sqrt{s}$。具体地，条件期待的范数至多实际时间积分的二范数。对左层动能 $\sum_{a\in L}p_a^2/2$ 使用正、反鞅，相加消去 Hamilton 项和两端值，剩下 $2\int S_L$；每个鞅的二阶矩为 $2Ds$。然后使用横向平移，把 $q_i^2$ 换成同层 $M^{-2}\sum_x q_{l,x}^2$，其方差由真实 Poincaré 至多 $C/M^2$。这样才消掉了面长 $M$，单点 Cauchy 界不足以在全部中窗使用。

令 $S_t^*{}_{\rm lin}$ 表示由 $K_*$ 取代 $K_H$ 得到的线性传播（以下简记 $E_t$，星号不表示伴随）。按 (2510) 的分部，把 $3v_i\Sigma_{q_i j}$ 的温差反馈**全部**代入 $W_\epsilon^{\rm ph}$。它的贡献和上界为
$$
 W_{\rm var}(t)=\frac{3\epsilon}{Dt}\int_0^t\sum_{i,b\in R_{\rm face}}
   (E_u)_{q_i p_b}^2 v_i(t-u)\,du,\qquad
 |W_{\rm var}(nd)|\le C\epsilon (n+1)/\sqrt{nd}
                         \le C_\ell/\sqrt d .                       \tag{2528}
$$
这里的 $R_{\rm face}$ 指右面而非矩阵 $R$。被积项源于动量块先对 $v_i'$ 的卷积，再对观测时长积分；$v_i(0)=0$。与 (2512) 同样的正 Gram 不等式给 $2\int_0^t\sum_b(E_u)_{q_i p_b}^2du\le c_i^\mu$。即使这个辅助矩阵有不受浴作用的模，有限时半正定余项也仅改善上界。其谐跨面响应满足 (2513) 的不等式，方法是先对有限观测和扩散 Gram 积分，再取单调极限，不需要其独立的 NESS 定理。

对任一物理时间函数 $h$，用 $\mathcal B_j h=\varphi^3 h(nd_{j+3})-2\varphi^2h(nd_{j+2})+h(nd_j)$。写
$$
 H_T(t)=-\frac{\epsilon}{Dt}\int_{s+u\le t}
 \operatorname{Tr}\{U_RU_R^\top E_u[UT(s)+T(s)^\top U^\top]E_u^\top\}\,ds\,du .
 \quad
 G-g_p=\frac1{\sqrt5}\sum_{j<J}\mathcal B_j H_T
              +O_\ell(a^{-1/2}+k^{-1})+O_m(n^{-m}).                 \tag{2529}
$$
由原协方差方程，$W_\epsilon^{\rm ph}$ 恰为该线性板读数、$W_{\rm var}$ 和 $H_T$ 的和。原线性板迟延项的绝对和如 (2514)，而 $\sum|\mathcal B_j W_{\rm var}|\le C_\ell/\sqrt a$。因此未计价的晚时漂移不能来自平均方差随左浴升温而变化的部分，不论这项方差自身经历多少次非线性返回。这是直接对真实模型作的删除。

在几乎全部对数尺度，位置槽还可只留非对称的力响应。记 $T_q,T_p$ 为 (2526) 的两块，$D_s=(T_q C_q^{-1}+C_q^{-1}T_q^\top)/2$，$D_a=T_q C_q^{-1}-D_s$。有
$$
 \|D_s(s)\|_{\rm op}\le C M\sqrt s,\qquad
 |H_{D_s}(nd)|\le C_\ell M/\sqrt d,\qquad
 \sum_{d_j\ge M^2 k^2}|\mathcal B_j H_{D_s}|\le C_\ell/k.          \tag{2530}
$$
$H_{D_s}$ 取 $T=(D_s C_q,0)$。为证第一界，任意单位向量 $v$ 的 $\|v^\top g\|_4\le C$。具体地，对中心化 $f=v^\top g$ 用 Poincaré，再对 $f^2$ 用同一不等式，$\mathbb E f^4\le(\mathbb E f^2)^2+C(\mathbb E f^4)^{1/2}(\mathbb E|\nabla f|^4)^{1/2}$。最后的梯度四矩由 $\|R\|\le C$、$\sum v_i^2=1$ 和单点八矩一致控制。故 $\|v^\top F_q w\|_2\le C$，第一项使用 $w^\top q$ 的四矩，第二项的系数向量 $v_i(C_q w)_i$ 平方和有界且中心化的平方和由 Poincaré 控制。再用 (2527) 证明的 $CM\sqrt s$ 源范数。对称性允许用 (2510) 的矩阵版，时间积分后的动量读取为 $\epsilon/(Dt)$ 乘 $\int\operatorname{Tr}[P(u)^\top D_s(t-u)P(u)]du$，这里 $P(u)=(E_u)_{q,p_{R_{\rm face}}}$。取算子范数乘其列平方和，按 (2528) 的 Gram 界即得。最后取几何尾。

因此 $d_j\ge M^2 k^2$ 后，(2529) 中只需保留 $(D_a C_q,T_p)$。前者是力对位置响应偏离对称刚度的部分，后者为明确的纯四阶混合动量源。较早的 $O(\log n)$ 个尺度仍要保留 $D_s$；没有把它们的贡献默认为零。这个删除保留原逐板 DC 的取限顺序。

### 6.1 用矩阵的时间增量删去剩下的对称位置槽

(2530) 的 $M$ 来自对每个时刻先取算子范数。保留整个正的观测矩阵，可以连最初这些尺度也一起处理。第一步是对真实 Gibbs、任意实矩阵 $Z$ 证明
$$
 \left\|\sum_{ij}Z_{ij}(F_q)_{ij}\right\|_2\le C\|Z\|_{\rm HS},
 \qquad
 \|D_s(t)-D_s(s)\|_{\rm HS}\le C M\min\{|t-s|,\sqrt{|t-s|}\}.
 \tag{2531}
$$
第一项中的 $g^\top Zq$ 已由 (2525) 居中。其梯度为
$\operatorname{diag}(3q_i^2-3c_i^\mu)Zq-R^\top Zq+Z^\top g$。第一部分的期望平方和用每行 $Z_iq$ 的四矩至多 $C|Z_i|^4$ 及 $q_i$ 八矩，后两项用 $\|R\|\le C$、$\operatorname{Cov}(q),\operatorname{Cov}(g)\le CI$。由 Poincaré 即得所需界。所减去的中心平方项系数为 $\sum_j Z_{ij}(C_q)_{ij}$，平方和至多 $C\|Z\|_{\rm HS}^2$。对于第二式，对 $\int_s^t (P_b^\epsilon)^* S_L db$ 用半群收缩及 (2527) 中的鞅界，或直接用 $\|S_L\|\le CM$，再对 $\|Z\|_{\rm HS}=1$ 对偶。左右乘 $C_q^{-1}$ 及取对称部分只付固定因子。

第二步，对 $B(u)=P(u)P(u)^\top\ge0$ 保留正定次序。对任意互不相交的时间段 $I_j\subset[0,t]$，写 $B(I_j)=\int_{I_j}B(u)du$。扩散 Gram 的上界给
$$
 0\le\sum_j B(I_j)\le C_q/2,\qquad
 \sum_j\|B(I_j)\|_{\rm HS}^2\le C N .                               \tag{2532}
$$
后一式由 $\operatorname{Tr}B(I_j)^2\le\|C_q/2\|_{\rm op}\operatorname{Tr}B(I_j)$。这一步同时使用三个空间方向，没有把每个横模的最坏响应相加。

用二进时间网的分段常值逐次逼近 $D_s(t-u)$。第零层只读一个值，由 (2531)、(2532) 对整个区间的配对至多 $CM\sqrt{Nt}$。第 $h$ 次加细改变至多 $2^h$ 个小段，令 $\Delta=t/2^{h}$，则由 (2531)、(2532) 及 Cauchy，该层的绝对费用之和至多 $CM\min(\Delta,\sqrt\Delta)\sqrt{2^h N}$ 乘固定常数。$\Delta\ge1$ 时每层至多 $CM\sqrt{Nt}$，共有 $O(1+\log(2+t))$ 层；$\Delta<1$ 时另有可求和的 $\sqrt\Delta$。有限板上一致逼近，乘正矩阵测度作迹积分可过极限。故前节保留的最后一批对称项也可删除：
$$
 |H_{D_s}(nd)|\le C\epsilon\,\frac{1+\log(2+nd)}{\sqrt d},
 \qquad
 \sum_{j<J}|\mathcal B_jH_{D_s}|
 \le C\epsilon\,\frac{1+\log(2+na)}{\sqrt a}=o(1).                 \tag{2533}
$$
对数和按 $d_j=a\varphi^j$ 加权几何求和，最晚时刻的对数不乘前端的误差。(2533) 对最初的 $O(\log n)$ 个尺度同样成立，确实加强了 (2530)。

因此用 $\widetilde T=(D_a C_q,T_p)$ 在 (2529) 中完全代替 $T$，
$$
 \boxed{\displaystyle
 G-g_p=\frac1{\sqrt5}\sum_{j<J}\mathcal B_j H_{\widetilde T}
   +O_\ell\!\left(k^{-1}+a^{-1/2}+
        \epsilon[1+\log(2+na)]/\sqrt a\right)+O_m(n^{-m}).}         \tag{2534}
$$
现在真实热响应中的**任意对称刚度变化**（在 (2525) 的真实协方差坐标下定义）都不会产生未付的跨尺度漂移。唯一留下的两个矩阵槽是非对称的连通力—位置响应和纯四阶的力—动量响应。两者共同通过原来的带号读取；还没有证明合计为零。这个结论未假设真实温差导数的体积一致平稳范数，也不把对称项的删除误用于反对称项。

### 6.2 纯四阶动量槽中的全时间导数也能删除

在 (2529) 的协方差方程里，动量块本来就只取 $T_p+T_p^\top$。对任一实对称测试矩阵 $Z$，记 $A_0=3\operatorname{diag}c^\mu+R$。由 (2525) 有 $A_0=(K_*-K_0)/\epsilon$ 对称。定义
$$
 U_Z(q)=\tfrac14(q^{\circ3})^\top Zq-\tfrac12 q^\top A_0Zq,\quad
 L_{ij}=q_i p_j-q_j p_i,\quad
 \Omega_Z=\tfrac38\sum_{ij}Z_{ij}(q_i^2-q_j^2)L_{ij}
           -\tfrac14\sum_{ij}[A_0,Z]_{ij}L_{ij}.                    \tag{2535}
$$
直接对 $U_Z$ 求时间导数再交换 $i,j$，得到 **原轨道上的等式** $g(q)^\top Zp=L_\epsilon U_Z+\Omega_Z$，$L_\epsilon$ 为物理生成元。$U_Z$ 与噪声动量无关，沿轨道只有普通时间导数。$\Omega_I=0$；任意对角 $Z$ 的第一项也精确为零。非局部矩阵 $R$ 的交换子必须保留。

记 $T_\Omega$ 为对称矩阵，$\operatorname{Tr}(ZT_\Omega(s))=\int_0^s\langle S_L,P_b^\epsilon\Omega_Z\rangle_\mu db$。导数部分的响应为 $\langle S_L,P_s^\epsilon U_Z\rangle_\mu$，因为起点的纯位置量与 $S_L$ 正交。记其从 $0$ 到 $s$ 的积分矩阵为 $J(s)$。有
$$
 \|U_Z-\mu U_Z\|_2\le C\|Z\|_{\rm HS},\qquad
 \|J(t)-J(s)\|_{\rm HS}\le C M\min(|t-s|,\sqrt{|t-s|}).            \tag{2536}
$$
第一界由位置 Poincaré：梯度的三次项是 $3\operatorname{diag}(q_i^2)Zq$ 和 $Z q^{\circ3}$ 的线性组合，分别用 (2531) 的逐行四矩及 $\operatorname{Cov}(q^{\circ3})\le CI$；二次项用 $\|A_0\|\le C$ 及 $C_q\le CI$。第二界再次把 (2527) 的时间积分源作用于 $U_Z$，没有对 $J$ 预设平稳极限。

令 $B_p(u)=(U_R^\top E_u U)^\top(U_R^\top E_u U)$。它是正矩阵，由能量耗散的观测 Gram 有 $\int_0^\infty B_p(u)du\le I/2$。在 (2529) 把动量槽换成 $L_\epsilon U_Z$ 所对应部分，先积分 $s$，正得到 $-2\epsilon/(Dt)$ 乘 $\int_0^t\operatorname{Tr}[B_p(u)J(t-u)]du$。用 (2532) 的二进证明和 (2536)，其全部迟延系数的绝对值和同样至多 $C\epsilon[1+\log(2+na)]/\sqrt a$。故 (2534) 可再加强为
$$
 G-g_p=\frac1{\sqrt5}\sum_{j<J}\mathcal B_j H_{(D_a C_q,T_\Omega)}
     +O_\ell\!\left(k^{-1}+
       [1+\epsilon(1+\log(2+na))]/\sqrt a\right)+O_m(n^{-m}).
 \tag{2537}
$$
在原三维对象上，局部方差反馈、全部对称刚度反馈和动量槽的配置势全导数合计都无晚时漂移。剩余的动量测量只用相异格点的 $L_{ij}$，以及非线性曲率差和真实静态交换子。$\Omega_Z$ 单独未必仍为纯四阶；纯四阶是删除导数前 $g_i p_j$ 的性质。两种剩余响应都含原轨道上的全部多次回返，不能从指标反对称推断其期望或总和消失。

### 6.3 用原力方程消去最后的纯位置测量

对实反对称矩阵 $Z$，Frobenius 测试 $\langle Z,D_a\rangle_{\rm HS}$ 恰是 $g^\top Z K_*q$ 的左浴温度响应。(2526) 中的 $3\operatorname{diag}v\,C_q$ 右乘 $C_q^{-1}$ 后与 $Z$ 正交。又因 $g^\top Zg=0$，这里的 $K_*q$ 可以精确换成原力 $K_*q+\epsilon g$。记 $J_g=3\operatorname{diag}(q_i^2)-A_0$。为处理边界摩擦，对任意实矩阵 $B$ 沿用 (2535) 的 $U_B$，并定义
$$
 \Omega_B=\sum_{ij}\left[\tfrac34 B_{ij}q_i^2
                        -\tfrac12(A_0B)_{ij}\right] L_{ij},\qquad
 \Xi_Z=\tfrac12 p^\top[J_g,Z]p-\Omega_{Z\Gamma}.
 \tag{2538}
$$
前一定义对称化后就是 (2535)。对于任意 $B$ 直接求导仍有 $g^\top Bp=L_\epsilon U_B+\Omega_B$。现在用**完整原生成元**作用于 $g^\top Zp$，噪声二阶导数为零，摩擦为 $-g^\top Z\Gamma p$，得到
$$
        g^\top Z K_*q=\Xi_Z-L_\epsilon(g^\top Zp+U_{Z\Gamma}).
 \tag{2539}
$$
这次没有把反对称刚度误作平衡协方差的改变。非梯度部分真正含原曲率 $3q_i^2$ 及所有邻点和面反馈。

$Y_Z=g^\top Zp+U_{Z\Gamma}$ 的中心化二范数至多 $C\|Z\|_{\rm HS}$，因动量独立、$\operatorname{Cov}(g)\le CI$，及 (2536) 的证明对非对称系数也成立。$Y_Z$ 至多一次动量，故 $\langle S_L,Y_Z\rangle=0$。温差响应中 $L_\epsilon Y_Z$ 的积分原函数仍具有 (2536) 的时间增量界。位置—动量混合观测矩阵虽不一定正，每段却是同一正矩阵 $\int_I E_u^\top U_R U_R^\top E_u du$ 的一个子块，再按 $C_q$ 右乘及取反对称部分作固定线性变换（固定因子至多 $2\|C_q\|$）。完整的正矩阵测度总和至多 $\Sigma^{-1}/2$。因此所有不相交段的混合矩阵平方 Hilbert–Schmidt 范数和仍至多 $CN$，可原样使用 (2532)–(2533)。这证明 (2539) 导数项的全尺度绝对费用同样为 $O(\epsilon[1+\log(2+na)]/\sqrt a)$。

设 $T_\Xi$ 是反对称矩阵，对每个反对称 $Z$ 读取 $\int_0^s\langle S_L,P_b^\epsilon\Xi_Z\rangle db$。最终 (2537) 右端可将 $D_a$ 全部换成 $T_\Xi$，即
$$
 \boxed{\displaystyle
 G-g_p=\frac1{\sqrt5}\sum_{j<J}\mathcal B_j H_{(T_\Xi C_q,T_\Omega)}
 +O_\ell\!\left(k^{-1}+
    [1+\epsilon(1+\log(2+na))]/\sqrt a\right)+O_m(n^{-m}).}         \tag{2540}
$$
这两个测量都满足精确的条件零均值
$$
       \mathbb E_\mu[\Omega_B\mid q,|p|]=
       \mathbb E_\mu[\Xi_Z\mid q,|p|]=0 .                           \tag{2541}
$$
$L_{ij}$ 对动量为奇，$[J_g,Z]$ 是对称无迹矩阵；给定 $q,|p|$ 的动量在球面均匀。(2540) 的每个真实相关因而只读演化后温差密度的动量一次和无迹二次角分量。可在每个时间、每个位置配置和每个动量半径分别投影，所有仅依赖位置和总动能的慢变化、以及其余球谐分量都与剩余读数正交。这不等于声称原动力学保持这些有限分量，传播再返回仍须在完整原板上计算。

事实上可对每个位置配置选取 $J_g(q)$ 的任意可测实正交本征基，记各分量为 $p_\alpha$、曲率为 $\lambda_\alpha(q)$。则 $[J_g,Z]_{\alpha\beta}=(\lambda_\alpha-\lambda_\beta)Z_{\alpha\beta}$，在每个相同本征值的块内精确为零。给定 $q$ 及**所有** $p_\alpha^2$ 后，动量符号仍为独立等概率正负号。因此 (2541) 甚至可以条件化到这整组逐模动能。开放的二次角分量只含不同曲率之间的动量交叉，线性角分量只含带号动量。这是在读取时的投影，未沿时间求位置依赖本征基的导数，不要求本征值简单。

## 7. 数值核对、适用范围和后续关口

[跨面传播与原轨道的程序](../scripts/check_slow_drift.py)、[输出](../scripts/round101_slow_drift.json)和[力响应程序](../scripts/check_slow_force.py)、[输出](../scripts/round101_slow_force.json)分别记录种子、细粗步长、独立样本误差及检验对象。

* 对 $(n,M)=(3,3),(5,4)$ 的有限 Hartree 板保留全部横模，在 $t/n=0.7,1.5,3$ 用谐传播矩阵直接作 (2511) 的双时间积分，独立用原协方差和混合导数的微分方程积分。最大差小于 $4\times10^{-11}$。大板 $t=1.5n$ 的跨面和净热系数分别为 $2.660\times10^{-5},0.003497$，两个系数的正号约定按 (2511)。从两个无穷时 Gram 算出的 (2513) 左边分别为 $0.7463,1.3416$，对应上界为 $4,6$。
* 两块三维原非线性板各取 192 个独立真实 Gibbs 初态，$\epsilon=n^{-1/2}$，种子 10103、10105。Hamilton 子步用离散梯度保持原四次能量，每个子步逐键记录满足局部守恒的通量；两面用准确 OU 步。按每个格点设置库存，以保正离散分配读取 $T_{LR},T_{RL}$，细粗步长上限分别为 $0.06,0.12$ 且同浴配对。局部守恒抽查、逐段分配总账及正反记录最大误差分别低于 $2\times10^{-14},5\times10^{-14},3\times10^{-16}$。这些是离散轨道的核对，连续时间论证由 (2516)–(2522) 给出。
* 在 $d=1.5$、两个窗口各长 $\varphi d$ 时，大板原浴相关为 $0.0387\pm0.0260$，净贯穿量乘积除 $d$ 为 $(-2.95\pm1.99)\times10^{-6}$。同向与反向的正读数分别约 $6.07\times10^{-6},9.02\times10^{-6}$。这组短窗内库存的影响尚不能删去，确实不宜用这两个净贯穿量代替原浴相关；(2520) 要求的是增长时长和适配分块。所报误差是一倍独立轨道标准误。
* 另用各 12288 个独立真实位置配置拟合三次力在位置上的投影，按横向平移和法向反射平均；再用各 6144 个独立留出配置检查同点、邻点静态分部与正交性。四个归一残差在各自两倍留出标准误以内；留出误差没有包含训练参数的不确定性。用拟合的对称 $A_0$ 及 $K_0+\epsilon A_0$ 作有限系数测试，真实原力与 (2539) 两边逐配置比较误差低于 $8\times10^{-16}$（时间导数用独立复步长方向微分）。曲率本征基上的对角检查误差低于 $4\times10^{-16}$。这些机器精度检验针对代数恒等式，不是对人口 Gibbs 协方差精度的估计。
* 每板再取 512 个独立 Gibbs 初态，只重抽左层动量，保持各对的浴噪声相同。在真正的非线性演化上读取右层生成的测试矩阵，使用上段独立拟合的静态系数。取物理滤波时长 $u=n$，读取滞后 $b=n,3n,6n$ 的两项相关 $\langle S_L,P_b(\Xi_Z+\Omega_B)\rangle/D$，保持其配对误差。大板 $b=3n$ 合计为 $(0.028\pm1.350)\times10^{-4}$，$b=6n$ 为 $(-0.407\pm0.690)\times10^{-4}$。粗细物理步长 $0.1,0.05$，较晚一项粗减细约 $(-0.339\pm0.307)\times10^{-4}$。这组留出时间点不能判定整个迟延和的符号或渐近消失率。

**正确性。** 两个程序均在同一单线程数值库设置下重复运行，JSON 逐字节相同。原目标仍先取每板零温差导数和 DC，再令 $n\epsilon^2\to\ell$；本轮的一阶公式不交换两个极限。没有重新独审全部早期依赖，未执行 Lean 或 CI。

**主线变化。** 第⑥行中，(2514) 去掉全谐板与一次插入的全部晚时贡献。(2521) 的真实路径读法去掉同面返回和无法贯穿的库存。(2540) 更直接地对实际非线性删去了位置方差、对称刚度和配置势全导数；未付的响应只需速度方向的一次分量和不同曲率之间的无迹二次交叉。几何时段的累计值尚未证明为零，第⑥行保持开放。

**下一项。** 估计 (2540) 中两个经过完整真实演化的角分量在相隔时段上的有符号总和。用 (2538) 的曲率差分别测试分离的动量方向，保留转入纯位置或高阶后又返回的路径。单时刻条件零均值和本轮的低信噪比均不能作为衰减证明。
