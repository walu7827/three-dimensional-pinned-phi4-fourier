# 第六十五轮　固定切口与真实微观返回

目标是原确定性三维板，按指定次序从单位面积净热得到预定的厚板系数。

本轮关口是 (1329) 的固定切口。

从真实两点响应的层递推入手，用局部动量平方读取晚时返回。

调用真实面耗散、(1005)、(1019) 及 (871)，与 (1305)、(1317) 对照，支付面积、层深和时间误差。

只推进能够代回原差的部分，有限检查区分实际候选。

代回后只须控制 (1360) 的晚时积分。已知生成元项从该积分中消去，剩余输入起初与全部二次量正交。

## 1. 两个可直接测的响应

固定 $M\asymp n,\ n\epsilon^2\to\ell\in(0,\infty)$。记 $G$ 为这一块板先取的单位面积直流，$G_\ell$ 为预定 $A_3$ 的输运答案。以下构造同一个非负局部观测 $W_n$，只用左端向内 $O(\log n)$ 层中一个横向位置附近的动量。记 $\mathscr L_\infty$ 为真实稳态对温差的零点导数，$\mathscr L_T$ 为从同浴 Gibbs 出发、在物理时间 $[0,nT]$ 上取平均的同一导数。记 $V_{nT}$ 为相应时间的净热响应。将证明，$1\le T\le\delta^{-1}$ 时
$$
 \begin{aligned}
 \mathscr L_\infty W_n&=C_{\rm free}-G+O((\log n)^{-3/2}),\\
 \mathscr L_T W_n&=C_{\rm free}-V_{nT}+O((\log n)^{-3/2}),\\
 \mathscr L_T W_n&\longrightarrow C_{\rm free}-G_\ell
             \quad(T=T_n\to\infty).
 \end{aligned}                                                     \tag{1330}
$$
$\delta$ 取[式 (1019)](ROUND56_CROSS.md)，$C_{\rm free}=\tfrac12\int w$。还有一个带号读数，在固定层有幂次精度。先给出对任意横模和层对的估计，以免只用浴层热平衡重复原问题。

沿用 $K=-nL=X^*X-n\mathcal A$，$X=\sqrt n\,\partial_{p_F}$，$B=X^*h$，$h=\eta p_F/(2M)$，左端 $\eta=1$，右端 $-1$，$\Theta$ 反转动量。取居中实强域元 $y$，与源有相同的镜像、横向平移及反射对称性。允许
$$
 \|Xy\|+\|Ky-B\|\le C,\qquad
 \mathscr L_y f=M\sqrt n\,\langle\Theta y,f\rangle_\mu,\qquad
 g_y=1/2-\langle B,y\rangle .                                      \tag{1331}
$$
由[式 (865)–(867)](ROUND50_RESONANT_ACTIONS.md)的任意固定多项式权展开，$Ku=B$ 的逐板积分解给 $\mathscr L_u=\mathscr L_\infty,\ g_u=G$。那里物理时间的源为 $\sigma=MB/\sqrt n$。此处 $u$ 用穿板尺度，故密度导数是 $M\sqrt n\,\Theta u$。$\|Xu\|^2=1/2-G$。只在固定板取导数，故可随后选随板多项式。

同理令 $P_s=e^{-sK}$，
$$
 y_T=\int_0^T(1-s/T)P_s B\,ds,\qquad
 Ky_T=B-T^{-1}\int_0^T P_s B\,ds .                                 \tag{1332}
$$
固定板有限时间响应分部给 $\mathscr L_{y_T}=\mathscr L_T$，$g_{y_T}=V_{nT}$，用的是 (867) 同一个源和 $K^*=\Theta K\Theta$。具体地，将温差生成元的一阶项作用于余下时间半群，在 $\mu$ 下分部为 $\sigma$，再平均终点即得三角权。多项式可用固定时间能量矩和有限时间流导数截断，亦可直接对前向密度用一次变分恒等式，积分项为温差半群作用于 $\sigma\mu$，在零点用固定时间矩及连续依赖。由 (1019) 写 $Kp_*=B+w_*$，$\|p_*\|\le C,\ \|w_*\|\le C\delta$。则 (1332) 的源误差至多 $2C/T+C\delta$，面梯度用 (1020)。故两种响应及 $p_*$ 均在 (1331) 内。下文不以 $\|u\|$ 付费。

## 2. 真实 Gibbs 下的两点误差

层号 $0,\ldots,n$。横向用酉 Fourier，$k_\perp$ 在 $M^2$ 网格上，$\int_\perp$ 为均值。记 $P_{ij},R_{ij},Q_{ij}$ 分别为
$p_i\overline{p_j},p_i\overline{q_j},U'_i\overline{q_j}$ 各横模乘积的 $\mathscr L_y$，这里带层号的字母代表变换后的场，$U'$ 先在实空间取 $K_0 q+\epsilon q^3$。由对称性均为实。$K_0$ 该模是副对角 $-1$、内部对角 $a=7-2\cos k_2-2\cos k_3$、两端 $a-1$ 的矩阵。$\Gamma$ 投影到两面，$\eta\Gamma$ 带上述符号。

首先有完整面行界和浴读数
$$
 \int_\perp\sum_{j=0}^n(P_{0j}^2+R_{0j}^2)\le C,\qquad
 g_y=t-\int_\perp P_{00},\qquad t=1/2 .                            \tag{1333}
$$
确实实空间对左面一个点的动量作高斯分部，读数是 $M$ 倍的 $(Xy)_{0x}$ 与全部 $p,q$ 的配对，$q$ 项另带负号。面范数及平移对称给 $M\|(Xy)_{0x}\|\le C$。$p$ 协方差为单位，$q$ 协方差算子由真实强凸性控制。Parseval 给第一式，第二式用镜像。

其次对 $i,j\le L+3,\ L=\lfloor c\log n\rfloor$，取充分小的固定 $c>0$。以下 $\simeq$ 逐项的横向均方根误差为 $O(n^{-1/4})$。有
$$
 \begin{aligned}
 R+R^\top&\simeq0,\qquad Q\simeq P-\Gamma R,\\
 [R,K_0]+\Gamma P+P\Gamma&\simeq\eta\Gamma,\\
 [P,K_0]-\Gamma R K_0-K_0 R\Gamma&\simeq0 .
 \end{aligned}                                                     \tag{1334}
$$
这里交换子取前乘后减后乘前。以下证明包括横向任意远的两点。

对多项式 $f$，由伴随精确地有
$$
 \mathscr L_y(-Lf)=\tfrac12\sum_F\eta\,\mu\partial_p^2 f+
            (M/\sqrt n)\langle\Theta(Ky-B),f\rangle .              \tag{1335}
$$
以任意实偶网格乘子检验，网格二范数至多一，记逆核 $c_z$，$\sum_z c_z^2\le1$。于是 $f=M^{-2}\sum_{x,z}c_z A_{ix}B_{j,x+z}$，在 (1335) 取 $A,B$ 为 $q,p$。真实强凸 Poincaré 和线性场协方差界给 $\|f-\mu f\|\le C/M$（每个梯度坐标的线性组合系数二范数为 $O(M^{-2})$）。故末项 $O(n^{-1/2})$。依次取 $qq,pq,pp$ 给前三个关系，第三个还需略去带 $\epsilon$ 的 $pq^3$。末式将第二个关系右乘 $K_0$ 再反对称化。精确的 $QK_0-K_0 Q^\top$ 是 $-\epsilon$ 倍 $U'_i\overline{(q^3)_j}$ 的反对称响应。

**两个非线性余项。** 以 $Z$ 记上述核平均的 $pq^3$ 或 $U' q^3$ 的反对称组合（前一种也允许单项）。写 $Y_i=\partial_{p_i}^*,D_i=\partial_{q_i}^*$，此处指标暂含横坐标。两种输入分别用 $Y_i q_j^3$ 和 $D_i q_j^3-D_j q_i^3$，重合点的普通导数在差中消去。依[式 (1005)](ROUND55_UPPER.md)向左面展开，有
$$
 Z=-\mathcal A l+\partial_{p_F}^* z,\qquad
 \|l-\mu l\|+\|\nabla l\|+\|z\|\le C n^{1/4}/M .                  \tag{1336}
$$
给出面积因子的证明，因为只对有限间距核用 (1006) 无法推出这里的均方界。

* 按 (1005) 递推时，最外面的 $\mathcal A$ 立即收进 $l$，面 $Y$ 收进 $z$。每条路径用 $O(L+1)$ 次最近邻操作。连同固定个额外梯度、将单项式矩提高到固定的八次矩乃至十六次矩，逐项费用和仍由 (1007) 控制，改变其中绝对常数即可。具体地，选了 $k$ 次非线性后总次数 $\le C(k+1)$，每步展开系数和增幅 $\le C(k+1)$，另计 $\epsilon^k$。单点强凸次高斯矩经 Hölder 至多再付 $[C(k+1)]^{C(k+1)}$。包括选位、分支及固定次数的额外因子，总和至多 $\sum_{k\le C(L+1)}\epsilon^k[C(k+1)]^{C(L+1)}\le C n^{1/8}$。最后一步先取小 $c$ 控制 $k=0$，再用 $\log(C(k+1))\le C'k$ 与 $\epsilon=O(n^{-1/2})$ 控制其余项。
* 距离 $\le C_1(L+1)$ 的位移只付多项式个选择。每个固定输出坐标（梯度或面向量）只见多项式个起点。输出坐标总数 $\le M^2\,{\rm poly}(L+1)$，故求平方和连同 $M^{-2}$ 给所需界。
* 对更远位移，两簇整个展开都分离。取 $C_1$ 大于传播直径的两倍。所有单项按平移是相同的两个局部单项式之积，系数与位移无关。先对 $Y_i q_j^3$ 或 $D_i q_j^3$ 做，另一方向交换起点。Hamilton 导数分配到各簇且保持各自全反号奇偶，Hessian 偶，递推的外指标总在第一簇。因此 $l$ 的每项在两簇各奇，$z$ 的输出在第一簇且第二簇奇。对 $\nabla l$ 或 $z$ 固定输出坐标，含该坐标的簇只有多项式个锚点，另一簇仍为奇。将远位移以外的核置零，另一簇的和形如 $S=\sum_z c_z H_{x+z}$（允许反向），$\mu H=0$。
* 由强凸 Poincaré 先对 $S$ 再对 $S^2$ 用，得 $\|S\|_4\le C\||\nabla S|\|_4$。右边对梯度坐标求平方和，每坐标只有多项式个重叠，故至多付单簇梯度四范数、深度多项式及 $\|c\|_{\ell^2}$。与固定簇用 Hölder。两簇合计次数仍按第一项计。像近位移那样总计输出，吸收多项式损失。最后对 $l$ 用 Poincaré 得 (1336)。这一步不要求两簇概率独立。

用 $-\mathcal A l=Kl/n-X^*Xl/n$，$\|Ky\|\le C\sqrt n$ 且 $X\Theta y=-\Theta Xy$，得到
$$
 |\epsilon\mathscr L_y Z|
 \le C\epsilon M\big(\|l-\mu l\|+\|\partial_{p_F}l\|+\|z\|\big)
 \le C n^{-1/4}.                                                   \tag{1337}
$$
故 (1334) 全部成立。全程直接用原 Gibbs，没有全板换密度。

## 3. 解近面递推，保留反射

令 $r_j=R_{0j}$，但置 $r_0=0$，向负数奇延拓。定义
$$
 s_j=(a+2)r_j-2r_{j-1}-2r_{j+1}\quad (1\le j<n).
$$
对 $i+j\le L$，以下误差在横向均方根为 $O(n^{-1/5})$，统一记作 $o_p$（这里指幂次界）。有
$$
 \boxed{\begin{aligned}
 R_{ij}&=r_{j-i}+o_p,\\
 P_{ij}&=t\,{\bf1}_{i=j}+r_{i+j+1}-r_{i+j}
             +\sum_{h=0}^{\min(i,j)-1}s_{i+j-1-2h}+o_p .
 \end{aligned}}                                                     \tag{1338}
$$
证明如下。内部两指标均正时，每个矩阵 $A=R,P$ 满足
$A_{i+1,j}+A_{i-1,j}\simeq A_{i,j+1}+A_{i,j-1}$。故 $R_{i+1,j+1}-R_{ij}$ 沿反对角近常数，走到交换指标再用反对称即为小量，包括相邻两层。由此得第一行。代 (1334) 第三个关系到左边缘，分别取 $00$ 与 $0j$ 得
$P_{0j}=t{\bf1}_{j=0}+r_{j+1}-r_j+o_p$。再取末式的 $0j,\ j\ge1$，得
$$
 P_{1j}-P_{0,j+1}
 =(R K_0)_{0j}-P_{0j}+P_{0,j-1}+o_p=s_j+t{\bf1}_{j=1}+o_p .
 \tag{1339}
$$
内部波动式使 $P_{i,j}-P_{i-1,j+1}$ 沿同时向左平移不变至误差。对 $j\ge i\ge1$ 移到 (1339) 的 $j-i+1$，逐项相加即得第二行。所有误差只放大 $L+1$ 的固定幂，最远用到总层号 $L+O(1)$。因此
$-\int_\perp r_1=g_y+o_p$，也与向右物理截面流 $-(p_0+p_1)(q_1-q_0)/2$ 的符号相符。

另得一个**固定切口**的实际响应。用[式 (1311)](ROUND64_INCOMING.md) 的 $F_b$，令 $\beta$ 为 (1008) 到 $m=\lfloor L/40\rfloor$ 的 Neumann 和，$1\le b\le L/3$。则某 $\gamma>0$ 下
$$
 \mathscr L_y(F_b/M^2)
 =\int_\perp\sum_{j\ge1}\beta_j(s_j+t{\bf1}_{j=1})+o_p
 = C_{\rm free}-g_y+O(n^{-\gamma}).                               \tag{1340}
$$
第一式就是两个相同总层号的差。第二式用半线三对角 $L_c$（对角 $a+2$，副对角 $-2$），$L_c\beta=e_1+O((8/9)^{m+1})$，(1333) 控制整条尾。$t$ 倍的逆首元为 $t\int_\theta w$，见下式。横向网格换积分误差 $O(M^{-1})$ 由光滑性，$\beta$ 核一次范数有界。也可先固定 $m$ 另付 $C(8/9)^{m+1}$。因平移对称，除面积的总和可换为任一单点起算的对应乘积。这里直接对真实稳态或有限时间的温差导数取值。

## 4. 角分布和一个非负局部观测

法向角 $\theta$ 用连续归一 Haar，$\int_n=\int_\perp\int_\theta$。令
$$
 \begin{gathered}
 \lambda=a+2-4\cos\theta,\quad \Omega^2=a-2\cos\theta,\quad
 v=\sin\theta/\Omega,\qquad w=2\sin^2\theta/\lambda,\\
 r=2\sum_{j=1}^n r_j\sin(j\theta),\qquad
 E_n=t+\lambda r/(2\sin\theta),\qquad O_n=-\Omega r .
 \end{gathered}                                                     \tag{1341}
$$
零速度上的值随意。这里 $r,E_n,O_n$ 均随 $y$。远层的系数仅用作有界延拓，其物理解释限于下述可检验的矩。由 (1333)、(1338)
$$
 \begin{aligned}
 \int_n(w E_n^2+O_n^2)&\le C,\qquad
 vO_n=w(t-E_n),\\
 \int_n vO_n&=g_y+o_p,\qquad
 \int_n w E_n=C_{\rm free}-g_y+O(n^{-1/5}).
 \end{aligned}                                                      \tag{1342}
$$
因此 $H_n=E_n+O_n$ 的入板半边按 (257) 由出板半边反射并加浴源。在 $|\sin\theta|<h$ 的两端，通量和加权偶矩均至多贡献 $C h^{3/2}$。不要求 $E_n$ 在无权空间一致有界。

说明为何这些量确实测到板内协方差。由正弦变换，
$$
 \sum_{h=0}^{\min(i,j)-1}s_{i+j-1-2h}
   =\int_\theta\lambda r\,\frac{\sin(i\theta)\sin(j\theta)}{\sin\theta}.
 \tag{1343}
$$
其中差角项给 $E_n-t$，和角项连同 $r_{i+j+1}-r_{i+j}$ 描述反射干涉。第一行 (1338) 同时读出 $-O_n/\Omega$ 的各正弦矩，无需深度平均。两式都先在有限三角测试上解释。

取实有限卷积 $f$，横向各轴偶，符号也写 $f=\sum_j f_j(k_\perp)e^{\mathrm i j\theta}$。以左面向内第 $i$ 层的横坐标零为中心，置
$$
 A_i(f)=\sum_{j,z} f_{j,z}p_{i+j,z},\qquad
 W(f)=\sum_i b_i A_i(f)^2,\qquad
 b_i=\frac{\chi(i/L)}{\sum_h\chi(h/L)} .
 \tag{1344}
$$
$\chi$ 固定非负非零光滑，紧支于 $(1/5,1/3)$。以下取各向半径 $\le L/20$，核一次范数有界，且 $|f|\le C|\sin\theta|$。则
$$
 \mathscr L_y W(f)=\int_n |f|^2 E_n+O(L^{-3/2}).                   \tag{1345}
$$
确实展开动量平方，用平移对称和 (1338)。$t$ 项给 $t\int_n |f|^2$，差角项给其余主项。记 $D_L=\sum_h b_h\exp(2\mathrm i h\theta)$。全部剩余振荡项为
$$
 \int_n r\left\{
 \operatorname{Im}[(e^{\mathrm i\theta}-1)D_L f^2]
 -\frac{\lambda}{2\sin\theta}\operatorname{Re}[D_L f^2]\right\}.
 \tag{1346}
$$
两次离散分部给 $|D_L|\le C(1+L|\sin\theta|)^{-2}$。花括号的二范数由 $\||\sin\theta|D_L\|_2\le C L^{-3/2}$ 控制。用 (1333) 和核一次范数即证。若直接删去和角项，逐层并无此估计。固定的这类滤波器也可乘任意固定实偶三角多项式，再极化，因 $w\asymp\sin^2\theta$，足以区分偶部的所有弱极限。

具体选 $f$ 为 $\mathrm i\sqrt2\sin\theta/\sqrt\lambda$ 的局部截断，令
$$
 f^{(m)}=\frac{\mathrm i\sqrt2\sin\theta}{3}
   \sum_{h=0}^m\frac{\binom{2h}{h}}{4^h}
             \left(\frac{9-\lambda}{9}\right)^h,\qquad
 W_n=W(f^{(m)}),\qquad m=\lfloor L/40\rfloor .                     \tag{1347}
$$
各实空间系数为实，$(9-\lambda)/9$ 的核一次范数 $8/9$。截断保留正弦零点，故 $\big||f^{(m)}|^2-w\big|\le C w(8/9)^{m+1}$。由 (1342)、(1345) 和 (1020) 得 (1330)。$W_n$ 是同一局部动量线性组合在多层的平方平均，场的均值因整体反号对称为零。正性只指观测本身，不能推得其导数的符号。

## 5. 哪个角分布已被识别

将横向网格值在各自小格作常数延拓。可先延拓 $r$ 再按 (1341) 用连续系数，$L^2(w)$ 中偶部与直接延拓之差由 (1333) 控制为 $O(M^{-1})$，奇部同理用无权范数。以下极限在连续环面上取。令 $H=E_H+O_H$ 是 (257) 的零宽度解，下标 $L$ 表左迹。

**准备响应有强极限。** 对上一节的 $T_n$，
$$
 E_n(y_{T_n})\to E_{H,L}\quad\text{于 }L^2(w),\qquad
 O_n(y_{T_n})\to O_{H,L}\quad\text{于 }L^2 .                       \tag{1348}
$$
这里甚至包括 (1341) 选定的整条面行。由 (1020)、[式 (1082)](ROUND58_ODD.md)，
$Xy_T=h-\mathcal B_n(t-E_{H,L})+\mathcal Z_n(\vartheta H)+o(1)$。最后的 $\mathcal Z_n$ 与所有线性行正交，$h$ 不配 $q$。先以 (1093) 的有限 $\beta$ 实现 $d_\beta\approx t-E_{H,L}$，即 $\sum\beta_j\sin(j\theta)=2\sin\theta\,d_\beta/\lambda$。$\mathcal B_n(d_\beta)$ 的左面位置行是
$-(K_0(0,\beta))^\top q/(2M)$（按横模解读）。所以用 (1333) 的带号分部，$y_T$ 的整条 $R_{0j}$ 逼近 $-(0,\beta)_j/2$，误差以横模均方和层平方和计。这里用 (410) 给的真实位置协方差与 $K_0^{-1}$ 的算子误差 $O(\epsilon)$。逼近的其余费用由 (1095) 和 (1333) 的线性行有界性控制，先取板极限再撤有限核。即
$r\to-2\sin\theta(t-E_{H,L})/\lambda$ 强收敛，代 (257) 得 (1348)。故对准备响应，在 (1345) 中用 (1347) 的滤波器时，即使只用任意一层 $L/5<i<L/3$，也收敛到 $C_{\rm free}-G_\ell$。在 (1346) 用单相位代 $D_L$，先用强收敛和一致有界的去相位系数换到极限，再用可积函数的 Fourier 系数趋零即可。对真实直流尚无同样的强收敛。

**真实直流有物理可读的弱极限公式。** 在[第 64 轮](ROUND64_INCOMING.md)第 6 节未滤约定下，沿其任一收敛子列，
$$
 E_n(u)\rightharpoonup E_\infty
    = E_{H,L}+e_{e,L}+(v/w)e_{o,L}\quad\text{于 }L^2(w).
 \tag{1349}
$$
$O_n(u)$ 的弱极限由 (1342) 唯一随之确定。这里 $e$ 是 (1315) 的偏差场，(1349) 中法向奇部的端迹也进入实际偶部，不能直接把 $e$ 当作真实稳态的角分布之差。

核对系数。任取有限 $\beta$，$d$ 暂表 (1094) 的法向差分。两面按镜像相加，用 $J_F=-\Theta$ 及 (1333) 的分部，
$$
 \begin{aligned}
 \langle Xy,\mathcal B_n(d_\beta)\rangle
 &=\int_\perp\{(d^*\beta)\cdot P_{0,\cdot}
                +K_0(0,\beta)\cdot R_{0,\cdot}\}\\
 &=\int_\perp(t\beta_1+\textstyle\sum_j\beta_j s_j)+o(1)
   =2\int_n w d_\beta E_n(y)+o(1).
 \end{aligned}                                                      \tag{1350}
$$
第二步是 (1338) 的首行差分相加，最后用正弦正交。对 $u$ 与 $p_*$ 作差，(1305)、(1317) 给 $2\int d_\beta(w e_{e,L}+v e_{o,L})$，而 $p_*$ 同样满足 (1348)。结合 (1095) 后的稠密性及 (1333)，得 (1349)。在单独的 (1325) 约定下可用该处的场直接作同一推导。

还可清点未被这个局部极限读出的能量。取实现 $\lim G=G_*$ 的上述子列，按 (1095) 的约定实现 $\mathcal B_n(E_\infty)$。由 (1350) 和等距极化，
$$
 \begin{aligned}
 \lim\|Xu-\mathcal B_n(E_\infty)\|^2
 &=1/2-G_*-2\int w E_\infty^2\\
 &=G_*-2\int w(E_\infty-t)^2\ \ge0 .
 \end{aligned}                                                      \tag{1351}
$$
末式用了 (1342)。右边仍包括高阶和可随板逃到高频的线性行，不能令它为零。单用这个不等式也允许 $E_\infty=t$ 或 $0$。因此局部反射律虽已识别，还须决定出板值。若 $H_{\infty,\rm out}$ 表由 (1342)、(1349) 得到的 $v<0$ 半边，则
$$
 G_\ell-G_*=\int w(E_\infty-E_{H,L})
    =\int_{v<0}|v|(1-R_{\rm bath})(H_{\infty,\rm out}-H_{\rm out}) .
 \tag{1352}
$$
这里 $R_{\rm bath}$ 是 (255) 的反射率。出板值在这个加权矩中可由 (1344)–(1346) 和 $pq$ 矩测定。没有假定正的声子分布，也没有从局部递推推出全板齐次输运。

## 6. 把待证量移到严格晚于准备窗口的相关

还可完全去掉早期积分。以穿板单位记
$$
 z_s=\int_0^s P_aB\,da,\qquad
 Y_T=T^{-1}\int_T^{2T}z_s\,ds=2y_{2T}-y_T,\qquad
 \phi_T(s)=\begin{cases}
 1&s\le T,\\
 2-s/T&T<s<2T,\\
 0&s\ge2T .
 \end{cases}                                                       \tag{1353}
$$
(1331) 实际对**所有** $y_T,Y_T$ 成立，$T\ge1$。因 $\partial_s z_s=B-Kz_s$，
$$
 \|z_T\|^2+\int_0^T\|Xz_s\|^2ds\le T\|h\|^2 .                     \tag{1354}
$$
用平均和 (1332) 即可。故 (1340)、(1345)、(1330) 前两行的误差不依赖任何晚时截止。对每板只需 $Y_S\to u$ 的逐板平均收敛，由 $z_s=u-P_su$ 与遍历性即得。对 $2T_n\le\delta^{-1},\ T_n\to\infty$，(1020) 给 $g_{Y_{T_n}}\to G_\ell$。

设 $\widehat W$ 为 (1347) 在全部横向起点的平均，可减其平衡均值。令
$$
 \mathcal C_n(s)=M\sqrt n\,\langle \Theta P_s B,\widehat W\rangle_\mu
               =M\sqrt n\,\langle B,P_s\widehat W\rangle_\mu .
 \tag{1355}
$$
第二式用 $B,\widehat W$ 动量偶。对每板取 $S\to\infty$，再让板增长，有
$$
 \boxed{
 G_\ell-G=
 \lim_{S\to\infty}\int_{T_n}^{2S}
   (\phi_S-\phi_{T_n})(s)\,\mathcal C_n(s)\,ds+o(1).
 }                                                                  \tag{1356}
$$
在有限 $S\ge2T_n$，积分本身精确等于两段平均的观测响应差。用 (1330) 时该差为 $g_{Y_{T_n}}-g_{Y_S}+O(L^{-3/2})$。同一式可换用 (1340) 的固定切口，局部替换误差降至 $O(n^{-\gamma})$。因而无须证明绝对可积尾或所有角分布一致，也不必在微观时间零附近作抵消。$M\sqrt n$ 的单点放大依然在 (1355) 中。

### 6.1 消去已知生成元项，留下与全部二次正交的输入

有一个有用的齐次估计。若 $a$ 在相同对称类、居中且在强域中，则对 $Q=W_n$ 或 (1340) 的 $F_b/M^2$ 有
$$
 |\mathscr L_a Q|\le C(\|Xa\|+\|Ka\|).                             \tag{1357}
$$
确实以右边括号归一化（两者同为零时由遍历性处理）。在 (1335) 令源为零，整个证明改取 $t=0$。此时 (1333) 只需面行界，(1334) 第三式右端为零。于是 (1340) 的第一式或 (1342) 的有界性及 (1345) 即给结论。这里没有 $M\sqrt n$ 的损失。单靠静态 Cauchy 不会给 (1357)。

设 $A_R p=R^{-1}\int_R^{2R}P_s p\,ds$，$J_R b=\int\phi_R(s)P_s b\,ds$。由收缩性及域方程，
$$
 J_R Kp_*=p_*-A_R p_*,\qquad
 \|K A_R p_*\|\le 2\|p_*\|/R,\qquad
 \|X A_R p_*\|\le \sqrt{2/R}\,\|p_*\| .
 \tag{1358}
$$
末式用 $\|Xa\|^2=\langle a,Ka\rangle$。故在 (1356) 两个窗口作差后，$B=Kp_*-w_*$ 的第一项对局部读数仅为 $O(T^{-1/2})$，对所有 $S\ge T$ 一致。又
$\|KJ_T w_*\|=\|(I-A_T)w_*\|\le2C\delta$，
$\|J_T w_*\|\le 2CT\delta$。以 (1357) 再得
$$
 |\mathscr L_{J_T w_*}Q|\le C\delta(1+\sqrt T).
 \tag{1359}
$$
这两步都保留完整非线性半群，特别未压缩中间返回。

现在任取 $T=T_n\to\infty,\ T\delta^2\to0$，例如 $T=\delta^{-2}/k_*$，$k_*$ 见 (1019)。固定任意 $\zeta>0$，取
$S=S_n=n^{(9/4+\zeta)n}$ 个穿板单位。由[式 (871) 后的原净热界](ROUND51_STATIC_CUTOFF.md)，$g_{Y_S}=2V_{2nS}-V_{nS}=G+O(n^{(-\zeta+o(1))n})$。此处只对原净热调用上界，再由 (1354) 和局部替换传到 $Q$，无需假设 $Q$ 的绝对相关尾界。由 (1020)、(1340)、(1345)、(1358)，得到完全有限的读法
$$
 \boxed{
 G_\ell-G=
 -M\sqrt n\int_T^{2S}(\phi_S-\phi_T)(s)
      \langle\Theta w_*,P_s\widehat Q\rangle_\mu\,ds+o(1).
 }                                                                  \tag{1360}
$$
$\widehat Q$ 表横向平均后居中。除 (1019) 本身的尺寸误差，误差至多
$C(T^{-1/2}+\delta\sqrt T+\rho_n)+n^{(-\zeta+o(1))n}$，
$\rho_n=L^{-3/2}$ 或带号版本的 $n^{-\gamma}$。符号来自 $w_*=Kp_*-B$。这里上截止虽有限，数量仍极大。(1359) 也独立控制了删去的早期余力。原定义中每板先取直流的次序未变。

对 $W_n$，可以明确说出未知条件响应是哪一个。按 $b_i$ 独立选层 $I$，用平衡轨道，置 $Z_s=A_I(f^{(m)})(s)/\sigma_f$，$\sigma_f^2=\sum_{j,z}|f^{(m)}_{j,z}|^2$。它在每个时刻都是标准正态，$\sigma_f^2\to\int w>0$。则被积配对正好为
$$
 \sigma_f^2\int_{\mathbb R}(z^2-1)
   \mathbb E_\mu[(\Theta w_*)(Y(0))\mid Z_s=z]\,d\gamma_1(z) ,
 \tag{1361}
$$
$Y(0)$ 是全板初态，$\gamma_1$ 是标准高斯。由 (1019) 和整体反号对称，初始余力与全部二次、一次和常数正交，(1361) 在零时精确为零。末端条件平均中除二次 Hermite 系数外的各阶均无需估计。中间演化仍可通过任意层和任意阶。直接对 (1361) 用 $\|w_*\|\le C\delta$ 会付 $M\sqrt n\,S\delta$，连有界都得不到。正向收缩与 (1359) 也只在 $T\delta^2$ 小的范围给消失。这说明还缺长延迟下向该二次系数返回的带号控制。

## 7. 核查、有效范围和下一步

[确定性程序](../scripts/check_local_temperature.py)与[逐组记录](../scripts/round65_local.json)保留两项可区分的检查。

* 独立解线性 Langevin 协方差的 Lyapunov 方程。取 $n=18,27$ 和 $a=3,7,11$，六组谐对照。另六组在远处加入矩阵源以放大可见干涉，只作代数压力测试。对左侧三角区逐项比较 (1338)，核对三个切口、单层完整振荡公式以及两段延迟权。时间部分在物理单位 $1.3,8.7$ 上以分段 128 点 Gauss 积分对照矩阵指数原函数。十二组最大绝对偏差小于 $6\,10^{-13}$。在 $n=27,a=3$ 的辅助源组，略去干涉会把 $0.13988278$ 算成 $0.14073884$。
* 取 $a=7$，直接在 (1346) 上求单位奇函数球的最大误差，即花括号二范数。按程序的固定光滑权，$L=160,320,640,1280$ 时，单层约 $0.426$，平均后依次约 $0.01722,0.00620,0.00220,0.000780$。乘 $L^{3/2}$ 后从 $34.85$ 到 $35.70$。中点角网格由 $16L$ 加倍到 $32L$，缩放值变化小于 $10^{-10}$。这检查只持有 (1333) 时能否直接删掉振荡，未断言最坏行可由真实板实现。

**正确性范围。** 本轮是纸面推导及辅助有限核对。未新算非线性轨道。已有[高能相邻点试验](ROUND50_RESONANT_ACTIONS.md)测的是非平衡初值的能量减半时间，不能用它估计 (1361) 的同浴带号系数。上述检查无随机拟合，不验证跨尺寸极限。未独立审稿，未运行 Lean 或 CI。

**对主线的作用。** 现在能从真实稳态的二点矩直接识别反射、掠射费用和准备响应的整条角分布，并从 (1329) 消去对巨大静态矩阵或相位构造的依赖。只为 (1349) 的跨路线识别调用上轮的场。用 (1360) 推进原差本身可独立走 (1330)、(1353)–(1359)。还须对每个固定 $\ell>0$ 证明 (1360) 的带号积分连同外因子趋零。之后才能按 (262) 取厚板系数。

下一步直接对 (1361) 的返回作时间分解。比较余力在中间时刻的条件二次分量与其正交补再次返回的贡献，利用两端真实半群和 (1357) 的面积一致界。若只控制首次二次投影，须另付所有再次进入的项。逐时条件期望小或一段有限轨道上看不到尾都不足以完成这一步。
