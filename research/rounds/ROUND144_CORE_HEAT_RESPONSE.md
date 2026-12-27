# R144　深部稳态温差导数中的动量应力

[三维 R94 (2360)](ROUND94_RETURN.md) 已控制真实原板的极晚净热。一维固定链衰减、谐链尾和三维逐模引用的范围见 [R126 §1](ROUND126_BULK_HEAT_RETURN.md)。这里只处理穿板窗至极晚截断之间的差额。证明用全板的稳态方程，保留中间的所有真实传播。

## 1. 用物理稳态方程测试动量次数

沿用 [R143 (3141)](ROUND143_INTERIOR_CURRENT.md)。站点数 $V=(n+1)M^2$，$M\asymp n$。真实 Gibbs 为 $\mu_q\otimes\gamma_p$，$U=q^TK_0q/2+\epsilon\sum q_i^4/4$，$I\le K_0\le13I$。写 $D_i=\partial_{q_i}$、$D_i^*=-D_i+\partial_i U$。对称张量的梯度取完全对称化 $d=\mathrm{Sym}\,D$，散度 $(d^*A)_J=\sum_i D_i^* A_{iJ}$。置 $\Psi_r(a)=a(q):\mathrm{He}_r(p)/\sqrt{r!}$，其中 $\mathrm{He}_r$ 是标准高斯 Wick 张量。这是从 Hilbert–Schmidt 系数到第 $r$ 阶动量分量的等距。位置次数不作截断。

$T=-L$ 用物理时钟，$\Gamma$ 为两面动量的正交投影，$\Gamma^{(r)}$ 在 $r$ 个指标上逐一施加 $\Gamma$ 再相加。Hermite 递推及动量分部给
$$
 T\Psi_r(a)=\sqrt r\,\Psi_{r-1}(d^*a)
 -\sqrt{r+1}\,\Psi_{r+1}(da)+\Psi_r(\Gamma^{(r)}a).                 \tag{3145}
$$
$b=(|p_L|^2-|p_R|^2)/(2M)=\partial^* h$，$x^*=(T^*)^{-1}b$，$\partial$ 仅取两面动量导数。固定板上 [R50](ROUND50_RESONANT_ACTIONS.md) 给温差导数密度 $M x^*$；$\|\partial x^*\|\le\|h\|=1/\sqrt2$。对任一 $d^*A=f_r$，把 $\Psi_r(f_r)$ 在与 $x^*$ 的配对中换为 $\sqrt{(r+2)/(r+1)}\Psi_{r+2}(dA)$，误差满足
$$
 |\mathrm{error}|\le { \|b\|+\sqrt{r+1}\|\partial x^*\| \over\sqrt{r+1}}\|A\| .
                                                                    \tag{3146}
$$
因 $\langle x^*,T\Psi_{r+1}\rangle=\langle b,\Psi_{r+1}\rangle$，摩擦配对为 $\langle\partial x^*,\partial\Psi_{r+1}\rangle$，而面梯度范数至多 $\sqrt{r+1}\|A\|$。固定板先对光滑测试分部再按下节范数逼近。

## 2. 二阶应力的尺寸一致散度逆

记 $\mathcal K_r$ 为满足 $da=0$ 的对称秩 $r$ 张量场（分布意义），内积用真实位置 Gibbs。在 $r=2$ 有
$$
 g\perp\mathcal K_2\quad\Longrightarrow\quad
 d^*A=g,\quad A\in\mathrm{Sym}^3,\quad
       \|A\|+\|DA\|\le C\|g\|.                                      \tag{3147}
$$
$C$ 与站点数无关，$\epsilon$ 充分小。标量和向量版本见 [R104 (2596)](ROUND104_CONDITIONAL_HEAT.md)、[R105 (2604)](ROUND105_SLOW_BATH.md)。以下同时构造这三个逆，以便保留高阶正则性。

**先提取位置常矩。** $\mathcal L=D^*D$ 在这里仅是静态正算子。由 $U''\ge I$，居中函数可求零均值逆。设 $B^0=g$，$c_m=\mu_q B^m$，按分量取 $B^{m+1}=D\mathcal L^{-1}(B^m-c_m)$，$0\le m\le r$。因 $[D_i^*,D_j^*]=0$，迭代之后可把每一项的前 $m$ 个散度指标对称化，得
$$
 g=\sum_{m=0}^r(D^*)^m c_m+(D^*)^{r+1}B^{r+1}.                      \tag{3148}
$$
式中系数指对称化后的值，递推本身用原次序。令 $H_m(q)$ 为 $\exp(t\cdot q)/\mu_q\exp(t\cdot q)$ 在 $t=0$ 的第 $m$ 阶导数。用 $H_m:C$ 测试 (3148)，仅 $m$ 次散度项留下，配对为 $m!\,c_m:C$，因为 $DH_m$ 按位置标签降阶，非零阶 $H_j$ 的均值为零。特别是 $c_0=0$。

**再分配张量指标。** 以齐次变量 $\xi,z$ 分别标记散度和动量指标，$E=\xi\cdot\partial_z$，在单项式 $\xi^\alpha z^\beta/\sqrt{\alpha!\beta!}$ 的正交归一内积下，$E^*=z\cdot\partial_\xi$，
$$
 EE^*-E^*E=N_\xi-N_z .                                              \tag{3149}
$$
在目标双次数 $(m,r)$，每个 $C\in\ker E^*$ 都给出 $d(H_m:C)=0$，故 $c_m\perp\ker E^*$。固定双次数上该内积和 HS 内积仅差阶乘常数。对 $1\le m\le r$，输入 $(m-1,r+1)$ 上 $E^*E\ge(r-m+2)I$；对 $m=r+1$，目标上 $EE^*\ge I$。前者在像上、后者在整个目标上都有尺寸一致的右逆。用普通张量多项式系数求 $Ea_m=(r+1)c_m$，最后一项以 $B^{r+1}(q)$ 代 $c_{r+1}$，逐点用同一线性映射。将 $a_m$ 的 $m-1$ 个位置指标取加权散度并相加即得 $A$。再取一次散度，$r+1$ 个对称动量指标取其一缩并的系数正是 $Ea_m/(r+1)$，代入 (3148) 得 $d^*A=g$。构造只要求对上述有限 Appell 场正交，因此反过来也证明 $\ker d$ 恰为这些场张成的空间。

**正则性与常数。** 用 $[k]$ 表示从零到 $k$ 阶所有有序导数的 HS 二范数之和。$\|q_i v\|\le C\|v\|_{[1]}$、$\|q_i^2 v\|\le C\|v\|_{[2]}$ 由 R105 (2605) 前真实强凸测度的熵估计，可逐分量选择 $i$ 后求平方和。$\phi=\mathcal L^{-1}(f-\mu_q f)$ 满足
$$
 \|D\phi\|_{[s+1]}\le e^{C(s+2)\log(s+2)}\|f\|_{[s]},
 \qquad \epsilon(s+2)^3\le c.                                      \tag{3150}
$$
在零阶用谱隙及 $\|D^2\phi\|^2+\langle D\phi,U''D\phi\rangle=\|\mathcal L\phi\|^2$。对 $D^j\phi$ 按分量用同一恒等式。交换 $j$ 个导数时，$K_0$ 作用在一个指定导数指标，范数至多 13；可变 Hessian 是在该指标 $i$ 上乘 $3\epsilon q_i^2$。势的三、四阶导数只在重复指标上取 $6\epsilon q_i,6\epsilon$。每类和至多 $C(j+2)^3$ 项，重复指标的嵌入或限制不增 HS 范数。故 $\|D^{j+2}\phi\|$ 至多 $\|D^jf\|+C(j+2)^3\|\phi\|_{[j+1]}+C\epsilon(j+2)^3\|D^{j+2}\phi\|$。吸收末项并归纳得 (3150)。可先对光滑多项式增长输入按 [R45 (675) 的静态梯度流论证](ROUND45_FACE_RETURN.md) 在固定维数建立有限阶矩及弱导数，再对原势用上述一致估计，一般输入由光滑逼近。对散度，零阶用 R105 (2605)，高阶交换导数后 Hessian 的常矩阵只作用在被释放的一个指标，重复指标上余项仍按上述单坐标乘法估。由此 $\|D^*v\|_{[s]}\le C(s+2)^C\|v\|_{[s+1]}$，乘 Hessian 的项已少求一次导数。故 (3148) 的 $B^m$ 共增得 $m$ 阶导数，构造 $A$ 花回至多 $m-1$ 阶，得 (3147) 及 $r\le2$ 时
$$
 \|A\|_{[s+1]}\le e^{C(s+5)\log(s+5)}\|g\|_{[s]},
 \qquad \epsilon(s+5)^3\le c.                                     \tag{3151}
$$
只作固定次数的逆和指标映射，各步费用相乘仍在所列指数内。对一般正交输入，可先径向截断平滑再扣除有限个 Appell 核投影，以保留矩条件。

## 3. 二阶动量中要保留什么

同变号偶的热响应仅需 $\mathcal K_2$ 的位置偶部分。由 (3148)–(3149) 它由常张量及以下二次式生成，张量场以符号 $a(q,z)$ 书写。
$$
 (q_i z_k-q_k z_i)(q_j z_l-q_l z_j).                              \tag{3152}
$$
确实，齐次 $(2,2)$ 系数满足 $z\cdot\partial_q a=0$，由 (3149) 同时满足 $q\cdot\partial_z a=0$。故在这两种剪切下不变，特别是在 $(q,z)\mapsto(z,-q)$ 下不变，其系数 $C$ 在两对指标交换下对称。又 $a(v,v)=0$，极化 $C(q+t z,q+t z;q+t z,q+t z)=0$ 的二阶项得 $C(q,z;q,z)=-a(q,z)/2$。用 $C_{ij,kl}$ 缩并 (3152)，展开即得 $3a(q,z)$，反向包含由直接求导。使用真实 Appell 的二次项只相差常张量。变为 $\Psi_2$ 时须在动量上 Wick 居中，例如平方的动量居中形式是 $(q_i p_k-q_k p_i)^2-(q_i^2+q_k^2)$，$i\ne k$。这些例外来自对称梯度的核，未假设晶格势具有旋转对称性。

## 4. 代回原净热及其深部边缘

取 [R99 (2460)–(2461)](ROUND99_DELAYED_HEAT.md) 的 $w,p_{\rm tr},\delta,d_n$，$nTp_{\rm tr}=\sqrt n b+w$，$G_n-g_p=\langle x^*,w\rangle/\sqrt n$，$g_p\to G_\ell$。将 $w=\sum_r\Psi_r(f_r)$ 在真实高斯动量上分解，$\|w\|\le C_\ell\delta$。$w$ 居中且正交原 Gibbs 中全部次数至多二的多项式，故 $f_0$ 均值零，$f_1$ 正交 $b_1+T_1q$（$T_1$ 反对称）。先取 $d^*A_1=f_0,\ d^*A_2=f_1$。再令
$$
 f'_2=f_2+\sqrt2\,d A_1,\quad k=P_{\mathcal K_2} f'_2,\quad
 d^*A_3=f'_2-k .                                                    \tag{3153}
$$
静态构造保持相应奇偶性，$k$ 位置偶。定义 $Z$ 的动量二阶为 $k$，三阶为 $f_3+\sqrt{3/2}\,dA_2$，四阶为 $f_4+\sqrt{4/3}\,dA_3$，更高各阶保持 $f_r$，零阶及一阶为零。三次使用 (3146) 给
$$
 \|Z\|\le C_\ell\delta,\qquad
 G_n-g_p=\langle x^*,Z\rangle/\sqrt n+O_\ell(\delta/\sqrt n).         \tag{3154}
$$
这是更换测试量的方程。它不要求 $x^*$ 自身的非例外应力小。

取 $b_0=\lfloor\sqrt{\log n}\rfloor$，$E_{b_0}$ 条件于距两面都超过 $b_0$ 的所有位置和动量。真正深部边缘的温差导数密度为 $M E_{b_0}x^*$。取 $s=C(b_0+2)$（向上取整，$C$ 充分大），由 (3151) 与 [R45 (674)–(676)](ROUND45_FACE_RETURN.md) 得
$$
 \begin{aligned}
 G_n-g_p&={\langle E_{b_0}x^*,Z\rangle\over\sqrt n}
                 +O_\ell(\delta n^{-1/2+o(1)}),\\
 |G_n-g_p|&\le {C_\ell\delta\over\sqrt n}
 \left(\|P_{\mathcal K_2}\Pi^p_2 E_{b_0}x^*\|
       +\|\Pi^p_{3:\max(4,d_n)} E_{b_0}x^*\|\right)
                 +O_\ell(\delta n^{-1/2+o(1)}).                      \tag{3155}
 \end{aligned}
$$
$\Pi^p$ 只分动量次数，$P_{\mathcal K_2}$ 作用在已嵌回全板的二阶系数。没有交换条件期望和位置投影。为核对费用，原多项式 $w$ 的全部导数范数至多 $e^{C(d_n+2)^6}\delta$，其低动量系数的位置导数不增此界。$k$ 的位置次数至多二，正交投影控制其零阶范数，再以 (674) 控制导数。修正只有固定动量阶，混合导数中至多四条动量腿，插入位置的选择至多为 $(s+4)^4$。故 $\|Z\|_{[s]}\le\delta\exp[C(s+8)\log(s+8)+C(d_n+2)^6]=\delta n^{o(1)}$。此处 $\epsilon(s+8)^3=o(1)$，且 $d_n^6=o(\log n)$。按 (675)–(676) 把 $(I-E_{b_0})Z$ 写为 $Tl+\partial^*v$，$\|l\|+\|v\|\le e^{C(b_0+2)\log(b_0+2)}\|Z\|_{[s]}$，配对 $x^*$ 后用 $b,\partial x^*$；所需静态弱导数逼近在固定板上进行。最后用动量正交及 (3154) 即得次式。若 $|G_n-G_\ell|$ 保持正的固定偏差，这两个范数之和至少为 $c_\ell\sqrt n/\delta$ 乘以该偏差。这个必要条件并未排除带号反馈。

## 5. 在穿板时长读取四阶动量的第一个力插入

取 [R143 §6](ROUND143_INTERIOR_CURRENT.md) 的自洽谐刚度 $K_H$ 和同浴插值力 $K_Hq+\lambda\epsilon(q^{\circ3}-3c^Hq)$，初态为各 $\lambda$ 的等温 Gibbs。时刻零起给两面的同一正交横模投影 $E$ 加相反半单位的无穷小温差。对归一实动量方向 $a$ 取 $v=a^Tp$，$k_4(\lambda,t)=\partial_\Delta\mathrm{cum}_4(v_t)|_0$。因平衡动量为标准高斯，这等于 $\partial_\Delta\mathbb E\,\mathrm{He}_4(v_t)|_0$。记 $S=\operatorname{diag}(K_H^{-1},I)$，$L_s=e^{sA_H}$ 为二浴谐漂移，$Z_F$ 在两面动量块为 $+E,-E$，其余为零。$Y(u)=\int_0^u L_j Z_F L_j^T dj$，$a_p=(0,a)$。对每个物理站置
$$
 h_i(s)=a_p^TL_s e_{p_i},\quad c_i(s)=e_{q_i}^T S L_s^Ta_p,\quad
 y_i(u,s)=e_{q_i}^T Y(u)L_s^T a_p .                                 \tag{3156}
$$
在固定板及任一有限 $t$，
$$
 \left.\partial_{\lambda+}k_4(\lambda,t)\right|_0
   =-72\epsilon\int_0^t\sum_i h_i(s)c_i(s)^2 y_i(t-s,s)\,ds .        \tag{3157}
$$
固定驱动幅度，谐过程仍是中心高斯。一次力插入标记四个终末动量中的一个。其余三个与 $q_i^3-3c_i^Hq_i$ 的连通高斯矩为 $6\,\operatorname{Cov}(q_i(t-s),v_t)^3$，线性反项不留第四累积量。该协方差为 $c_i(s)+\Delta y_i(t-s,s)$。初始非高斯四阶累积量的一阶变化只由线性初值传播，独立的未来高斯噪声不改它，所以其温差导数为零。乘四条腿、导出三项并恢复力的负号得 (3157)。有限时间 Duhamel 可按 [R127 (2938)](ROUND127_SLOW_FACE_RESPONSE.md) 截断再由真实矩恢复。没有在 $t=\infty$ 对 $\lambda$ 求导。

若 $a$ 为一支归一实横向正弦或余弦乘任意归一法向向量，则 $|c_i(s)|\le C/M$。这来自谐传播不混横模、能量收缩及 $I\le K_H\le CI$。另外 $\|h\|_2+\|y\|_2\le C$，后者由 $-S\preceq Y(u)\preceq S$（两面符号源用平衡扩散夹住）即得。于是
$$
 |\partial_{\lambda+}k_4(0,t)|\le C\epsilon t/M^2 .                  \tag{3158}
$$
源横模与该实模轨道正交时 $y=0$。穿板时长 $t\asymp n$、$M\asymp n$ 下 (3158) 为 $O_\ell(n^{-3/2})$。它是四条终末腿取同一横模的指定响应，不控制所有内部模态之和或原非线性极限。

## 6. 三项检查及仍需的带号估计

[张量代数检查](../scripts/check_tensor_stress.py) 在指标维数 2 至 5、秩 1 和 2 的 [20 组矩阵](../scripts/round144_tensor_stress.json) 上核对 (3149)、正奇异值下界、末阶满射与 (3152) 的生成性。二阶二次的例外维数依次为 1、6、20、50。有限检验只核对指标和系数。

[原三维轨道](../scripts/check_core_stress_response.py) 在 $(n,M)=(4,2),(5,3)$ 各取 2048 份独立拒绝抽样 Gibbs 初态和双面浴噪声。共噪声 BAOAB 的步长为 $1/24,1/12$，在 $n,3n,6n$ 读取温差切向量。在两侧各向内一层，按全部横向相邻点对平均再作镜像半差。取单位差向量 $a$，$v=a^Tp,z=a^Tq$；以 $A=za^{\otimes3}$ 测试，(3145) 给时间平均的二阶应力减去四阶读数再加 $\Psi_3(A)$ 的端点变化率等于零（在温差响应的期望下）。测试无面动量。最长窗细步的两个余额分别为 $0.000196\pm0.000009$、$0.000208\pm0.000004$，粗步再增加 $0.000566,0.000610$，可见积分偏差。例外角动量平方的细步响应为 $0.01109\pm0.00048,0.01178\pm0.00024$。[全部读数](../scripts/round144_core_stress_response.json) 含一倍轨道标准误和配对步长差。没有从小板或有限时长外推直流。

[首系数核对](../scripts/check_fourth_velocity_insertion.py) 一边直接积两浴传播的 (3157)，另一边前向积分完整法向四阶累积张量与温差协方差的微分方程，所有四个受力位置及另三条温差腿逐项加入。单一实横模的四腿重合权为横向波函数四次方之和。[两板八个读数](../scripts/round144_fourth_velocity_insertion.json) 的细步两算法相差至多 $3.5\,10^{-9}$。小板同一非零模在 $t=n,2n$ 得 $+0.000302,-0.002504$，首项可变号。

**未闭合。** (3155) 将原剩余配对缩到深部的例外二阶和三阶以上动量。下一步直接估例外角动量乘积与其在四次晶格力下的真实力矩，或估三阶以上与 $Z$ 的带号和。两者在 (3155) 中均未置零。未独立复核上游全链，未运行 Lean 或 CI。
