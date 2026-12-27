# R145　从真实四次力矩读取深部角动量应力

沿用 [R144 (3155)](ROUND144_CORE_HEAT_RESPONSE.md) 的逐板稳态导数 $M x^*$、原净热 $G_n$、近似值 $g_p\to G_\ell$ 和 $\delta=\delta_{99}$。$\epsilon^2n\to\ell>0$，$D=M^2,\ M\asymp n$。先求温差导数及逐板直流，体内仍为确定性。已证的极晚截断用 [R94 (2360)](ROUND94_RETURN.md)。本轮在此前的差额中，分别追踪二阶动量的常系数与角动量乘积。另在穿板热流本身估计返回旧横向刚度组的带号贡献。

## 1. 四次晶格力打破哪些角动量乘积

用 $D_i=\partial_{q_i},\ D_i^*=-D_i+F_i$，$F=K_0q+\epsilon q^{\circ3}$。$d$ 是完全对称梯度。$\mathcal U=\mathcal K_2\ominus\{\text{常张量}\}$ 仅取全场同时变号偶的部分。[R144 §3](ROUND144_CORE_HEAT_RESPONSE.md) 给 $\mathcal U$ 的每个场都可唯一写为 $k=A(q)-\mu_q A$，$A$ 为齐次二次矩阵，$dA=0$ 且 $A(q)q=0$。最后一条由角动量生成式直接得到。以下 $A$ 的系数按动量两指标的 Frobenius 范数、位置单项式 $q^\alpha/\sqrt{\alpha!}$ 的系数平方求和，记 $|A|_{\rm c}$。有一致等价 $\|k\|_{\mu_q}\asymp |A|_{\rm c}$。上界对每个分量用强凸 Poincaré 和 $\mu_q qq^\top\le I$；下界将位置二阶导数与常张量测试，分部两次，由 [R105 (2605)](ROUND105_SLOW_BATH.md) 及 R144 的定阶散度估计，测试的两次加权散度范数至多常数乘其系数范数。这里不以未经居中的 $A(q)$ 的迹估计 $k$。

位置向量场 $h$ 若 $D^*h=0$，则 $(3145)$ 中用 $h\cdot p$ 测试不会产生纯位置项。对这样的场，
$$
 d^*k=\tfrac12 D\,\operatorname{tr} k+kF,\qquad
 H(q)=A(q)q^{\circ3},\quad
 W_{ij}(q)=\partial_iH_j-\partial_jH_i .                           \tag{3159}
$$
第一式用 $dk=0$ 收缩两指标。$\operatorname{curl}(d^*k)$ 的四次齐次部分恰为 $\epsilon W$；其余至多二次，包括全部谐刚度和常张量。四次主项对所有角动量场一致可逆到其像上：
$$
 6 |A|_{\rm c}^2\le |H|_{\rm c}^2\le60 |A|_{\rm c}^2,\qquad
 |W|_{\rm c}^2=12|H|_{\rm c}^2 .                                    \tag{3160}
$$
对 $H_a=\sum_b A_{ab}(q)q_b^3$，五次单项式里次数至少三的指标唯一，故各 $b$ 的系数不会抵消。乘入三条相同指标，归一系数的平方倍率为 $(\alpha_b+3)!/\alpha_b!$。对第二式，系数内积中 $\partial_i$ 的伴随为乘 $q_i$。五次 Euler 恒等式给 $\sum_{ij}|\partial_i H_j|_{\rm c}^2=5|H|_{\rm c}^2$；交叉和 $\sum_{ij}(\partial_i H_j,\partial_j H_i)_{\rm c}=|q\cdot H|_{\rm c}^2-|H|_{\rm c}^2=-|H|_{\rm c}^2$。对两个有序指标求和得所列因子。这里 $q\cdot H=0$ 来自 $A(q)q=0$，没有假定真实动力学保存角动量。

## 2. 在真实 Gibbs 上反解力矩，以及不能省去的费用

对任意 $u\in\mathcal U$ 可线性构造多项式 $h$，使
$$
 D^*h=0,\qquad P_{\mathcal K_2}dh=u,\qquad
 \|h\|_{[s]}+\|dh\|_{[s]}\le C\,\|u\|/\epsilon .                   \tag{3161}
$$
这里对任意 $s$ 都用同一常数（所造多项式次数固定），$[s]$ 同 R144，仅用位置导数。令 $t_{ij,\alpha}$ 在 $i,j$ 反对称，$|\alpha|=4$，取
$$
 \beta_{ij}=\sum_{|\alpha|=4}t_{ij,\alpha}
            (D^*)^\alpha1/\sqrt{\alpha!},\qquad
 h_j=\sum_iD_i^*\beta_{ij}.                                         \tag{3162}
$$
加权散度彼此可交换，故 $D^*h=0$。对任一 $k=A-\mu A\in\mathcal U$，两次分部及反对称给
$\langle dh,k\rangle=\frac12\langle\beta,\operatorname{curl}(d^*k)\rangle
=\epsilon(t,W(A))_{\rm c}/2$。四次加权散度对次数不足四的项严格为零，对四次恰提取指定归一系数。对常张量的同一配对为零。由 (3160) 和静态范数等价，在线性子空间 $W(\mathcal U)$ 上选 Riesz 代表，使末式恰等于 $\langle u,k\rangle$，且 $|t|_{\rm c}\le C\|u\|/\epsilon$。可按热源的空间对称性取群平均。迭代定阶的加权散度估计，五次散度后 $h$ 的 $H^1$ 范数费用仍至多 $C|t|_{\rm c}$；其次数至多 15，用 [R45 (674)](ROUND45_FACE_RETURN.md) 对各阶导数统一估计。所有张量缩并均在 HS 范数中进行。

这个 $1/\epsilon$ 不能在所有热源对称的角动量测试上改成常数。取横向零模乘轴向自由端的三个实归一低模 $v_0,v_1,v_2$。在这三维子空间上 $K_0=I+O(n^{-2})$，镜像奇偶依次为偶、奇、偶。以 $x_j=v_j\cdot q,\ z_j=v_j\cdot p$，选 $A$ 的符号 $(x_0z_2-x_2z_0)(x_1z_2-x_2z_1)$，令 $u=(A-\mu A)/\|A-\mu A\|$。它镜像奇、横向不变且同变号偶。次数固定及 (3160) 前的等价保证归一常数上下有界。在三模内 $A(q)q=0$，$-\mu A\,q$ 是位置梯度，$\operatorname{tr}u$ 的梯度同样不与散度零的 $h$ 配对。由此
$$
 \sup_{D^*h=0,\ \|h\|\le1}|\langle dh,u\rangle|
       \le C(n^{-2}+\epsilon).                                      \tag{3163}
$$
具体地将 $uK_0q$ 的单位刚度部分作为梯度扣去，三个模的其余部分在 $L^2$ 的费用为 $O(n^{-2})$。$u q^{\circ3}$ 只需三个投影 $\sum_i v_{j,i}q_i^3$ 与低模位置多项式的固定矩。单位向量 $v$ 的这类三次线性组合均值为零、固定阶矩一致有界：由强凸对数 Sobolev 的 $L^p$ 梯度界（固定 $p$ 亦可对幂反复用 Poincaré），梯度范数由 $(\sum_i v_i^2 q_i^4)^{1/2}$ 的相同阶矩控制。单点矩一致。故 (3163) 对全板场成立。若 $P_{\mathcal K_2}dh=u$，配 $u$ 即得 $\|h\|\ge c/(n^{-2}+\epsilon)$。这是此种用散度零测试消去角动量的方法边界，未给真实直流差下界。

## 3. 原余力的常张量带有谐刚度的交换子

[R144 (3153)](ROUND144_CORE_HEAT_RESPONSE.md) 中 $d^*A_1=f_0$，$f_0,f_2$ 来自原余力 $w$。$w$ 正交全部二次多项式，故 $\mu f_2=0$，$\langle f_0,q_iq_j\rangle=0$。设 $J_{ij}=\langle q_i,A_{1,j}\rangle$、$E=\mathrm{Sym}\,\mu[q^{\circ3}A_1^\top]$。对 $q_iq_j$ 分部得 $J^\top=-J$。对每列用 $\operatorname{Cov}(q),\operatorname{Cov}(q^{\circ3})\le CI$，再求平方和，有 $\|J\|_{\rm HS}+\|E\|_{\rm HS}\le C_\ell\delta$。故原来例外项里的整个常张量 $c$ 满足
$$
 c=\mu(f_2+\sqrt2\,dA_1)=\sqrt2(\mathrm{Sym}\,B+\epsilon E),
 \qquad B=K_0 J,\quad BK_0=- (BK_0)^\top .                          \tag{3164}
$$
取 $Y=q^\top Bp$，$\operatorname{tr}B=0$。原生成元给 $TY=-p^\top Bp+\epsilon q^\top B q^{\circ3}+\partial^*\partial Y$。又 $b$ 动量偶，$\langle b,Y\rangle=0$。于是
$$
 \langle x^*,\Psi_2(c)\rangle=
 \epsilon\langle x^*,q^\top B q^{\circ3}+p^\top E p-\operatorname{tr}E\rangle
             +O_\ell(\delta).                                       \tag{3165}
$$
两面项用 $\|\partial Y\|\le C\|B\|_{\rm HS}$、$\|\partial x^*\|\le1/\sqrt2$。位置四次项居中，因为 $\langle q^\top BF\rangle=\operatorname{tr}B=0$ 且 $q^\top BK_0 q=0$。由 [R126 §2](ROUND126_BULK_HEAT_RETURN.md) 的真实 Poincaré 与单点矩估计，居中位置四次项及动量二次项的范数均至多 $C_\ell\delta$。这一步不除以谐本征值差，包括正好重合的频率。

## 4. 代回深部稳态导数的带号配对

在 R144 (3154) 中首先用 (3165) 替换常张量。从中单独取新的纯位置项 $\epsilon q^\top B q^{\circ3}$，再用 R144 (3146) 的 $r=0$ 和静态标量逆换至二阶。与 $\epsilon(p^\top Ep-\operatorname{tr}E)$ 合并，新增二阶系数的范数为 $O_\ell(\epsilon\delta)$，因此其常系数 $c'$ 亦同阶。把新增二阶的非例外部分按 R144 (3147) 换至四阶；其角动量部分与原 $u=k-c$ 合为 $u'$，$\|u'\|\le C_\ell\delta$。这一过程中未更动其它三阶以上的原测试。

对 $u'$ 用 (3161) 得 $h$，再对 $u'-dh\perp\mathcal K_2$ 用 R144 (3147) 得 $d^*A_3=u'-dh$。因为 $D^*h=0$，测试 $T(h\cdot p)$ 消去 $\Psi_2(dh)$，配对的绝对费用至多 $C\|h\|$；$u'-dh$ 可按 (3146) 换成一个四阶动量测试。将其独立记为 $Y_4=\sqrt{4/3}\Psi_4(d A_3)$。其余动量三阶以上记为 $Z_+$。于是
$$
 \|c'\|\le C_\ell\epsilon\delta,\quad
 \|Z_+\|\le C_\ell\delta,\quad \|Y_4\|\le C_\ell\delta/\epsilon,\qquad
 G_n-g_p={\langle x^*,\Psi_2(c')+Z_++Y_4\rangle\over\sqrt n}
              +O_\ell(\delta/(\epsilon\sqrt n)).                    \tag{3166}
$$
$\|c'\|$ 是常矩阵 HS 范数，$Z_+$ 的动量次数至多 $\max(d_n,4)$。在 (3166) 的误差中，原面积和时钟归一保留 $\epsilon\sqrt n\to\sqrt\ell>0$，故这项趋零。$\|Y_4\|$ 的放大仍须在实际配对中支付。

令 $b_0=\lfloor\sqrt{\log n}\rfloor$，$b_1=\lfloor\sqrt{\log(1/\delta)}\rfloor$，$E_b$ 表示条件于距两面均超过 $b$ 的全部位置和动量。则在同一板列
$$
 G_n-g_p={1\over\sqrt n}\big\{
  \langle E_{b_0}x^*,\Psi_2(c')+Z_+\rangle+
  \langle E_{b_1}x^*,Y_4\rangle\big\}+o_\ell(1).                    \tag{3167}
$$
对第一项，初始 R99 多项式及 R144 的静态逆按 (3155) 用 $s=C(b_0+2)$；本轮 (3165) 仅增加固定次数的小多项式和固定次数的静态逆，故费用至多 $\delta n^{-1/2+o(1)}$。对第二项，$u'$ 是居中的二次位置场，$h$ 的次数固定。用 (3151)、(3161) 得 $\|Y_4\|_{[s]}\le (\delta/\epsilon)\exp[C(s+8)\log(s+8)]$，包括混合动量导数。此处没有 $d_n$ 因子。用 [R45 (675)–(676)](ROUND45_FACE_RETURN.md) 取 $s=C(b_1+2)$，经真实两面分部并除以 $\sqrt n$，费用至多 $\delta^{1-o(1)}/(\epsilon\sqrt n)=o_\ell(1)$。两个深度均趋于无穷。未把条件期望移进张量逆。

固定以上线性逆及 Riesz 代表，写 $\mathcal Y$ 为从 $u'\in\mathcal U$ 生成的四阶动量测试的像。剩余绝对值至多
$$
 {C_\ell\delta\over\sqrt n}\left(
   \epsilon\|P_{\rm const}\Pi^p_2 E_{b_0}x^*\|
   +\|\Pi^p_{3:\max(d_n,4)}E_{b_0}x^*\|
   +\epsilon^{-1}\|P_{\mathcal Y}\Pi^p_4 E_{b_1}x^*\|\right)+o_\ell(1).
                                                                    \tag{3168}
$$
$P_{\rm const}$ 仅取常系数二阶动量。新式与 R144 (3155) 可同时使用。在原角动量配对可能大的情况下，(3167) 允许直接估四阶读数；未估尽它，无权将角动量对热流的作用设为零。

## 5. 穿板窗内返回同一横向刚度的实际带号热流

把 $D=M^2$ 个横向波数分成实共轭相容的组，组内标签数 $s_g$ 按实秩计，$p_g=s_g/D$，$S_j=\sum_g p_g^j$。以 [R143 (3143)](ROUND143_INTERIOR_CURRENT.md) 的内截面 $a$ 及时间区间 $[s,2s]$ 的原热流为例。浴从组 $g$ 发射，读同一组的截面流，再对 $g$ 相加。对同浴 Hartree 插值的首个力插入，沿用真实热流的面积归一，有
$$
 \left|\sum_g\partial_{\lambda+}J_{a,s}^{g,g}(0)\right|
       \le C\,{\epsilon(n+1)\over s}\,S_2 .                          \tag{3169}
$$
这是逐组代入 (3143) 的两只谐脉冲及 (3144) 的带号截面积分，不将逐时流量取绝对值。对实际两浴三角净热同样可用 [R127 (2939)](ROUND127_SLOW_FACE_RESPONSE.md)。

现计入任意多次四阶驻留。取 [R117 (2803)–(2804)](ROUND117_COLLISION_MEMORY.md) 在原净热中精确分出的所有 $2\to4\to2$ 交替项 $V_t^{(l)}$。一次真正换了横模才开启新的段，换到同组的另一标签也开新段。$\mathcal R_h$ 为新段有至少 $h$ 次返回已经出现过的组。则对固定 $h\ge1,B_0<\infty,0<\theta<4/5$，
$$
 \sup_{0<t\le B_0n}\left|\sum_{l\ge1}V_t^{(l)}[\mathcal R_h]\right|
       \le C_{B_0,\ell,h,\theta}\, S_{h+1}^{\,\theta}.              \tag{3170}
$$
改进的是带原浴读数的标量界，不能给任意归一端源作相同替换。在 (2804) 对外端分部之后，两端的热源原像 $z_L,z_R$ 分别满足 $\|P_k z_{L,R}\|\le C n\sqrt{r_k/D}$，其中 $r_k\le2$ 为共轭轨道的实秩。证明是对 Hartree 自身在 [R136 (3054)](ROUND136_ZERO_AGE.md) 的二次系数积分取同浴正负面源，正的两面耗散夹出每个算子块范数至多 $C/M$；块的相空间维数至多 $2(n+1)r_k$，换到 R117 的源再乘 $\sqrt n$。该界同时适用于反演源及任一随后谐传播的端段，因为横模不混且能量收缩。

固定 $l$ 次驻留和 $e$ 个换模位置。用 [R127 §6](ROUND127_SLOW_FACE_RESPONSE.md) 枚举前 $h$ 次返回及其首次位置，固定组相等条件的连通分量是星形，边数之和为 $h$。若分量有 $a$ 个不同位置，全标签平均后付 $S_a$。具体地，在每端投影后用前段的界，每个真正换模核用 $C\epsilon^2 D^{-1}(1+d)^{-2/3}$，留模块用 (2941)。端点角、边上的总时间权有界。$e+1$ 个自由段在无条件下有至多 $D^{e+1}$ 种赋值；外侧归一和两端块界留 $Cn/D$，$e$ 个换模核的 $D^{-e}$ 恰消去其余个数。将计数放宽到整个复标签集、丢弃互异条件只增加绝对和，最多付 $C^l$ 的有限共轭重数。等组约束于是只付各分量 $S_a$ 的乘积。因 $S_a S_b\le S_{a+b-1}$（对 $p_g$ 依概率 $p_g$ 取两个递增幂的协方差），该积至多 $S_{h+1}$。

另一条界保留所有符号，按 R127 的随机颜色与独立符号投影精确执行首次与同组条件。各换模时间幂为 $7/3$，留模为 $7/6$。两界按 $\theta$ 插值后换模幂为 $7/3-5\theta/3>1$。逐个积分各驻留，另 $l-1$ 个二次段留单形费用 $t^{l-1}/(l-1)!$。对换模位置与首次位置求和，额外至多 $C^l(l+1)^{2h}$，由 $n\epsilon^2=O_\ell(1)$ 得 (3170)。相等条件只加于外部二次段，内部四线完整；真实 Duhamel 余项仍在 (2803)，未用交替子和替代全部高阶动力学。

按法向刚度 $\mathfrak m=5-2\cos k_2-2\cos k_3$ 的精确值分组，[R141 (3118)](ROUND141_SIGNED_CHANNEL_RETURN.md) 给除 $\mathfrak m=5$ 外每组绝对有界，特殊组至多 $2M$。因此
$$
 S_{h+1}\le C_h\{D^{-h}+M^{-(h+1)}\}.
                                                                    \tag{3171}
$$
只计至少 $h$ 次返回非特殊旧组时也有 $O(D^{-h\theta})$ 的热流界。为避免对任意多次特殊返回作枚举，可把特殊组的每个出现都视为一个只使用一次的名字；在 R127 首次位置的颜色检验中，为特殊组在各段用独立颜色，指定相等边两端另投影到非特殊组。这样全色检验保留首次条件，算子费用不变。在绝对计数中每个有边分量只求非特殊 $g$，至多 $(C/D)^{a-1}$，单点仍任意。一般 (3171) 已将首次精确返回的旧 $M^{-\theta}$ 改进到 $M^{-2\theta}$。

若按宽 $\Delta>0$ 的半开刚度区间分组，任取网格起点，亦有
$$
 S_{h+1}\le C_h\,(\Delta+M^{-1})^h .                               \tag{3172}
$$
均匀圆上的角取到最近格点，所得离散标签均匀；连续和离散刚度相差至多 $C/M$。对 $a=h+1$ 个独立角对，离散值在同一组则所有连续刚度在第一个值的 $w=\Delta+C/M$ 邻域。连续刚度的密度 $f$ 是两个缩放的反正弦密度卷积再平移；单因子属于所有 $L^p,\ p<2$。Young 不等式取 $p=2a/(a+1)$，得 $\|f\|_a\le C_a$。再用 Hölder 和卷积的 $L^1$–$L^a$ 界，所求概率至多 $\int f(x)(1_{[-w,w]}*f)^{a-1}(x)dx\le(2w)^{a-1}\|f\|_a^a$。对 (3169) 亦可代 $h=1$。这些界保留真正的穿板时长，不把近刚度等同于任意内部共振或逐板无限等待。

## 6. 数值检验及下一步

[四次力矩代数](../scripts/check_quartic_torque_symbol.py) 先从角动量乘积张成二次应力，再分别构造 $H,W$ 两个完整系数矩阵。在指标维数 2、3、4、5 上，[四组实际奇异值](../scripts/round145_quartic_torque_symbol.json) 给最小平方 144、108、72、72；$\|W^\top W-12H^\top H\|$ 的最大元小于 $10^{-13}$。这些是有限维检查，(3160) 的常数来自证明。

[真实三维轨道](../scripts/check_torque_heat.py) 在 $(n,M)=(4,2),(5,3)$ 各取 1024 条独立等温 Gibbs 初态与真实面浴噪声。用两种步长 $1/24,1/12$ 共噪声传播原方程的温差切向量，读取 $n,3n$。对距两面各一层的横向相邻点 $(x,y)$ 和动量 $(u,v)$，取镜像半差。$L=xv-yu$ 的真实力矩为 $\tau=yF_i-xF_j$，内部逐轨道满足 $\frac{d}{dt}(L^2-x^2-y^2)=2L\tau-2(xu+yv)$。另用 (3162) 形式的两站散度零测试，取 $\beta_{ji}=xy^3-x^3y=-\beta_{ij}$，在轨道上比较 $h\cdot p$ 的端点变化与其生成元积分。这个原始四次测试仅检验散度零方程，未作理论构造中消除低次矩的加权散度。

在 $t=3n$，居中角动量平方的平均响应分别为 $0.03069\pm0.00129,0.03248\pm0.00071$。角动量方程的细步积分残差为 $0.0000186\pm0.0000013,0.0000111\pm0.0000005$，粗步分别再增加 $0.0000562,0.0000327$，积分步长偏差可见。[完整数据](../scripts/round145_torque_heat.json) 记录实际晶格总力矩、其中的现场四次力矩、另一只散度零应力及两种余额，误差条仅为一倍轨道标准误。小板实验没有测量增长尺寸的 DC。

[刚度计数和截面首项](../scripts/check_mass_return_heat.py) 对 10 个横宽用分圆多项式精确分组，同时在三块谐板计算相同刚度或相同区间发射、接收的首个力插入。一边积 (3143)，另一边微分二次协方差方程，将各组实际温差位置方差平均后放回对应接收通道。[九组带号读数](../scripts/round145_mass_return_heat.json) 的两算法细步差至多 $9.6\,10^{-9}$。$(n,M)=(4,5)$ 的 $[n,2n]$ 内截面，全通道为 $0.00063779$，只保留相同刚度为 $0.00012160$。$M=128$ 时最大组占比为 $0.015503$，而实际 $S_2=0.00070979$。没有以标签计数单独证明任一热流项的符号。

**主线变化。** 对真实逐板电导，(3167) 已把所有角动量乘积转入一组确定的深部四阶动量读数，常系数二阶源另降一阶 $\epsilon$。下一步需控制这组四阶与普通高阶的实际带号和，尤其是它们经同一真实晶格力产生的交叉。穿板窗内排除旧刚度组的估计只适用于 (3170) 所列交替项。尚未得到 $G_n-G_\ell\to0$，未独立复核上游全链，未运行 Lean 或 CI。
