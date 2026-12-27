# 第五十七轮　联立两种动量奇偶后消去哪一段放大

目标仍是两面浴三维原板先取稳态净热导数，再取指定尺寸极限和厚板极限。

本轮攻[式 (1050)](ROUND56_CROSS.md) 中两个和的差。问题是同一个小体力能否通过很大的奇偶交叉改变热读数。

动作是同时保留这个力的两种动量奇偶，并把两种返回在同一个真实端面内积中归一化。

用 (1019) 的原方程误差和[第 51 轮](ROUND51_STATIC_CUTOFF.md)的短时控制。须重新支付多右端、未截断反向解和静态矩阵误差。

只删去可以合计估计的方向。两种筛选所用的矩阵可能不对易，下面保留其顺序。不要求奇偶热权分别趋零。

代回后，弱端面响应和相对端面耗散很大的奇偶耦合都可消去。还需识别强端面响应经有界相对耦合返回后的带号和。

## 1. 结论

取 $M\asymp n$，$n\epsilon^2\to\ell\in(0,\infty)$，真实单位温度 Gibbs 实内积，标量取原对称性，特别是法向镜像奇，因而居中。用 $K=-nL$，$X=\sqrt n\,\partial_{p_F}$，$K+K^*=2X^*X$，$\Theta K\Theta=K^*$，其中 $\Theta$ 反转动量。$B=X^*h$，$h_i=\eta_i p_i/(2M)$，$\|h\|^2=1/2$。按[式 (830)](ROUND50_RESONANT_ACTIONS.md)，每板先取的真实单位面积稳态热导数是 $G=1/2-\langle B,u\rangle$，$Ku=B$。取 (1019) 的有限多项式
$$
 Kp=B+w,\quad \|p\|+\|Xp\|\le C,\quad \|w\|\le C\delta,\quad
 g=1/2-\langle B,p\rangle\longrightarrow G_\ell^{\rm kin}(0+).
 \tag{1052}
$$
这里 $\delta=\exp(-b\lceil(\log n)^{1/100}\rceil)$。用 $V$ 表示次数四至 $d$ 的真实正交阶之和，$d$ 同 (1019)。也可以用其内任何包含 $w$、在 $\Theta$ 下不变的子空间，甚至只用 $w$ 的两个奇偶部分。记 $\Pi$ 为投影到 $V$，$J=\Theta|_V$。

下文构造两个矩阵和一个向量。$D$ 是从单位体力到端面响应的平方 Gram，按奇偶分块。$C_\lambda$ 对称、只有异号块，是消去量纲后两侧之间的交叉。$H_\lambda$ 是在同一尺度下读出的净热投影。令
$$
 P=\mathbf1_{D>m},\qquad Q=\mathbf1_{|C_\lambda|\le R},\qquad
 T_\lambda=J+C_\lambda,\qquad H'=PH_\lambda .
 \tag{1053}
$$
对 $\lambda,m,R>0$ 有
$$
 \boxed{\displaystyle
 G-g=-\langle QH',T_\lambda^{-1}QH'\rangle+
 O\left(\lambda^{-1/2}+\sqrt\lambda\,\delta
                 +\sqrt{m/\lambda}+(1+R^2)^{-1/2}\right).}
 \tag{1054}
$$
常数与各矩阵维数无关。也有相同精度的**整个端面向量**公式。第 5 节给出只用有限 Gibbs 矩的版本，另加小于任意固定 $n^{-An}$ 的费用。特别可在那个版本里直接按计算所定义的准确实矩阵划分两段，无须证明临界点附近有谱隙。

例如取
$$
 \lambda=\delta^{-3/2},\qquad m=\delta^{-1},\qquad
 R=\delta^{-1/4}.
 \tag{1055}
$$
总误差为 $O(\delta^{1/4})$。也可先给定任意 $m=o(\delta^{-2})$，取 $\lambda=\sqrt{1+m}/\delta$ 和任意趋于无穷的 $R$。只读端面放大大于 $\sqrt m$ 的热输入。此后所有相对交叉大于 $R$ 的成对方向，合起来至多改变读数 $O(1/R)$。原始放大可以很大。这一上端删除用到了两种面条件对应的**同一个**力。

## 2. 在真实端面上联立两个返回

仅为证明，记 $Yv$ 为 $K y=v$ 的居中强域解，$v\in V$。由[式 (309)](ROUND31_LOW_FREQUENCY.md) 对这些数据逐板积分可得，未要求跨板有界逆。定义
$$
 E=XY,\qquad D=E^*E,\qquad F=\Pi\Theta Y,\qquad
                  H_0=E^*h .
 \tag{1056}
$$
这里下标零仅标记尚未归一化的热向量，$H_0$ 单独定义。由反演和强域能量，
$$
 F=F^*,\qquad JF+FJ=2D,\qquad
 F=\begin{pmatrix}D_+&N\\N^*&-D_-\end{pmatrix},
 \qquad D=\operatorname{diag}(D_+,D_-).
 \tag{1057}
$$
例如 $\langle a,Fb\rangle=\langle KYa,\Theta Yb\rangle
=\langle Ya,\Theta b\rangle$。将 $a,b$ 分别换成反演再相加即得能量式。特别两个端面像正交，尽管端面向量本身一般没有确定的动量奇偶。

这里与 (1050) 有直接的向量联系。按[式 (333)](ROUND33_SIGNED_TAIL.md) 的面反演记 $J_F=-\Theta$。$Yw=p-u$，所以 (1049) 的误差所比较的精确差为 $J_F Ew$（有限时间及近面误差另计）。若 $v$ 是 (1045) 的面向量，配有标量 $y(v)$，由 (1046)
$$
 \langle v,J_F Ea\rangle=\sigma\langle y(v),a\rangle
                 \qquad(a\in V).
 \tag{1058}
$$
故 $J_F E$ 在这些方向的读数确为原来的两个有号返回，已把 (1047) 两侧互消的次数权去掉。此处一直保留完整端面。特别没有把 (1046) 有限空间外的所有体力响应都假设为小。

以下三式在每板精确成立，
$$
 \begin{aligned}
 G-g&=\langle h,Ew\rangle,\\
 H_0&=\Pi\Theta u=\Pi\Theta p-Fw,\\
 E^*(2Xp-h)&=\Pi p+FJw .
 \end{aligned}
 \tag{1059}
$$
第二式把 $B=K^*\Theta u$ 与 $Yv$ 配对。第三式将 $2\langle XYv,Xp\rangle$ 用对称部分展开。注意 $FJ$ 和 $JF$ 的差别。

从末行减去第二行左乘 $J$，得
$$
 Dw=\binom{-E_+^*(h-Xp)}{E_-^*Xp},\qquad
 Ew=-\mathsf P_{\operatorname{ran}E_+}(h-Xp)
                 +\mathsf P_{\operatorname{ran}E_-}Xp ,
 \tag{1060}
$$
$E_\pm$ 为限制到相应体奇偶的列。最后一式在各像上取正交投影，包括有核的情况。这也解释了为什么两侧一般不能互相换号或只保留一侧。对 $D\le m$ 的全部输入，$\|E(I-P)w\|\le C\sqrt m\,\delta$。由正交性，(1060) 中两个已知面向量在相应弱响应像上的投影也有此界。但仅凭这一式，不能删去两侧各自强响应中耦合很大的部分。

## 3. 交叉很大时两侧必须一起小

令
$$
 \begin{aligned}
 S&=(D+\lambda I)^{-1/2},\quad U=ES,\quad H_\lambda=U^*h,\quad z=S^{-1}w,\\
 C_\lambda&=S(F-JD)S
       =\begin{pmatrix}0&C\\C^*&0\end{pmatrix},\qquad
 C=(D_++\lambda I)^{-1/2}N(D_-+\lambda I)^{-1/2}.
 \end{aligned}                                                     \tag{1061}
$$
$\lambda$ 只用来选内积，未给原板加任何动力学项。$U$ 是收缩，$\|H_\lambda\|\le1/\sqrt2$。因 $J$ 与 $S$ 对易而与 $C_\lambda$ 反对易，
$$
 T_\lambda=S(F+\lambda J)S,\qquad
 T_\lambda^2=I+C_\lambda^2,\qquad
 \|T_\lambda^{-1}\|\le1 .
 \tag{1062}
$$
特别 $Q$ 与 $T_\lambda$ 对易。将 (1059) 的第二行左乘 $S$，得
$$
 T_\lambda z=-H_\lambda+r,\qquad
 r=S(\Pi\Theta p+\lambda Jw),\quad
 \|r\|\le C(\lambda^{-1/2}+\sqrt\lambda\,\delta)=:e_\lambda .
 \tag{1063}
$$
这里的右端估计没有 $Y$ 的范数。于是即使不作热读数，也有
$$
 \|(I-Q)z\|^2
 \le \frac{(1/\sqrt2+e_\lambda)^2}{1+R^2},\qquad
 \|Ew+U T_\lambda^{-1}Q P H_\lambda\|
 \le e_\lambda+\frac{\|h\|}{\sqrt{1+R^2}}
                +\sqrt{\frac m{m+\lambda}}\,\|h\| .
 \tag{1064}
$$
第二式用 $Ew=Uz$ 和 $\|U(I-P)\|\le\sqrt{m/(m+\lambda)}$。再与 $h$ 配对，左槽也可投影到 $P$，多一次相同的小费用，得到 (1054)。若先对两侧交叉分别取绝对值，缺少 (1062) 控制的逆，不能从小的 $\|w\|$ 直接推出 (1064)。

**筛选的次序。** 式 (1054) 先从热向量中去掉 $D$ 小的输入，再按完整的 $C$ 作奇异值分解。求 $C$ 和它的奇异向量时，必须包括弱响应列，也包括 $E$ 的核。举例说，二维块 $D=\operatorname{diag}(1,0)$，$N$ 很大，若先删第二列再求逆，会把 $(T_\lambda^{-1})_{11}=1/(1+N^2/(\lambda(1+\lambda)))$ 错换成一。这里只说明矩阵运算。也不主张两次筛选与 (1047) 的筛选可以逐项叠加。

**保留项的显式形式。** 对每个成对奇异值 $c_i$，取定实左右向量使交叉为 $+c_i$。记 $a_i,b_i$ 为 $H'$ 在这两个方向的坐标。核方向也列入，取 $c_i=0$，缺侧补零。则 (1054) 主项是
$$
 \boxed{\displaystyle
 \sum_{c_i\le R}
   \frac{b_i^2-a_i^2-2c_i a_i b_i}{1+c_i^2}.}
 \tag{1065}
$$
每项绝对值至多 $(a_i^2+b_i^2)/\sqrt{1+c_i^2}$，全部权之和至多 $1/2$。所以也可以**先固定** $R$，取板极限的上下极限后再令 $R\to\infty$。对于 $c_i\le r_0$，去掉混合项及分母修正的总费用至多 $(r_0+r_0^2)/2$。很小的相对耦合仍可通过两个纯平方的差起作用。中间有界段必须保留混合项。

例如若某子列 $|G-g|\ge d_0>0$，取 (1055) 的 $\lambda,m$，再固定足够大的 $R$ 使 $1/(2\sqrt{1+R^2})<d_0/4$。在该子列充分后面，$c_i\le R$ 的热平方权之和至少 $d_0/2$，而且它们的带号和绝对值至少 $d_0/2$。这排除了仅靠跑向无穷的相对交叉维持一个有限非零偏差的机制。特别，如果任何固定有界段上的热权都消失，则连 $\|Xp-Xu\|$ 也趋零，由 (1064) 即得。对标量只需 (1065) 的带号抵消。

## 4. 只取实际两列时可进一步判别

取实际 $w=w_++w_-$，投影按动量反演。令 $V$ 就由这两个向量生成。缺列时将其有关读数置零。记
$$
 x=\|Ew_+\|^2,\qquad y=\|Ew_-\|^2,\qquad
 t=\langle w_+,F w_-\rangle,\qquad
 L_\pm=\lambda\|w_\pm\|^2 .
 \tag{1066}
$$
由 (1059)、(1060) 有
$$
 \begin{aligned}
 G-g&=-x+y-2t+\langle w,\Theta p\rangle,\quad
          x+y=\|Xp-Xu\|^2\le C,\\
 |x+t|&\le\|h\|\sqrt x+\|p\|\|w_+\|,\qquad
 |y-t|\le\|h\|\sqrt y+\|p\|\|w_-\| .
 \end{aligned}                                                     \tag{1067}
$$
所以 $t$ 一致有界，且任一纯平方消失时 $t$ 也消失。若 $x\to0$，只可能有非负的极限偏差，若 $y\to0$ 则只可能有非正的极限偏差。若两者都不小，尚须计入 $t$。直接拿 $x+y$ 当成热偏差会同时丢掉一个符号和一个交叉。

两列均在时，(1061) 在单位基中的唯一交叉奇异值是
$$
 c=\frac{|t|}{\sqrt{(x+L_+)(y+L_-)}} .
 \tag{1068}
$$
由 (1062)–(1063) 在整个二维空间上的等式，
$$
 (1+c^2)(x+y+L_++L_-)=\|H_\lambda-r\|^2
                          \le (1/\sqrt2+e_\lambda)^2 .
 \tag{1069}
$$
因此若有非消失偏差，两列都存在的子列上 $c$ 必须有界（在偏差绝对值有正下界的子列上）。至少一列还须有 $\|Ew_\pm\|$ 有正下界，从而在该列的单位输入上，端面放大至少达到常数乘 $\delta^{-1}$。这两条同时限制原板的可能异常。只考察 $|t|$ 或任一未归一化的逆矩阵元都会漏掉这种区别。

若在这里想用任何一列的弱响应来排除**整个**差，(1067) 已说明障碍。下面的有限例还检验了混合项的实际大小。这里仅选取两个读取方向。对每个方向的 $Y$ 仍含原无限层返回，未将动力学压到这两列。

## 5. 不用未知原逆作输入的有限实现

固定任意 $\eta>0$，令
$$
 j=2\lceil n^{(9/4+\eta)n}/2\rceil,\qquad
 L_j=K|_{\deg\le j}:\{\deg\le j\}\longrightarrow\{\deg\le j+2\}
 \tag{1070}
$$
在原标量对称空间内取真实正交坐标。由固定板混合，无居中右核。以下 $\mathcal E_A$ 指对每个固定 $A>0$ 均为 $O_A(n^{-An})$，对线性映射取算子范数。计算
$$
 \widehat Y v=\Theta L_j(L_j^*L_j)^{-1}\Theta v,\quad
 \widehat E=X\widehat Y,\quad
 \widehat D=\widehat E^*\widehat E,\quad
 \widehat N=\tfrac12(\Pi\Theta\widehat Y+
                        (\Pi\Theta\widehat Y)^*)_{+-}.
 \tag{1071}
$$
右端 $\Theta v$ 按 $L_j$ 的定义域编码（次数至 $j$）。矩形正交分解可替代正规方程。此处用 (889) 时要对一般 $v$ 补上反演。按 (1061) 用 $\widehat D$ 的两个对角块和 $\widehat N$ 组装归一化。为保持端面归一化的准确收缩性，下面明确处理有限误差引起的非正交。

一种方便做法是先用完整 $\widehat D$ 定义
$\widehat S_0=(\widehat D+\lambda I)^{-1/2}$，
$\widehat U=\widehat E\widehat S_0$，
$\widehat H=\widehat U^*h$，故 $\|\widehat U\|\le1$。筛热输入时也用完整 $\widehat D$。只在交叉块归一化时用两个对角块各自加 $\lambda I$ 后的逆平方根，夹住 $\widehat N$ 得 $\widehat C$。按 (1062) 用这个交叉块和它的转置构造 $\widehat T$，仍有 $\|\widehat T^{-1}\|\le1$。

**多右端精度。** 对 (1052) 所用的整个 $V$，
$$
 \|\widehat Y-Y\|+\|\widehat E-E\|=\mathcal E_A,\qquad
                   \|Y\|+\|E\|\le n^{C n}.
 \tag{1072}
$$
这里及以下复用 (875)、(882)–(892) 的逼近证明，给出所需适配。

1. 对单位 $v\in V$，任意固定 $k,p_0\ge2$，$\|v\|_{W^{k,p_0}}\le n^{o(n)}$。具体地，用 (886)、(892) 中的径向乘法和分部导数界，在次数至 $2d+2k+6$ 上，每次乘坐标或坐标微分的二范数费用至多 $n^C$。把任一阶至 $d$ 的导数多项式从变量点有限 Taylor 展开到原点，对项的绝对值作 Gibbs 积分，如[式 (985)](ROUND54_HIGHER_WEIGHTS.md)（这里不加辅助势），得到每个单项系数至多 $n^{C(d+1)}$。项数同阶。每坐标有一致次高斯尾，由强凸和对称性，亦可用 (311) 的多项式前因子。对每项用 Hölder 及至 $p_0 d$ 阶的矩即可。固定阶求导及坐标求和不影响结论。
2. 记 $y=Yv$，另令 $y'$ 解 $Ky'=\Theta y$。按 (309) 及[第 51 轮第 3.2、6.1 节](ROUND51_STATIC_CUTOFF.md) 的插值，二者任意固定 $p_0$ 范数至多 $n^{C_{p_0} n}$，对单位输入一致。具体地，对第一次积分用 $v$ 的四范数给可积二范数衰减，和 $2p_0$ 范数收缩插值时取足够大的固定时间幂；第二次用第一次所得各矩重复。两次均在固定板先积分，第二次所需的均值零由镜像奇保证。由能量即得 (1072) 的粗界。
3. 所用短段恢复[第 51 轮](ROUND51_STATIC_CUTOFF.md)的微观时钟。对 $y=P_\tau y+\int_0^\tau P_s v\,ds/n$，短积分在固定阶和固定矩只有 $n^{o(n)}$ 费用，由第一步、平稳性、流变分 (875) 和 Hölder。于是 (882) 的逐次下降矩指数给 $y$ 的 $k$ 阶四范数至多 $n^{(9k/8+C_4+o_k(1))n}$，起始用八范数。对 $y'$ 的短积分用刚得的 $y$ 的各阶四范数和流变分，费用在三范数下保留同一个斜率 $9/8$。从三范数递推到二范数给 $y'$ 的 $k$ 阶二范数界，斜率仍为 $9/8$，常数项独立于 $k$。这里没有把两次积分的微分费用相乘。
4. 现在 (883)–(887) 的局部平移、箱外估计和两阶跨越界逐项适用。令 $P_j$ 为全部至 $j$ 阶的投影。两解在 $j/2$ 以上的二范数及 $\|K P_j y'-\Theta y\|$ 都是 $\mathcal E_A$，后式计入右端被截去的部分。又 $L_j^*\Theta y=\Theta v$，故 $\Theta\widehat Yv$ 精确等于 $\Theta y$ 到 $\operatorname{ran}L_j$ 的正交投影，二范数误差已有所需界。
5. 对 $X$，有限多项式 $\widehat Yv-P_j y$ 至多再付 $\sqrt{n(j+2)}$。对 $y-P_j y$ 用 $Ky=v$ 及 (887) 的同一两阶估计得到图范数误差 $\mathcal E_A$，再用强域能量。各步对所有单位 $v$ 一致，故得 (1072)。所有比较解仅在证明精度时出现。

**回代。** 对 $\lambda\ge1$，由 (1072)，$\widehat D-D$（包括两个异号块）、$\widehat N-N$ 都是 $\mathcal E_A$。逆平方根在此处按算子范数的误差也是 $\mathcal E_A$，可用
$$
 A^{-1/2}=\pi^{-1}\int_0^\infty t^{-1/2}(t+A)^{-1}\,dt
$$
和预解差公式，两逆各至多 $(t+1)^{-1}$。乘上各 $n^{Cn}$ 的量仍可由提高固定精度指数支付。故 $\widehat U-U$、$\widehat H-H_\lambda$、$\widehat T-T_\lambda$ 及两逆之差都是 $\mathcal E_A$。先在 (1063)–(1064) **未筛选**的式子中替换，得
$$
 \|Xp-Xu+\widehat U\widehat T^{-1}\widehat H\|
                         \le e_\lambda+\mathcal E_A .               \tag{1073}
$$
然后在有限矩阵内部重做两次删除。$\widehat P$ 用 $\widehat D$，$\widehat Q$ 用 $\widehat C$ 的对称异号块矩阵。$\widehat U$ 在 $I-\widehat P$ 上的界按构造成立，$\widehat Q$ 与 $\widehat T$ 对易。因此
$$
 \boxed{\displaystyle
 G-G_\ell^{\rm kin}(0+)
    =-\langle\widehat Q\widehat P\widehat H,\,
              \widehat T^{-1}\widehat Q\widehat P\widehat H\rangle
       +(g-G_\ell^{\rm kin}(0+))+O(\delta^{1/4})+\mathcal E_A}
 \tag{1074}
$$
用 (1055)。式中第二项只知 $o(1)$。这就证明了有限实现，并避免比较两个不连续的谱投影。由 (1070)，静态回代的充分次数从 (1045) 所用 (909) 的 $11/4+\eta$ 指数降到 $9/4+\eta$。第 51 轮已在此次数逼近原热标量，这里的新增用途是对整个低阶输入的两种返回作统一筛选。这一改进只针对指定原返回，(909) 对全部被动返回的界仍用原次数。即使只选两列，回代规模依然很大。准确实矩命题不提供浮点条件数保证。

## 6. 去掉无碰撞面项以后，两列分别能占多少

这里利用真实热输入，将 (1067) 进一步限制到两种已知的长记录读数。取[式 (1042)–(1043)](ROUND56_CROSS.md) 的 $y_0,v_0$。有 $K^*y_0=X^*J_F v_0$，$\|y_0\|\le C$。因此对整个 $V$，
$$
 E^*J_F v_0=\Pi y_0,\qquad
 \|U^*J_F v_0\|\le C/\sqrt\lambda .
 \tag{1075}
$$
所以 (1054)、(1074) 的热向量都可在归一化前用 $h-J_F v_0$ 代入，只多付 $O(\lambda^{-1/2})$ 和有限实现误差。这一步包括了很大放大的方向。

定义两个由试探直接给出的面向量
$$
 f=h-Xp,\qquad b=Xp-J_F v_0 .
$$
在本节 $b$ 表示面向量。记 $\xi=\delta+n^{-\gamma}$，其中 $\gamma$ 如 (1041)。由 (1052) 的实能量、(1043) 及 $\langle v_0,J_F Xp-h\rangle=\langle y_0,w\rangle$，
$$
 \|f\|^2=g+O(\xi),\quad \|b\|^2=C_{\rm free}-g+O(\xi),
 \quad \langle f,b\rangle=O(\xi) .
 \tag{1076}
$$
依 (1038)、(1041)，取记录长度 $\delta^{-1}$ 个穿板时间，还可将 $b$ 换成 $J_F b_{\delta^{-1}}$，将 $f$ 换成 $J_F(h-e_{\delta^{-1}})$，范数误差 $O(\sqrt\delta+n^{-\gamma})$。这给出了不需知道原稳态的两个读出。

令 $a_+=Ew_+$、$a_-=Ew_-$。由 (1060)、(1059) 及 (1075)，
$$
 \begin{array}{c|cc}
       &a_+&a_-\\ \hline
 f &-x&-t+O(\delta)\\
 b &-t+O(\delta)&y+O(\delta)
 \end{array}                                                       \tag{1077}
$$
各格为内积。例如 $\langle h,a_+\rangle=-x-t+O(\delta)$，减去 $f$ 和 $J_Fv_0$ 的配对就得到左下格。这里两列正交。故
$$
 \begin{aligned}
 0\le x&\le g+O(\xi),\qquad 0\le y\le C_{\rm free}-g+O(\xi),\\
 t^2&\le y(g-x)+O(\xi),\qquad
 t^2\le x(C_{\rm free}-g-y)+O(\xi).
 \end{aligned}                                                     \tag{1078}
$$
不用除以可能很小的列范数。直接将 $f+a_+$ 与 $a_-$ 配对、$b-a_-$ 与 $a_+$ 配对，用 Cauchy 即可。特别在任何一侧耗尽其可用平方量的子列上，混合项也消失。若两侧都只占一部分，则这两个不等式仍允许非零混合。

在任一固定 $\ell$ 的聚点上，以同一字母记极限，(1067)、(1078) 还给
$$
       (\sqrt y-\sqrt{g-x})^2\le G\le
       (\sqrt y+\sqrt{g-x})^2,\qquad g=G_\ell^{\rm kin}(0+).
 \tag{1079}
$$
故在随后厚板极限，若要让所有聚点连 $G=O(1/\ell)$ 都满足，就必须且只需所有这些聚点有 $y=O(1/\ell)$，因为[式 (262)](ROUND27_KINETIC_DC.md) 给 $g$ 的阶。正号列 $x$ 已自动有此阶。这里的 $O$ 对所取聚点一致。即使证明了这一阶，仍要识别系数，而固定 $\ell$ 原板识别要求 $y-x-2t=0$。没有交换两个极限。

## 7. 有限核对及未付项

[脚本](../scripts/check_paired.py)和[结果](../scripts/round57_paired.json)复用第 56 轮的真实矩组装。先用单横点、两层至八次、三层至六次、$\epsilon=0.2$，另留出三层 $\epsilon=0.12$。各做 96、128 点位置求积。只为核对代数，把各有限方阵当作参考全空间，用其对称部分的正平方根实现 $X$，二次压缩解作 $p$，读取四次。另用去掉最后一阶列的矩形矩阵核对 (1071) 的反演和投影。测试特意取 $\lambda=0.025,m=0.04,R=0.85$ 使两次筛选都发生，保留 (1063) 的实际余项。

| 参考方阵 | $y-x$ | $-2t$ | $G-g$ | $\|PQ-QP\|_{\rm HS}$ |
|---|---:|---:|---:|---:|
| 两层，0.2 | −0.000585 | −0.000330 | −0.000914 | 0.100 |
| 三层，0.2 | −0.000754 | −0.000087 | −0.000840 | 0.649 |
| 三层，0.12 | −0.000357 | −0.000056 | −0.000414 | 0.633 |

这里 $\langle w,\Theta p\rangle$ 按次数为零。只取纯平方的尝试在这三例中均漏项。投影也确实不对易。所有检查的最大等式误差或不等式超出量低于 $1.6\,10^{-13}$。改变求积后所比较标量的最大变化小于 $4.3\,10^{-15}$。本轮与第 56 轮的脚本复跑均与各自记录逐字节一致。依赖 NumPy，浮点环境变化可能影响末位。这些结果没有区间包围。小板余项不可忽略，例如首行筛后主项约为 $-0.000271$。这些测试不能判断大板混合项是否消失。

~~~sh
set -eo pipefail
export OPENBLAS_NUM_THREADS=1
python3 -B check_paired.py | cmp - round57_paired.json
python3 -B check_common_time.py | cmp - round56_common_time.json
~~~

**正确性范围。** (1054)、(1064)、(1074) 和 (1078) 是基于所引结果的纸面推导。全程用原 Gibbs 和原板动力学，未转移全体积密度，未改变 $A_3$。本轮要区分两种端面投影次序以及是否漏掉交叉，有限静态矩阵可以直接检验。既有长度的微观轨道不能读出这里先取零点的两个列范数，未新增微观模拟。未独立审稿，未运行 Lean 或 CI。

**主线变化。** 先前 (1050) 中每侧放大很大的方向都可能保留。现在对同一输入，(1064) 消去了相对交叉趋于无穷的整段，连端面向量误差也可合计控制。(1074) 只剩强端面响应的热权经过有界相对交叉后的带号和，(1078) 又限制了实际两列各自及交叉所能占的量。尚未证明该和趋零。

下一步直接攻 (1077) 的负号列 $a_-$ 在 $b$ 上的投影。$b$ 可以换为 (1040) 的真实四次力在长记录上的面读数，用 (1058) 对照零点负号面条件下的截面热流，检验该列的平方量和在 $f$ 上的混合量是否恰好补偿正号列。优先处理这一列的另一个理由是 (1079) 所示的厚板阶数缺口。不能从可控记录的时长推出这一步。
