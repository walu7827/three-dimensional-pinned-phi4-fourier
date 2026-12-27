# 第三十九轮　从窄频积分中删去非共振二次项，并在完整方程中撤去一部分宽度

目标是 (430)、[式 (453)–(456)](ROUND38_ZERO_WIDTH.md) 的跨板零频差。仍用实际 Gibbs，$D=M^2,\ N=n+1,\ M\asymp n,\ \epsilon^2n\to\ell\in(0,\infty)$。宽度 $s$ 用物理时间计。

关口是即使将二次传播改为静态求解，(453) 中延拓的平方范数仍可能在整段小宽度上产生有限贡献。

本轮从真实四次返回的三条同点腿入手。用自由板的三维色散控制这个读取，再用真实二次方程估计每个宽度的非共振分量。

调用 (35)、(173)–(176)、(244)、(309)、(412)、(422)、(427)、(430)、(434)。除实际方程外，还须在改变宽度作用空间后重新估计解，否则无法撤掉平方范数修正。

分别证明整段积分的绝对误差界和求解中的静态消元。前者要支付可能有 $O(n\log n)$ 个对数尺度，后者只在比较端点时使用。两处阈值不同。

代回见 (464)、(469)。在第二个结论中，静态消去部分只通过零宽度算子返回，连 (444) 的 $W-I$ 也可以撤去。高阶传播及足够接近共振的部分仍须估计。

## 1. 从原四次自相关出发

沿用 (433) 的实对称空间，$T=-L,\ \Theta T\Theta=T^*$，$\partial$ 只取面动量梯度。取 (422) 的 $Y=Y_n$，它在真实第四正交阶且 $\Theta Y=Y$。记
$$
 u_s=(s+T)^{-1}Y,\qquad A_n(s)=\langle Y,u_s\rangle .
$$
由 (244)、(427)，$0<s\le 1/n$ 上
$$
 \|\partial u_s\|^2+s\|u_s\|^2=A_n(s)\le C_\ell,\qquad
 A_n(0)-A_n(a)=\int_0^a\langle\Theta u_s,u_s\rangle\,ds .
 \tag{457}
$$
积分来自对实宽度求导。为估计整段，记录
$$
 \int_0^{1/n}\|u_s\|^2\,ds\le C_\ell N\log(2N).                 \tag{458}
$$
事实上 (309) 及 $\|Y\|_4\le N^C$ 给每板一致于 $s$ 的界
$\|u_s\|\le\exp(C_\ell N\log(2N))$。这里粗多项式矩界直接由 (408)–(409)、(421) 和 (303) 对各单项用 Hölder 即得，$\epsilon^{-1}=O_\ell(\sqrt N)$。将平方界与 $C_\ell/s$ 取小再积分。由同一混合估计，(457) 的零端存在。以下 $a$ 最终取 $\alpha\epsilon^2$，$\alpha$ 充分小。

## 2. 任一解中三条同点腿的代价

记 $\Pi_j$ 为真实第 $j$ 正交阶投影。对固定偶数 $j$，先用**原刚度** $K$ 的能量坐标 $(K^{1/2}q,p)$，以 $O_j x_j=\Pi_j x$ 记最高次系数及其真实正交实现。张量用含 $j!$ 的普通平方范数，不除体积。$\mathcal K_j$ 是刚度 $K$ 的无摩擦保守部分（取 $T$ 的号）在这些系数上的反对称旋转和。$U_j(t)=\exp(t\mathcal K_j)$。

对 $x\in D(T)$ 写 $g=Tx$，$B_x=\|g\|+\|\partial x\|$。有
$$
 \|\mathcal K_j x_j\|\le C_j(B_x+\epsilon\|x\|).                 \tag{459}
$$
若只在一部分方程中知道 $g$，以下也会用测试受限版。给出细节。

* 在这些坐标下，真实 Gram 与单位阵相差 $O_j(\epsilon)$，由 (173) 及 $K_H-K=O(\epsilon)$。两套能量坐标的线性变换和逆都与恒等相差 $O(\epsilon)$，其固定张量幂同样如此。$\|\partial O_j v\|\le C_j\|v\|$，例如用面 OU 数算子在动量 Hermite 次数至多 $j$ 上的界。
* 将 $T^*$ 作用于 $O_j v$，把面 OU 项在配对中单列为 $\langle\partial O_jv,\partial x\rangle$。余下的保守项与 $-O_j\mathcal K_j v$ 的真实范数差至多 $C_j\epsilon\|v\|$。这由 (175) 及相邻两阶的有界升降映射给出。具体地，面 OU 数算子自伴且保持每个次数过滤空间，因此恰保持真实正交阶，最高次就是对应的面计数矩阵。撤去它后只需把 $K_H$ 的旋转换到 $K$ 坐标并改刚度，费用为 $O_j(\epsilon)$。动量反转给伴随的符号。
* 用 Gram 界将主项配对换成系数内积，误差仍为 $C_j\epsilon\|v\|\|x\|$。对单位 $v$ 取上确界即得 (459)。若 $v$ 只在 $|\mathcal K_j|$ 的一个谱子空间中取值，左边取相应投影即可，右边 $\|g\|$ 也只须用 $g$ 向这些真实测试张成空间的正交投影范数。特别地若 $x_j$ 本身在所选系数空间，左边仍是全范数。

写 $a_i$ 为线性形式 $q_i$ 在 $K$ 能量坐标中的列，$D_3$ 在三个指定位置用 $a_i^{\otimes3}$ 收缩，输出保留 $i$ 和其余腿，全部平方求和。对 $0<h\le n$，
$$
 \int_0^h\|D_3 U_j(t)v\|^2\,dt\le C_j\|v\|^2 .
 \tag{460}
$$
为见此，时间分析算子乘其伴随的两时核在所读三腿上为矩阵
$[\langle a_i,U_1(t-r)a_l\rangle^3]_{il}$，其余腿为酉旋转。立方以前矩阵算子范数一致有界，每项至多 $C(1+|t-r|)^{-7/6}$。后一界用 (35) 的零附加质量、振幅 $1/\Omega^2$。有限板取法向半格偶反射后周期 $2N$，横向周期 $M$。在 $|t-r|\le n$ 内只需有界个近像，远像由小复移线的 $\exp(C|t-r|-c|X|)$ 界求和，见[第三轮](ROUND3_RECEIVER_PAIR.md)和[第四轮](ROUND4_REFLECTED_PROPAGATION.md)的同一构造。这里使用无摩擦自由板。立方后绝对行列和至多是最大元乘原行列平方和，因而时间可积。两次 Schur 界证明 (460)。

对 $v= x_j$，将
$x_j=U_j(t)x_j-\int_0^t U_j(r)\mathcal K_j x_j\,dr$
在 $[0,h]$ 平均。对两项用 (460)，再取 $h=\epsilon^{-1}\le n$，得
$$
 \|D_3 x_j\|
 \le C_j(h^{-1/2}\|x_j\|+h^{1/2}\|\mathcal K_j x_j\|)
 \le C_j\big(\sqrt\epsilon\|x\|+\epsilon^{-1/2} B_x\big).
 \tag{461}
$$
对上一段末尾所说的受限方程也成立，前提是相应 $x_j$ 全在所选系数空间。此估计允许 $x$ 含任意高阶。

## 3. 真正回到二次时多得的因子

只对二次式改用 $H=(\mu qq^T)^{-1}$ 的能量坐标。写 $v_2$ 为 $\Pi_2 x$ 在这里的系数，$K_0$ 为 (434)–(435) 的旋转，$\mathcal E_\delta={\bf1}_{[\delta,\infty)}(|K_0|)$。记 $P_{2,\delta}$ 为**真实**正交投影到 $\mathcal E_\delta$ 的系数像。它与 $\Theta$ 对易。通常它不等于直接删去低频系数。

以二次式 $v$ 测试 $Tx=g$。由 (434)，二次对二次的保守部分精确为高斯系数配对 $\langle v,K_0 v_2\rangle$，不用真实 Gram 替换它。面项为 $\langle\partial O_2 v,\partial x\rangle$。余下只有 $T^*O_2v$ 的四次升阶项与 $\Pi_4 x$ 的配对。该项的最高次来自 $\pm\epsilon\sum_i q_i^3\partial_{p_i}$。因此其配对至多
$$
 C\epsilon\|v\|\big(\|D_3 x_4\|+\epsilon\|x_4\|\big).
$$
这里在 $K$ 坐标中用真实第四阶 Gram，单位阵部分恰收缩三条 $a_i$，误差用同点三腿映射的有界性和 (173)。乘在另一腿上的 $H,K$ 坐标变换一致有界。这个步骤同时用到精确二次型和真实第四正交阶。若第一项也只作 $O(\epsilon)$ 的 Gram 近似，会丢掉 (461) 带来的收益。

还需支付面项。对 $N^{-2}\le\delta\le1$，
$$
 \|\partial O_2 K_0^{-1}\mathcal E_\delta\|_{\rm op}
       \le C\delta^{-3/4}.                                       \tag{462}
$$
逆仅在所选谱上取。由 (412) 每条腿的面振幅至多 $C/\sqrt N$。每横模任一长 $w\in[N^{-2},1]$ 的单腿频率区间至多有 $C N\sqrt w$ 个指标。确实 $\theta_j$ 间距至少 $c/N$，余弦在 $[0,\pi]$ 上长 $r$ 的区间变化至少 $c r^2$，(411) 的函数导数和开平方导数有正下界。于是固定未收缩腿后，在 $w\le|\pm\sqrt{\lambda_j}\pm\sqrt{\lambda_l}|<2w$ 上，求导行平方和至多 $C\sqrt w$。先在收缩指标和旋转符号上用 Cauchy，再对其余指标平方求和，按二进带求和 $C\sqrt w/w^2$ 即得 (462)。大于一的部分费用有界。输出是线性量，其真实与辅助协方差相同。

以 $K_0^{-1}\mathcal E_\delta$ 作用于任意单位向量作测试，结合 (461) 得
$$
 \begin{aligned}
 \|\mathcal E_\delta v_2\|
 &\le C\left[
 \frac{\|P_{2,\delta}g\|}{\delta}
 +\delta^{-3/4}\|\partial x\|
 +\frac{\epsilon^{3/2}\|x\|+\sqrt\epsilon B_x}{\delta}
 \right],\\
 \|P_{2,\delta}x\|&\le C\|\mathcal E_\delta v_2\|+C\epsilon\|x\| .
 \end{aligned}                                                   \tag{463}
$$
第二行用真实二次 Gram 与单位阵的差。若只测试所选二次空间与第 2 节指定的四次空间，只须在 $B_x$ 中保留该四次测试投影的右端及 $\|\partial x\|$，条件仍是 $x_4$ 在选中的系数空间内。若所有四次测试均可用，对 $x_4$ 无限制。

## 4. 直接从整段原带号积分中删项

取 $x=u_s$，则 $g=Y-su_s$，$B_x\le C_\ell$ 且 $\|P_{2,\delta}g\|\le C_\ell\sqrt s$。平方积分 (463)，由 (458) 得
$$
 \begin{aligned}
 \int_0^{1/n}\|P_{2,\delta}u_s\|^2\,ds
 &\le C_\ell\left[
 \frac{1}{n^2\delta^2}+\frac{1}{n\delta^{3/2}}
 +\frac{\epsilon}{n\delta^2}
 +(\epsilon^2+\epsilon^3/\delta^2)N\log(2N)\right].
 \end{aligned}
$$
这里最后的 $\epsilon^2 N\log(2N)$ 单靠 (458) 还不能消失。需要避开第二行的 Gram 泄漏。为此改投影到**真实正交于低频系数像**的二次空间，记为 $P^\perp_{\rm low}=\Pi_2-P_{\rm low}$，其中 $P_{\rm low}$ 是到 $\ker\mathcal E_\delta$ 的系数像的真实正交投影。用低频系数原样逼近 $\Pi_2 x$ 即得
$\|P^\perp_{\rm low}x\|\le C\|\mathcal E_\delta v_2\|$，不再有泄漏项。取 $\delta=N^{-1/4}\log(2N)$，右边去掉 $\epsilon^2 N\log(2N)$ 后为 $O_\ell(1/\log(2N))$。因这些空间都保持动量奇偶，对所有 $0\le a\le1/n$，
$$
 \boxed{\begin{aligned}
 &\int_0^{1/n}\|P^\perp_{\rm low}u_s\|^2\,ds
       \le C_\ell/\log(2N),\\
 &A_n(0)-A_n(a)=
 \int_0^a
 \left[\langle\Theta P_{\rm low}u_s,P_{\rm low}u_s\rangle+
       \langle\Theta (I-\Pi_2)u_s,(I-\Pi_2)u_s\rangle\right]ds
       +O_\ell(1/\log(2N)).
 \end{aligned}}                                                   \tag{464}
$$
特别是全部和频都不必在这项二次读数中独立保留。此处仍用原全解。直接使用辅助内积的正交拆分会漏掉上面展示的误差。

## 5. 在实际求解中撤掉更多宽度，连延拓的范数项也撤去

这一节改用
$$
 \delta=N^{-2/3},\qquad \eta=N^{-1/3}.
$$
固定任意偶数 $J\ge4$。取真实正交投影 $P$，像为下列各真实正交阶内指定系数空间的直和。

* 二次用 $P_{2,\delta}$，即 $H$ 的旋转绝对频率至少 $\delta$。
* $4\le j\le J$ 的偶阶，用 $|\mathcal K_j|\ge\eta$ 的系数空间，即原 $K$ 的所有带号单腿频率之和的绝对值至少 $\eta$。

令 $Q=I-P$。所选第四阶一般与源有重叠。下面保留这个投影，避免为了使 $PY=0$ 而破坏 (459) 的谱子空间条件。

**静态块的可逆性。** 若 $x\in\operatorname{ran}P,\ PTx=0$，则 $\partial x=0$。由受限版 (459)，所有选中 $j\ge4$ 满足
$\|x_j\|\le C_J\epsilon\|x\|/\eta$。由受限版 (463)，$\|v_2\|\le C\epsilon^{3/2}\|x\|/\delta$。因
$$
 d_n=\epsilon+\epsilon/\eta+\epsilon^{3/2}/\delta
       =O_\ell(N^{-1/12}),
$$
范数等价给 $x=0$。以下均取充分大的板，$J$ 固定。

用 (444) 的块记号 $A,B,C,D_0,R=A^{-1},S=D_0-CRB$。有限秩和 (445) 同样保证 $S$ 极大增生，$S^*=\Theta S\Theta$，因为 $P$ 保持动量奇偶。现在令
$$
 w_s=(T+sQ)^{-1}Y,\qquad
 F_n^0(s)=\langle Y,w_s\rangle,\qquad
 \|\partial w_s\|^2+s\|Qw_s\|^2=F_n^0(s)\ge0 .
 \tag{465}
$$
$s>0$ 时由 $A$ 和 $S+sI$ 的可逆性得全解。写 $Y_P=PY,\ Y_Q=QY$，消去得
$$
 \begin{aligned}
 y&=Y_Q-C R Y_P,\qquad Qw_s=(S+sI)^{-1}y,\\
 F_n^0(s)&=\langle Y_P,R Y_P\rangle+
             \langle \Theta y,(S+sI)^{-1}y\rangle .
 \end{aligned}                                                    \tag{466}
$$
第二行用 $\Theta Y=Y$ 和 $T^*=\Theta T\Theta$。因此静态源和常数项都要保留，求解时没有额外的 $s(W-I)$。也不能假设 $y$ 动量偶。

**宽度比较。** 以下常数可依赖 $J,\ell$。对 $x=u_s$ 或 $w_s$，令 $F$ 分别为 $A_n(s)$ 或 $F_n^0(s)$，$Z$ 分别为 $I$ 或 $Q$。由 $Tx=Y-sZx$，
$$
 B_x\le C+(1+\sqrt s)\sqrt F,\qquad
 \|P_{2,\delta}Tx\|\le\sqrt{sF}.
$$
第二个界用到 $Y$ 没有二次成分。对每个选中的高阶，(459) 和 Gram 界给真实投影的范数至多
$C_J[\epsilon\|x\|+\eta^{-1}(B_x+\epsilon\|x\|)]$。再用 (463)，对 $0<s\le 1/n$ 得
$$
 \|Px\|
 \le C d_n\|x\|+
 C\left(\eta^{-1}+\frac{\sqrt s+\sqrt\epsilon}{\delta}
                  +\delta^{-3/4}\right)(1+\sqrt F)
 \le C d_n\|x\|+C\sqrt N(1+\sqrt F).
$$
将右侧 $P$ 部分吸收，乘 $\sqrt s$，用 $\sqrt s\|Qx\|\le\sqrt F$ 得
$$
 \sqrt s\|Px\|\le C(d_n+\sqrt{Ns})(1+\sqrt F).
 \tag{467}
$$
对 $w_s$ 这一步无需先验地对 $\sqrt s\|w_s\|$ 作界。

由原预解式与反演，
$$
 F_n^0(s)-A_n(s)=s\langle P\Theta u_s,Pw_s\rangle .
$$
用 (467) 两次及 $A_n(s)$ 的一致界，绝对值至多
$C(d_n+\sqrt{Ns})^2(1+\sqrt{F_n^0(s)})$。先解这个二次不等式，得到 $F_n^0$ 一致有界，再代回，故
$$
 \boxed{\quad
 |F_n^0(s)-A_n(s)|\le C_{J,\ell}(N^{-1/6}+Ns),\qquad
 F_n^0(0+)=A_n(0).
 \quad}                                                          \tag{468}
$$
零点逐板等式还要用 (309) 给的 $\sup_s\|u_s\|<\infty$（允许依赖板）和 (467) 给的 $\sqrt s\|Pw_s\|$ 界，代入上一个精确差让 $s\downarrow0$。没有交换两个极限。

**代回。** 用 (466) 的修正源。$a=\alpha\epsilon^2$ 时 (468) 的费用至多 $O_{J,\ell}(\alpha)+o_n(1)$。因此 (430) 的两个结论均可用 $F_n^0$，特别有
$$
 \boxed{\begin{aligned}
 \limsup_n|G_n^{\rm prep}-G_\ell^{\rm kin}(0+)|
 &=\lim_{\alpha\downarrow0}\limsup_n
    \left|\int_{0+}^{\alpha\epsilon^2}
         \langle\Theta v_s,v_s\rangle\,ds\right|,\\
 v_s&=(S+sI)^{-1}y .
 \end{aligned}}                                                   \tag{469}
$$
积分先按每板下端极限。由 (466) 求导及 $S^*=\Theta S\Theta$ 得到，常数项相减消失，左侧源的动量反演不能漏。它也说明这里仅求**带号**差。没有从 (468) 推断两个导数逐点接近。与 (453) 相比，所选空间的延拓内积已从待积量中完全消失。原物理电流的系数、极限次序和目标均由 (430) 保持。

**剩余空间大小。** 对二次，(435) 给 $tm\le C\delta N^2$。沿反对角线求和，每横模至多 $C N^{4/3}\log(2N)$ 个自由度进入变宽度求解。这比 (455) 允许多留一些自由度，换来撤去所消去变量的整个宽度项。对固定 $4\le j\le J$，只剩带号频率和的绝对值小于 $\eta$ 的组合所张成空间向真实正交补的投影。冻结各横向波数、旋转符号及前 $j-1$ 个法向编号，由 (462) 前的单腿计数，最后一条腿至多 $C N\sqrt\eta$ 个选择。真实 Gram 可混合标签，计数指所需张成向量数。$j>J$ 的部分完整保留。没有对 $J$ 随尺寸增长作断言。

## 6. 也可以在整个 $[0,1/n]$ 上一致撤去宽度

如果希望固定小正宽度参数时误差也随尺寸消失，令 $L_N=\log(2N)$，只在第 5 节改用
$$
 \delta=N^{-2/3}L_N^{2/3},\qquad \eta=N^{-1/2}L_N^{1/2}.
$$
这稍多保留二次差频，同时缩小四次及以上保留的频带。仍记相应读数为 $F_n^0$。此时 $d_n=O_\ell(L_N^{-1/2})$，(467) 之前括号内的三项之和至多 $C_\ell\sqrt{N/L_N}$。同一吸收和端点比较给
$$
 \boxed{\displaystyle
 \sup_{0\le s\le1/n}|F_n^0(s)-A_n(s)|
 \le C_{J,\ell}/\log(2N) .}                                      \tag{470}
$$
零处仍按每板 Abel 极限读，那里误差为零。(469) 同样成立。此选择下每横模至多 $C N^{4/3} L_N^{5/3}$ 个二次自由度进入变宽度求解。固定高阶的频带宽度是 $N^{-1/2}\sqrt{L_N}$。这一步给出从严格零点到穿越宽度的整段比较，但没有断言剩下的函数在该区间上越来越平。

## 7. 核对与下一项

[脚本](../scripts/check_signed_response.py)用单横点、$N=4,5$、$\epsilon=0.2$，在真实 Gibbs 内积中保留至四次，以 (408)、(421) 的矩阵公式直接造位置源，按 (422) 的半因子计算。用 64、96、128 点 Gauss–Hermite 逐层转移。只为矩阵核对，扣掉求积产生的二次泄漏，其大小也记入[全部结果](../scripts/round39_signed_response.json)。这两块小板采用同一代数公式，无需假定它们已进入远端支撑分开的渐近区间。

分别在二、四次最高次单项上构造 $H,K$ 的自由旋转，取第 5 节的阈值，再以真实 Gram 将所选空间正交化。核对 (466)、(468) 前的精确差式和 (469) 的带号导数，宽度为 $0,0.001,0.01$。零点在这两个有限矩阵中直接可逆。最高两档的最大绝对恒等式误差低于 $8\,10^{-18}$，两档零点读数之差低于 $4\,10^{-17}$。五层最高档中，零点的负导数为 $0.0006113973$，误用 $\|v_0\|^2$ 会给 $0.0013229463$。静态消元后的源确有动量奇部分。

运行脚本需要 NumPy。[前轮脚本](../scripts/check_zero_width.py)的矩阵构造已提取成共用函数，重新运行的前轮输出与原 JSON 逐字节相同。有限矩阵只检查消元、投影和符号，未模拟增长横截面的微观长时极限。

**正确性范围。** (464) 对原全解的指定真实正交分量按平方积分删项。直接选另一种正交补的粗界还留有不消失的 Gram 费用，已在第 4 节说明。(469)–(470) 用改变宽度后的方程重新估计，保留源修正、静态反馈、全部交叉和 $J$ 以上的真实传播。没有用全局密度转移。纸面推导及上述代数核对均未作 Lean 或 CI 验证。

**主线变化。** (453) 中显式延拓的带号内积，对第 5 或第 6 节的选择已可从最终比较撤去。如今 (469) 只含保留空间解的动量偶、奇平方差。下一步要直接估计这个差，特别是近共振第四阶向更高阶传递后返回的部分。单靠 (457) 的 $1/s$ 界仍不足以在零处积分。另一个关口仍是[异温深层储能](ROUND30_HIGH_ENERGY.md) (299) 或等效的稳态构造。
