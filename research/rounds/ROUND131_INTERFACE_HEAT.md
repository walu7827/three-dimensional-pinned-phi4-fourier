# R131　穿过界面的位置涨落与较长时段的跨面热响应

保持原三维四次势、真实 Gibbs、原两张 Langevin 浴面、横向周期及法向自由，单位参数。热按面积 $M^2$ 归一。先求温差导数并取逐板直流 $G_n$，再令 $M\asymp n,\ n\epsilon^2\to\ell\in(0,\infty)$。本轮估计离开四次空间时，任意位置和动量旁观变量在原热流中还能传回多少。动力学与内积都没有作 Gibbs 密度转移。

## 1. 晚时端点沿用哪些结论

[一维 R170 (6)](https://github.com/walu7827/hilbert-sixth-fourier/blob/dc30616808a32035433bc9c61e2f873d3b3de822/kinetic_memory_wall/reviews/20261127/OPEN_CHAIN_TIME_BLOCKS.md) 的 $u^{-3/2}$ 是谐跨端累计脉冲的剩余量，先取链列极限，再令 $u=t/n\to\infty$。[R126 (2920)](ROUND126_BULK_HEAT_RETURN.md) 已逐横模将这个结果用于三维线性参考。[一维 R174 (2)](https://github.com/walu7827/hilbert-sixth-fourier/blob/dc30616808a32035433bc9c61e2f873d3b3de822/kinetic_memory_wall/reviews/20261127/OPEN_CHAIN_QUARTIC_DC_BOUND.md) 的直流消失覆盖指定快分量，慢分量仍承担原电导损失。[一维 R214 (1)](https://github.com/walu7827/hilbert-sixth-fourier/blob/dc30616808a32035433bc9c61e2f873d3b3de822/kinetic_memory_wall/reviews/20261127/OPEN_CHAIN_SHEAR_DC_BOUND.md) 的原链半群衰减常数依赖链长、耦合及观测量。一维[近期状态中的 P2、P4](https://github.com/walu7827/hilbert-sixth-fourier/blob/dc30616808a32035433bc9c61e2f873d3b3de822/kinetic_memory_wall/GOAL_STATUS.json) 也区分了正宽尾和仍待支付的撤宽差。

三维原板直接沿用 [R94 (2360)–(2361)](ROUND94_RETURN.md)。原三角净热 $V_t$ 在 $t\ge T_{\rm dc}=[Cn^{1/3}(\log n)^{2/3}]^n$ 时，距本板电导至多 $O_k(n^{-k})$，对任意固定 $k>0$ 成立。有限板先直流的次序已包含在内。[R99 (2468)](ROUND99_DELAYED_HEAT.md) 给出了从已识别穿板窗至这个极晚端的跨面热协方差带号和。本轮不重估极晚端，比较这个区间所涉及的真实四至六次传递。完整非线性跨面热不会按横向模式独立演化。

## 2. 薄层内的多项式测试

令 $T=-L$ 用物理时间，$\partial$ 为两浴面的动量梯度，$\Lambda_m$ 为距任一面不超过 $m$ 法向键的层。对固定 $j$、$0\le m\le\log n$ 和充分大的板，真实次数至多 $j$ 的任意行族 $v$ 满足
$$
 |\langle\nabla_{\Lambda_m}y,v\rangle|
 \le L_m\|v\|(\|\partial y\|+\|Ty\|),\qquad L_m=C_j e^{C_j m}.
 \tag{2983}
$$
这里的内部梯度包含位置和动量。对 $T^*$ 也成立。与 [R129 (2960)–(2961)](ROUND129_SIXTH_DC_RETURN.md) 相比，须控制把多项式测试真正升高两次的次数，不能把每次传层都按最高次数收费。

具体地，行上的 $T,T^*$、逐点刚度乘法和邻接移位均保持全场变号的奇偶性。将初始测试按奇偶分开。对次数上界为 $k$、同奇偶的测试，一步后的输出投影到次数 $\le k$ 与真实 $k+2$ 阶。前者及不分拆的一步按 R129 (2958)–(2959) 收费 $C(k+2)e^{C\epsilon(k+2)}$。后者还满足
$$
 \|\Pi_{k+2}T v\|+\|\Pi_{k+2}T^*v\|
       +\|\Pi_{k+2}((U''v)_{\rm diag})\|
 \le \epsilon\,e^{C(k+2)\log(k+2)+C\epsilon(k+2)^2}\|v\| .        \tag{2984}
$$
刚度项指交换式中同点变系数乘法，有界常系数不升阶。为核对生成元项，取物理坐标最高对称系数 $D^k v/k!$。R129 (2958) 连续作用 $k$ 次给其张量平方和范数至多 $B_k^k\|v\|/k!$。升阶最高项只有 $\pm\epsilon\sum_i q_i^3\partial_{p_i}v$。在指定导数槽读取格点 $i$ 后将该行送到 $(i,i,i)$，是平方和等距嵌入，对称化为收缩，再付 $k$ 个导数槽。对刚度项同样在指定行添两个同点坐标，体积不入常数。反向把给定最高系数 $h$ 实现为真实 $s$ 阶，范数至多 $s!\|h\|$（物理坐标）。取真实归一指数生成多项式作为试探，各正阶居中、梯度逐槽下降，用强凸 Poincaré 递推 $s$ 次，最后作正交投影。行族逐行相加同理。连乘给 (2984)。

测试 R129 (2961) 时每层移至多固定次数的生成元、刚度或邻接移位，分支数至多固定常数。遇 $Ty$ 只在该终点作一次散度，按 (2958) 收费。位置起点只增加一步。设一条路径长 $\le C(m+1)$，其中 $h$ 次选升阶投影，最大次数 $\le j+2h+C$。令 $h_0=\lfloor\sqrt{\log n}\rfloor$。前 $\min(h,h_0)$ 次升阶时，(2984) 的右侧系数均小于 $\epsilon^{1/2}$，因为 $n\epsilon^2\to\ell$。其余步（含终点）的总计与路径数至多
$$
 [C(j+2h+C)e^{C\epsilon(j+2h+C)}]^{C(m+1)}
                 \epsilon^{\min(h,h_0)/2}.                         \tag{2985}
$$
可先取各路径最大值再付固定常数的 $C(m+1)$ 次幂。若 $h\le h_0$，因 $m\le\log n$，负项 $-c h\log n$ 可吸收对数费用 $C(m+1)\log(j+2h+C)$ 超过 $C_j(m+1)$ 的部分。若 $h>h_0$，不含抑制的对数费用为 $O_j(\log n\log\log n)$，由前 $h_0$ 次的抑制吸收。合并两面和层的平方和即得 (2983)。这里只改进有界次数多项式的测试，没有把 (2983) 用于任意条件平均后的非多项式。

## 3. 直接在真实内积里构造可由边界控制的位置源

在 [R20 (173)](ROUND20_TRUE_ENDPOINT.md) 的自洽 Hartree 能量坐标 $x=D_H(q,p)$ 上，用未除体积的普通张量范数。令 $J_j=O_j/\sqrt{j!}$ 为真实正交实现，$\widetilde J_j=J_j M_j^{-1}$ 为其对偶。$J_j^*\widetilde J_j=I$，$J_j\widetilde J_j^*=\Pi_j$，两者之差是算子范数 $O_j(\epsilon)$。取 $I=\Lambda_s$ 的全部位置、动量坐标，$F_s$ 对它们在固定外部条件下作真实平均。$Q_s$ 为一粒子能量空间中投向所有外部坐标读数 $a_i=D_H^{-1}e_i,\ i\notin I$ 张成空间的**正交**投影；动量上 $a_i=e_i$。置 $Q_{s,j}=Q_s^{\otimes j}$、$N_{s,j}=1-Q_{s,j}$，限于对称张量。$Q_{s,j}$ 只描述最高系数，$\Pi_j$ 总在真实内积中计算。

$Q_s^\perp$ 由 $\lambda_i=D_He_i,\ i\in I$ 张成。Gram 与逆的范数一致有界，由 $D_H,D_H^{-1}$ 的一致谱界得出。每个 $N_{s,j}h$ 可线性写成 $\operatorname{Sym}\sum_{i\in I}\lambda_i\otimes h_i$，其中 $\sum_i\|h_i\|^2\le C_j\|h\|^2$。例如先在正交内外分解中，对非零内部腿数的空间应用内部腿数的倒数，再把各内腿之一提到首槽并相加，最后用该基的对偶展开。该选取对模型的坐标对称性等变。定义
$$
 B_{j,s}h=j^{-1/2}\sum_{i\in I}\nabla_i^{*\mu}J_{j-1}h_i,\quad
 F_s B_{j,s}=0,\quad B_{j,s}Q_{s,j}=0,\quad
 \|B_{j,s}-J_jN_{s,j}\|+\|B_{j,s}-\widetilde J_jN_{s,j}\|\le C_j\epsilon .
 \tag{2986}
$$
第一个零式来自真实条件分部。若测试次数低于 $j$，梯度与 $J_{j-1}h_i$ 正交。用 $J_j k$ 测试时，梯度最高项为 $\sqrt j J_{j-1}(\iota_{\lambda_i} k)$，低次也不贡献，配对是 $\sum_i\langle\iota_{\lambda_i} k,M_{j-1}h_i\rangle$。由基的统一上框架界和 $M_{j-1}=I+O_j(\epsilon)$，与 $\langle k,N_{s,j}h\rangle$ 相差 $O_j(\epsilon)\|k\|\|h\|$。从而 $j$ 阶分量满足 (2986)。仅可能额外出现 $j+2$ 阶，其最高项来自 $\epsilon\sum_{i\in I_q}q_i^3 J_{j-1}h_i$。将 $i$ 嵌入三重对角并对称化、换能量坐标及用固定阶 (173)，其范数至多 $C_j\epsilon\|h\|$。这证明 (2986)，全程不用把真实位置导数和正交分阶交换。

于是对固定 $j\in\{4,6\}$，
$$
 \|B_{j,s}^*y\|\le C L_s(\|\partial y\|+\|Ty\|),\qquad
 \|F_sJ_j-J_jQ_{s,j}\|+\|F_s\widetilde J_j-\widetilde J_jQ_{s,j}\|
       \le C_j\epsilon .                                             \tag{2987}
$$
首式由 (2983) 测 $J_{j-1}h_i$。对外部最高系数，将 $J_j$ 换为 R20 的真实生成式 Appell 实现，误差 $O_j(\epsilon)$。该实现只依赖外部变量，标量生成函数的分母与相点无关。对含内部腿的余项，用 $F_s B_{j,s}=0$ 与 (2986)。后式是静态算子范数估计，单凭它不能在逐板零宽忽略误差。

## 4. 保留完全由带外变量给出的最高项

设 $d<m\le\log n$，$A_N,A_B$ 为物理四至六次升阶最高系数映射，分别对母点 $i\in\Lambda_d$、$i\notin\Lambda_d$ 求和。正号与 $T=-L$ 相同。将阶乘归一比包含在 $A$ 中，则真实 $U=\epsilon J_6(A_N+A_B)\widetilde J_4^*$。各映射范数一致有界，原因是将一只动量读数换成同点的三只位置再对称化。定义
$$
 U_{\rm ext}=\epsilon J_6 Q_{d,6}A_B Q_{d,4}\widetilde J_4^*,\qquad
 Q_{d,6}A_B=A_B Q_{d,4},\qquad
 \|Q_{m,6}A_N\|\le C e^{-3c(m+1-d)} .                               \tag{2988}
$$
带外母点的输入动量和三条新位置都在 $Q_d$ 值域，只需把三条其余腿上的投影移过母点映射，故中式精确。对右式，设 $r=m+1-d$。自洽参考中 $Q_m a_i$ 是 $q_i$ 对外部线性坐标的回归。内部条件均值矩阵为 $-K_{II}^{-1}K_{IO}$，$K=K_H$。在 $I$ 内对角钉扎至少一，度有统一上界；将 $K_{II}$ 分为对角与非负邻接，行归一邻接的无穷范数 $\le1-c_0$，其逆的路径展开对距离 $\ge r-1$ 的行和有 $Ce^{-cr}$ 尾。列和用逆的对称性以及界面弹簧的有界度。由 Schur 界、外部协方差的上界，从所有近面母点的系数到 $\sum_i v_iQ_m a_i$ 的算子范数至多 $Ce^{-cr}$。三腿张量积随后限制到重复指标 $(i,i,i)$，另三腿只用投影收缩，得所述三倍指数。由 (2987) 也得 $\|F_m\,\epsilon J_6 A_N\widetilde J_4^*\|\le C\epsilon(e^{-3cr}+\epsilon)$，旁观腿可以含任意位置。对仅消耗最后一个近面动量的族也成立：在输入端投影到薄层动量总次数一，并要求输出不含薄层动量；对本组近面母点二者等价。若指定的是较宽 $\Lambda_m$，则在该层作同一动量次数选择。

在逐板直流能够直接删去的部分取为
$$
 D=\epsilon B_{6,m}A_N\widetilde J_4^*
        +\epsilon B_{6,d}A_B B_{4,d}^*,\qquad T_f=T-(D-D^*).
 \tag{2989}
$$
近面母点的低端 $A_N\widetilde J_4^*$ 只测试至少含一个近面动量的真实四次源。这由独立动量的 Hermite 分解及最高项的动量导数得出，R129 (2962) 配合 (2983) 给同一 $C L_d$ 图估计。其余三个端用 (2987)。有限秩分解用这四个有界端算子的直和和系数范数 $C\epsilon$ 的反对称矩阵。R130 (2975) 的预解恒等式与两端时间原函数估计原样适用；这里所有端都由居中多项式组成。对 $a,g=b=\sigma/M$ 或 R127 的同组面散度读数，$\epsilon L_m^2$ 充分小时有
$$
 \sup_{z\ge0}|\langle a,[(z+T)^{-1}-(z+T_f)^{-1}]g\rangle|
 +\sup_{t>0}|\mathcal J_t^T(a,g)-\mathcal J_t^{T_f}(a,g)|
 \le C\epsilon L_m^2.                                               \tag{2990}
$$
$z$ 为实数，零点先逐板取极限。比较算子保留同一耗散形式，不要求它生成随机过程。

写 $E_{j,s}=J_jN_{s,j}-B_{j,s}$，有波浪号时将 $J$ 换为其对偶。$T_f$ 在四至六次顶点以外也可能多出 $B$ 所带的更高次数分量，故用**整算子**等式说明尚存的差。设 $T_e=T-[(U-U_{\rm ext})-(U-U_{\rm ext})^*]$。则 $T_f=T_e+H-H^*$，其中
$$
 \begin{split}
 H/\epsilon={}&(J_6Q_{m,6}+E_{6,m})A_N\widetilde J_4^*\\
 &+B_{6,d}A_B\widetilde E_{4,d}^*
   +E_{6,d}A_B B_{4,d}^*+E_{6,d}A_B\widetilde E_{4,d}^* .
 \end{split}                                                        \tag{2991}
$$
近面余项整体范数至多 $C\epsilon(e^{-3cr}+\epsilon)$，低端仍受图估计。带外母点的两项仅有一个误差端，各为 $O(\epsilon^2)$；两个误差端合计为 $O(\epsilon^3)$。这是对真实原热作 (2990) 以后剩余的实际算子。零宽预解可能随板长增大，不能把这些普通范数直接当成电导误差。$U_{\rm ext}$ 继续用真实正交与对偶实现，只有最高系数投到带外。

## 5. 在超过穿板时间一个幂次的时段比较

沿用 $\mathcal J_t^S(a,g)=\int_0^t(1-u/t)\langle a,e^{-uS}g\rangle du$。固定 $\ell$，存在 $0<b_0<a_0<1,\eta,\delta>0$，令 $d=\lfloor b_0\log n\rfloor,m=\lfloor a_0\log n\rfloor$，则
$$
 \sup_{0<t\le n^{1+\eta}}
          |\mathcal J_t^T(a,g)-\mathcal J_t^{T_e}(a,g)|
                \le C_\ell n^{-\delta}.                              \tag{2992}
$$
这同时允许任意位置旁观腿、任意深度的母点以及任意中间阶数的多次返回。只更改上述四至六次顶点及其回程。它没有断言在这一整段上 $V_t$ 已等于预定动力学电导。

证明取 $Y_s=\int_0^s e^{-vS}g\,dv$，$S=T,T_e$。若 $g=\partial^*h$，则 $\|Y_s\|\le\sqrt{s}\|h\|$、$\|\partial Y\|_{L^2(0,t)}\le\sqrt t\|h\|$，由能量式直接积分。又 $\|SY_s\|\le2\|g\|$，$\|T-S\|\le C\epsilon$。故对两种正向传播及伴随，(2983) 控制的单位端在 $Y$ 上的时间均方根至多 $C L_s(1+\epsilon\sqrt t)$，此处 $s$ 作 $L$ 的下标时指层深。若端有附加 $O(\epsilon)$ 的有界误差，再付 $C\epsilon\sqrt t$。将 $U-U_{\rm ext}$ 分为近面母点以及 $\epsilon J_6N_{d,6}A_B N_{d,4}\widetilde J_4^*$。后者的两端用 (2986)，均方根各至多 $C L_d(1+\epsilon\sqrt t)$。近面低端如 (2989)，高端在 $B_{6,m}$ 以外的配对用 (2988) 与 $\|Y_s\|$。带三角权的 Duhamel 将两端原函数卷积后除以 $t$，故总热差至多
$$
 C_\ell\epsilon\left[
 L_m^2(1+\epsilon\sqrt t)^2+
 L_d(1+\epsilon\sqrt t)(\epsilon+e^{-3cr})\sqrt t\right].           \tag{2993}
$$
这里用 $A_N$ 整体的泄漏界时，保留低端的薄层动量投影：$A_N\widetilde J_4^*=A_N\widetilde J_4^* Q^p_d\Pi_4$，$Q^p_d$ 指 R129 的动量投影。故普通范数的高端费用仍能乘低端图估计。设 $L_s\le C e^{Cs}$。取 $2Ca_0<1/4$，再选 $b_0$ 使 $Cb_0<3c(a_0-b_0)$。在 $t\le n^{1+\eta}$，三项幂指数上界分别是 $-1/2+2Ca_0+\eta,\ -1/2+Cb_0+\eta,\ Cb_0+\eta-3c(a_0-b_0)$。取足够小的固定 $\eta>0$，三者均负。这些选择同时使 (2990) 成为幂次小量。

对原热取两端皆 $b$。任选 [R99 (2463)](ROUND99_DELAYED_HEAT.md) 已匹配的 $t_0=nR$，$R\to\infty,\ R\delta_{99}^2\to0,\ t_0\le n^{1+\eta}$。由于 $V_t=1/2-\mathcal J_t^T(b,b)$，先取原板 DC 得
$$
 G_n-G_\ell=\mathcal J_{t_0}^{T_e}(b,b)
                   -\langle b,(T_f+0)^{-1}b\rangle+o(1).            \tag{2994}
$$
极晚端仍由 (2360) 担保。带外母点及带外旁观腿构成的 $U_{\rm ext}$、(2991) 中可能被小频率放大的余项，以及原低阶返回仍须按 (2994) 共同计数。没有对 $T_e$ 的逐板零宽作任何可交换极限的假设。

对关心的中间时段，也可以只看两个可定义的时间差。记 $V^e_t=1/2-\mathcal J^{T_e}_t(b,b)$，$t_1=n^{1+\eta}$。则
$$
 G_n-G_\ell=(V^e_{t_1}-V^e_{t_0})+
                       (V^T_{T_{\rm dc}}-V^T_{t_1})+o(1).            \tag{2995}
$$
第一项只需带外最高系数顶点及其它未改动的真实块；第二项仍是原板记录。第一项本身也未证为零。式中没有在未估计的时段使用一维衰减常数。

## 6. 数值核对及适用边界

* [条件投影程序](../scripts/check_mixed_shell_projection.py) 和[四层数据](../scripts/round131_mixed_shell_projection.json) 在真实位置 Gibbs 中用 Gauss–Hermite 积分，以所有次数至六的纯位置最高项测试 $F_sJ_j-J_jQ_{s,j}$，按真实输入范数取算子范数。独立动量 Hermite 腿只选择相应位置次数；含壳内动量时两种输出都为零。六次的结果在 $\epsilon=.025,.05,.1,.2$ 时分别约为 $.02450,.03794,.05116,.05867$。$\epsilon=.2$ 以 80 与 100 节点重算相差 $2\times10^{-10}$ 以内；在谐情形平方范数的浮点消减使开方结果的精度约为 $3\times10^{-7}$。真实条件投影在正耦合时有可见的非线性余项。
* [顶点的有限矩阵核对](../scripts/check_exterior_vertex.py) 在单柱的三、四层真实 Gibbs 正交空间中独立构造原生成元，再按输入输出的独立动量多指标识别母点。四层 120 节点的 $Q_{d,6}U_B=U_BQ_{d,4}$（变换到真实正交坐标后）逐元误差低于 $6\times10^{-14}$。早先 82 节点时误差约 $1.4\times10^{-10}$，增加到 100、120 后稳定下降。[$\epsilon=.22$ 的压缩结果](../scripts/round131_exterior_vertex.json) 在四层给原热 $.11815125$，仅保留带外顶点给 $.11814458$，零宽预解恒等式残差低于 $2\times10^{-16}$。两读数来自保留至六次的有限矩阵，不是完整生成元的 DC 数据。
* [真实双浴三维轨道](../scripts/check_mixed_position_heat.py) 对一个带位置旁观腿的出生测试 $\epsilon\operatorname{He}_2(p_j)O_4(q_i^3q_k)$，两面作奇反射并对横向平移求和。$i$ 在浴面，$j,k$ 可在板内。$O_4$ 扣除全板常数及全部二次位置项；这里的系数由两个独立的 4096 样本 Gibbs 回归估计。在真实双浴轨道中读出三角端面热，将全部初态位置与条件独立重抽薄层的初态探针配对，两者使用同一实际轨道。另用相同真实初态及噪声推进 Hartree 作有限时间对照。这一参考没有重抽为 Hartree 平衡。$(n,M)=(3,2),(5,2)$ 各有 1024 条独立轨道，种子及两种步长见[数据](../scripts/round131_mixed_position_heat.json)。在后一块板、$t=2n$，原热读数减去这个同初态参考，完整及条件重抽的两列分别为 $.00021\pm.00020,-.00048\pm.00027$，误差为固定已训练系数下的轨道标准误。重抽列更换回归样本改变约 $-.000045$，细步减粗步约 $-.000011$。这些小板不能辨明余项极限的符号，也没有用于确定 (2992) 的指数。

**还需证明什么。** 极晚端沿用 R94。对数厚度内含位置旁观腿的额外升降，在时间 $n^{1+\eta}$ 以前付幂次小量；之后仍可按 (2990) 去掉两端都是实际薄层散度的部分。下一步直接估计 (2991) 单个误差端与保留的带外返回在原面热中的全时带号配对，以 (2994) 检验所得费用。固定 $\ell$ 的电导匹配及三维 Fourier 定律仍开放。纸面推导，未作独立全链复核，未运行 Lean 或 CI。
