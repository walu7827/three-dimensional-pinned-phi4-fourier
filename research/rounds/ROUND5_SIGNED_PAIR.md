# 第五轮　原中窗双力谐项只需短的内部时差

目标仍是实际端面热流的带号匹配。此轮处理第一轮 (2) 中 $\epsilon^2\mathcal W H_{H,P^H}$，即 (4) 三种收缩的总和。

保留两个长时间端面响应矩阵，检验中间的 $u$ 积分是否可截到与尺寸无关的区间。端面传播仍在真实开板同浴 Hartree 上计算。

本轮所需的误差次序为先固定 $U$ 令 $n\to\infty$，再令 $U\to\infty$。参数、几何、窗权同第四轮，$0<\delta<B$ 固定、$z=\alpha\epsilon^2$。

直接积分二次 Wick 项，再用第四轮的穿越窗估计处理四次 Wick 项。只把中间短时传播替成周期体传播。

端面长时间矩阵的极限、两种四次收缩合成预定 $A_3$、真实 Gibbs 差和全部更高返回仍须接入。

代回结果为 (42)。二次项费用 $O(n^{-1})$，四次项长时差费用 $O(U^{-1/6})$。

## 1. 二次 Wick 项利用记录时长的积分

在第一轮 (4) 末项 $18d_{ai}d_{bj} H_{ij}(u)^2$ 中，$d_{ai}=-x_i'(a)/2$，$x_i(0)=0$，$\|x_i\|_{L^1(\mathbb R_+)}\le C$。延拓到负时间为零。固定时长 $t$，两次分部积分给
$$
 \int_{a,b\ge0}(1-(a+b+u)/t)_+ d_{ai}d_{bj}\,da\,db
 =\frac{1}{4t}(x_i*x_j)(t-u). \tag{37}
$$
这是带号式。第二导数仅在 $a+b=t-u$ 有质量。还要对 $t$ 用权 $z^2t e^{-zt}dt$ 积分。对每个 $u,i,j$，卷积的绝对积分至多 $C$，故这一项的中窗费用为
$$
 \frac{18\epsilon^2 z^2}{4D}
 \int_0^{Bn}\sum_{ij} H_{ij}(u)^2
 \int_{\delta n}^{Bn} e^{-zt}|(x_i*x_j)(t-u)|\,dt\,du
 \le C\epsilon^2 z^2 Nn=O(n^{-1}).\tag{38}
$$
使用了 $\sum H_{ij}^2\le CV$。这里外层记录时长的积分是证明的一部分，单时长精度没有从这个界推出。

## 2. 四次项的带号端面矩阵

记 $P_q,P_p$ 为位移和动量坐标读取，$\Theta=\operatorname{diag}(I,-I)$，$J=P_L-P_R$ 是格点空间的端面符号矩阵，$\Sigma=\operatorname{diag}(K_H^{-1},I)$。定义
$$
 F_n(\xi)=\int_0^\infty e^{i\xi a} E(a)^T P_p^T J P_p E(a)\,da,\qquad
 Y=P_p F_n(\xi),\quad Z=Y\Theta .
 \tag{39}
$$
由输出耗散及双线性 Cauchy–Schwarz，$\|F_n(\xi)\|\le C$ 对每个实 $\xi$ 一致。给任意两时矩阵 $C$，用 $[U,V]_C=UCV^T$，转置不共轭。令 $Q=[P_q,P_q]_C$，并定义
$$
 \mathcal F(C,Y,Z)=\frac1V\sum_{ij}\Big(
 6Q_{ij}^3[Y,Z]_{C,ij}
 +18Q_{ij}^2[P_q,Z]_{C,ij}[Y,P_q]_{C,ij}\Big).
$$
两个长时间积分使用第三轮 (17) 的同一 Fourier 变量，因此配对中没有复共轭。两种四次收缩的完整贡献恰为
$$
 \epsilon^2 N\int_{\delta n}^{Bn}z^2t e^{-zt}\,dt
 \int_{\mathbb R}d\mu_1(\lambda)
 \int_0^t e^{i\lambda u/t}
 \mathcal F(C_n(u),Y,Z)\,du,\qquad
 C_n(u)=E(u)\Sigma,\quad \xi=\lambda/t .
 \tag{40}
$$
这是将第一轮的 $\partial_{p_i}f_a$ 写成一行 $P_p E(a)^T P_p^T JP_p E(a)$ 后分别积分的结果。有限样品下稳定性允许交换积分。$u$ 仍限制到 $t$，因为三角核在 $u>t$ 为零。

第一项用 $\sum |Q_{ij}|^3\le\max |Q_{ij}|\|Q\|_{\rm HS}^2$ 及 $[Y,Z]$ 的逐元有界性。第二项用 $\max |Q_{ij}|^2$ 及其余两矩阵各自 $O(\sqrt V)$ 的 HS 范数。第四轮式 (26) 遂给
$$
 |\mathcal F(C_n(u),Y,Z)|\le C_B[(1+u)^{-7/6}+(1+u)^{-7/3}],
 \qquad 0\le u\le Bn. \tag{41}
$$
故先截去 $u>U$，即使两条端面时间都可达穿越尺度，费用也至多 $C_{B,\ell}(1+U)^{-1/6}$。没有对带号端面输入施加独立性假设。

## 3. 只在内部短时差上换成周期体

记 $C^0_n(u)$ 为同样 $N\times M\times M$ 尺寸、三向周期、无阻尼、裸质量的谐两时矩阵。则
$$
 \frac{\|C_n(u)-C^0_n(u)\|_{\rm HS}}{\sqrt V}
 \le C(1+u)(\epsilon+N^{-1/2}).
$$
初态协方差用逆矩阵恒等式，传播用一次 Duhamel。端面阻尼和缺失跨端键各为 $O(\sqrt D)$ 的 HS 扰动，质量改变量至多 $C\epsilon\sqrt V$，两套传播算子均由能量一致有界。对算子范数有界的输入，$\mathcal F$ 关于每个矩阵参数在归一化 HS 范数下一致 Lipschitz。逐因子相减后，一个差因子放 HS、另一个放 HS，其余按算子范数逐元估计即可。这也说明下一步可用归一化 HS 误差控制端面矩阵近似。

令 $d\Lambda_n=z^2t e^{-zt}dt\,d\mu_1(\lambda)$，时长仍在 $[\delta n,Bn]$。对 $1\le U\le\delta n$，由 (38)–(41) 可得
$$
 \boxed{\displaystyle
 \epsilon^2\mathcal W H_{H,P^H}
 =\epsilon^2 N\int d\Lambda_n\int_0^U
       \mathcal F(C^0_n(u),P_pF_n(\lambda/t),P_pF_n(\lambda/t)\Theta)\,du
  +\mathcal E_{n,U}}
 \tag{42}
$$
$$
 |\mathcal E_{n,U}|\le C_{B,\delta,\ell,\alpha}
 \left[n^{-1}+U^{-1/6}
       +(U+U^2)(\epsilon+N^{-1/2})+
       \frac{U}{n}\log(2+n)\right].
$$
最后一项是把短时相位换为 1 的误差。由 Fejér 密度 $d\mu_1/d\lambda\le C/(1+\lambda^2)$，对 $0\le u\le U$，
$\int|e^{i\lambda u/t}-1|d\mu_1\le C(U/n)\log(2+n)$，再用 (41) 的时间可积性。此替换必须在换体传播之前估计。取 $U=n^{3/13}$ 即有 $\mathcal E_{n,U}=O(n^{-1/26})$。若后续计算使用固定 $U$ 的弱极限，也可保留上述迭代次序。

周期替换仅限 $C_n(u)$。$F_n$ 在接触后的多次反射、两个端面符号与完整记录权中都保留。下一次要证的是 (39) 在长时间频率 $\xi=\lambda/t$ 上的体内模式作用。候选由每次入射的时间相位、浴符号、吸收概率和此前历次反射概率的乘积求和。检验时可在非掠射波包上用能量差计算单次碰撞的端面读数，再以耗散控制未吸收尾。该接合若成功，仍要把 (42) 两种四次收缩按正确奇偶与归一化代回动力学单插入式。
