# 第十轮　跨越全窗的真实静态双力差

目标仍是 (81) 的带号余项。本轮处理 (69) 第一项 $[G_u,W]$，其中 $G_u=P_u^H W$，配对用真实 Gibbs。

第八轮 (67) 逐时给 $O(\epsilon)$，在长度 $O(n)$ 的区间直接积分会增长。

这里对真实静态配对的外槽作四阶和二阶响应展开。保留整板、开端反射和两个未局部化的 $Y$ 行。

调用 (26)、(38)、(41)、(58)–(60) 和 (68) 前的低次系数界。新增的是四阶响应的可积时间界及其与协方差修正的接合。

标准参数及极限沿用前文。只对谐传播使用色散。真实初态全程保留，不需要 Gibbs 全局密度比。

代回 (81) 后，$R_{n,L}$ 的第一项可整个去掉。结论对固定中窗成立，剩下 (69) 的一次和两次传播插入。

## 1. 要证的逐时比较

令 $W'=\Theta W=-\sum_j\chi_j(Y' Z)_j$，$Y'=Y\Theta$，$m=\min(1,|\xi|)$。存在与板尺寸、频率和时间无关的常数（可依赖固定窗参数），使 $0\le u\le Bn$ 时
$$
 \left|[G_u,W]-K_{H,P^H}(u,\xi)\right|
 \le C\left[\epsilon(1+u)^{-14/13}
       +\epsilon^2(\epsilon+m)+\epsilon m\right]. \tag{82}
$$
中窗积分后，右侧至多
$C[\epsilon+n\epsilon^3+(\epsilon+\epsilon^2)\log(2+n)]$，因为 $\epsilon^2N$ 有界且 Fejér 平均的 $m$ 至多 $C\log(2+n)/n$。特别地，可以在这份静态差上直接取任意时差子区间。

记行 $a_i=(P_q E(u))_i$，$b_i=(Y E(u))_i$，这里使用物理坐标。它们的行矩阵范数均一致有界，且
$$
 \sup_{i,k}|a_{ik}|\le C_B (1+u)^{-14/13}. \tag{83}
$$
事实上 $E^{qq}=H(u)K_H$，$E^{qp}=-H'(u)$，后式由平稳位置的两时协方差对初时求导即得。对大 $u$ 用节点 $u-jh,\ 0\le j\le12$ 的插值微分，导数误差至多 $Ch^{12}$，因为漂移算子有界且能量传播一致有界。取 $h=(1+u)^{-7/78}$，由 (26) 得差商上界 $C h^{-1}(1+u)^{-7/6}$。小时间用常数界。刚度有界且有限距离，故得 (83)。

## 2. 低次响应与 Hartree 自洽抵消

对 $\rho=\mu,\mu_H$ 记
$$
 A_j^\rho=\left.\partial_t^{\otimes j}
 \frac{\rho(W'e^{t\cdot Z})}{\rho(e^{t\cdot Z})}\right|_{t=0},
 \qquad \Delta=\mu(ZZ^T)-\Sigma .
$$
$t$ 在此仅为有限维静态测试。$A_0^\rho=0$ 由镜像，奇阶由整体取负消失。由 (60) 对任意二次式测试及 HS 对偶，
$$
 \|A_2^\mu-A_2^H\|_{\rm HS}\le C\epsilon\sqrt V,\qquad
 \|A_2^H\|_{\rm HS}\le Cm\sqrt V,\qquad
 \|\Delta\|_{\rm op}\le C\epsilon^2 .\tag{84}
$$
第二式因 $W'$ 的二次 Wick 系数为 $-3d_i$，$d_i=\mu_H[q_i(YZ)_i]$（反演不改变位置配对），$|d_i|\le Cm$。最后一式需要自洽。位置分部给
$$
 K_H\mu(qq^T)+\epsilon\,\mu(\chi q^T)=I .
$$
由 (58)，$\mu(\chi_i q_j)-\mu_H(\chi_i q_j)$ 逐元至多 $C\epsilon e^{-c\,{\rm dist}(i,j)}$，而谐项因 $c_i=(K_H^{-1})_{ii}$ 恰为零。故差矩阵行列绝对和均为 $O(\epsilon)$，由 pinning 即得位置界。动量及混合块无差。

把 $\rho(W'e^{t\cdot Z-t^T\Sigma t/2})$ 分为上面的比值和 $\rho(e^{t\cdot Z-t^T\Sigma t/2})$ 的乘积。对谐 Wick 张量配对，二阶结果是 $A_2^\rho$，四阶结果是
$$
 A_4^\rho+\sum_{\text{六种选对}}\Delta_\rho\otimes A_2^\rho,\qquad
 \Delta_\mu=\Delta,\quad\Delta_H=0 .\tag{85}
$$
第四累积量乘 $A_0$ 的项为零。此步也说明不能把 Wick 二次修正和四阶响应独立重复计入。

谐条件期望将 $W$ 的 Wick 形式送到
$$
 G_u=-\sum_i :(a_i Z)^3(b_i Z):_H
        -3\sum_i d_i :(a_i Z)^2:_H .
$$
第二项的系数矩阵 HS 范数至多 $Cm\sqrt V$，所以二次配对差除以 $V$ 至多 $C\epsilon m$。在 (85) 六个配对中，$\Delta$ 读取同一个 $i$ 的两行，所得标量一致为 $O(\epsilon^2)$。另两行读取 $A_2^\mu$，对 $i$ 求绝对和至多 $C\sqrt V\|A_2^\mu\|_{\rm HS}$，可先把两行矩阵乘到两侧再读对角。故六项总费用除以 $V$ 至多 $C\epsilon^2(\epsilon+m)$。若只使用协方差的一阶误差，该步会留下 $n\epsilon^2$。

## 3. 四阶响应中总有三条线连到同一局部组

记 $Z_l$ 为相空间坐标，$\kappa_\rho$ 为累积量。对 $W'$ 中的 $\chi_j Z_l$，四阶响应恰由下列项组成，最后乘 $-Y'_{jl}$ 求和。

* $\kappa_\rho(\chi_j,Z_l,Z_{k_1},\ldots,Z_{k_4})$。
* $\kappa_\rho(\chi_j,Z_{k_i}:i\in I)\,\kappa_\rho(Z_l,Z_{k_i}:i\notin I)$，其中 $|I|=1$ 或 $3$，逐个子集相加。

这是把线性倾斜下的乘积期望拆成协方差与均值乘积，再微分四次。倾斜协方差的导数正是多加相应坐标的联合累积量。整体取负排除偶数大小的 $I$。每个局部组满足 (58) 的直径指数界，换态差再多 $C\epsilon$，乘积差逐因子相减。

用 $a_i,a_i,a_i,b_i$ 收缩四条测试线，按 $i$ 求和。为保留 $Y'$ 的算子界，不能把两个分离组连线逐元取绝对值后直接求行和。下面详列三种估计，记 $d(u)=(1+u)^{-14/13}$。

1. 单一连通组以 $j$ 为中心。固定 $l,k_1,\ldots,k_4$ 相对于中心的位移及分量。指数界可对所有位移求和，选横向最短代表，越过开端的行置零。$Y'_{jl}$ 逐元有界。在三条 $a$ 中取一条用 (83)，两条对 $(i,j)$ 用 HS，余行逐元有界。所得总界为 $C\epsilon Vd(u)$。
2. $|I|=3$ 时固定以 $j$ 为中心的三条位移，另一组只有一条测试线，记行矩阵为 $C_1$。这条线与 $Y'$ 及二点矩阵 $K_2$ 合成 $(Y' K_2 C_1^T)_{ji}$，逐元有界，因为 $K_2$ 由指数界有界。若换态差落在 $K_2$ 上则再得 $O(\epsilon)$。三条固定偏移的线至少有两条 $a$，取一条 $a$ 用 (83)，另两条用 HS，求和后同界。
3. $|I|=1$ 时以 $l$ 为中心固定三条位移，将 $\chi_j$ 的二点矩阵与 $Y'^T$ 和单线行合成，再按 $(i,l)$ 求和。该二点矩阵虽含三次多项式，(58) 的行列界及差界仍适用。三条线按上一步处理。

各步的位移求和均有指数支配，慢行 $b_i$ 没有被假设逐元衰减。因此
$$
 V^{-1}\left|\sum_i
 (A_4^\mu-A_4^H)(a_i,a_i,a_i,b_i)\right|
 \le C\epsilon d(u). \tag{86}
$$
与 (84)–(85) 合并即得 (82)。整个论证没有用无限体近似有限板的长传播。

## 4. 更新实际剩余积分

在 (81) 中取同一 $U=n^{3/10}$。(82) 支付第一项与其谐值之差；谐值在 $u>U$ 的带号积分由 (38)、(41) 至多 $C(n^{-1}+U^{-1/6})$。令
$$
 \begin{aligned}
 J_n={}&\epsilon^3 N\int d\Lambda_n
 \int_{s,r\ge0,\ U<s+r\le t}e^{i\xi(s+r)}[D_s,G_r]\,ds\,dr,\\
 M_{n,L}={}&\epsilon^4 N\int d\Lambda_n
 \int_{\substack{s,r,v\ge0\\ U<s+r+v\le t}} e^{i\xi(s+r+v)}
 [D_s,(P_v-{\bf1}_{s,r\le L}P_v^H)D_r]\,ds\,dr\,dv .
 \end{aligned}
$$
则在同一原端面读数上有
$$
 \boxed{\lim_{L\to\infty}\limsup_n
 |L_{\rm mid}-\langle\mathcal L_1+\mathcal L_2\rangle_{\rm win}
              -J_n-M_{n,L}|=0.}\tag{87}
$$

**正确性范围。** (82) 控制含一段任意长谐传播的真实静态差，验证依赖第七轮局部累积量界及实际开板色散。没有对 $P_v$ 套用 (83)，也没有用谐初态下的近似代替真实平衡。

**主线变化。** 还要证明
$\lim_{L\to\infty}\limsup_n|J_n+M_{n,L}-\langle\bar J_0-\bar J_1-\mathcal L_1-\mathcal L_2\rangle_{\rm win}|=0$。
下一步处理 $J_n$。要同时估 $s,r$ 两个时间，尤其是 $D_s$ 产生的二次投影与真实低阶响应相乘时可能有 $n\epsilon^2$ 的费用。若它与 $M_{n,L}$ 抵消，须保留同一时间核。有限 DC、真实 NESS 和大厚度问题仍单独开放。
