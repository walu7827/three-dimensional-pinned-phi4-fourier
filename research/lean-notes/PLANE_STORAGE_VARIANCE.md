# 直接估计原三维板的截面储能方差

本页证明[论文截面储能命题](../../papers/three_dimensional_fourier/sections/response.tex)所需的静态方差界。方法只用两份独立的原 Gibbs 样本、符号求和与分部积分。式 (1) 和平衡涨落推论均已在 Lean 中证明。最后列出各步对应源码。

设 $N=(n+1)M^2$，$\nu>0,\ g\ge0,\ 0\le\epsilon\le1$。固定真实测量面 $j$，写 $a_i=1/2$ 或 $-1/2$，分别对应截面左侧（含该层）和右侧。边 $e=(i,k)$ 的能量权重是 $a_e=(a_i+a_k)/2$。求和包括全部横向周期键并保留重数，法向键只连接真实相邻层。令 $V_a$ 为上述加权位置势能。原截面储能为
\[
 W_j(q,p)=\tfrac12\sum_i a_i p_i^2+V_a(q).
\]
记
\[
 B=(8\nu^4+384g^2)/\nu^2+120/\nu^6,\qquad
 K=\tfrac12\bigl(\nu^2+3/(2\nu^2)\bigr).
\]
则
\[
 \operatorname{Var}_\mu(W_j)
 \le N\left[\tfrac18+2K\left(2B/\nu^4+1/(2\nu^2)\right)\right].
 \tag{1}
\]

### 固定中点时的差值

令 $q,q'$ 独立服从原 Gibbs 位置边缘律，设 $s=(q+q')/2,\ r=(q-q')/2$。线性变量变换的雅可比为常数。展开原势能两次，给定 $s$ 后，$r$ 的密度正比于
\[
 \exp\left\{-\sum_i[(\nu^2+3\epsilon s_i^2)r_i^2+\epsilon r_i^4/2]
                  -g\sum_{e=(i,k)}(r_i-r_k)^2\right\}.
 \tag{2}
\]
对每个 $s$，归一化常数有限且严格正，任意多项式可积，均由 $\nu>0$ 的高斯衰减保证。以下 $E_s$ 表示对 (2) 取期望。

对奇正整数 $a,b$ 及任意 $i,k$，有 $E_s(r_i^a r_k^b)\ge0$。为见此，固定模长 $\rho_i=|r_i|$，对各正负号 $\eta_i$ 求和。忽略不依赖符号的正因子后，权重为 $\prod_e\exp(J_e\eta_i\eta_k)$，其中 $J_e=2g\rho_i\rho_k\ge0$。用 $\exp(J\eta_i\eta_k)=\cosh J+\eta_i\eta_k\sinh J$ 展开。乘上 $\eta_i\eta_k$ 后，每个符号单项式的无权求和都为零或 $2^N$，系数均非负。再积分模长即可。自环给出常因子；平行键保留为独立因子。这个证明也适用于 $i=k$ 和 $g=0$。

### 不损失体积的行和

定义 $D_i=\nu^2r_i+\epsilon r_i^3$。在 (2) 中对方向 $\sum_k\partial_{r_k}$ 分部积分。因为该方向不改变任何键差，对 $h_i=r_i$ 或 $D_i$ 有
\[
 2\sum_k E_s\!\left[h_i(D_k+3\epsilon s_k^2r_k)\right]=E_s h_i'.
 \tag{3}
\]
逐坐标在整条实线上积分即可。被积导数为多项式乘原密度，可绝对积分，边界项因高斯衰减消失。式 (3) 左侧展开后的每一项都由上面的符号求和非负。先取 $h_i=r_i$，保留 $k=i$ 的二次项，得 $E_s r_i^2\le 1/(2\nu^2)$。再取 $h_i=D_i$，得
\[
 0\le E_s(D_iD_k),\qquad
 \sum_k E_s(D_iD_k)\le(\nu^2+3\epsilon E_s r_i^2)/2\le K.
 \tag{4}
\]
这一步在求和后仍保持与体积无关的上界。

### 代入截面储能

令 $u_i=\partial_i V_a(s)/\nu^2$，$v_i=a_i s_i$。由原加权二次键能和四次钉扎势的展开，
\[
 L=\tfrac12[V_a(s+r)-V_a(s-r)]
   =\sum_i[u_i\nu^2 r_i+v_i\epsilon r_i^3].
 \tag{5}
\]
令 $c_i=|u_i|+|v_i|$。固定 $s$ 展开平方，所有奇次幂的两点矩均非负，因此
\[
 E_s L^2\le\sum_{i,k}c_ic_k E_s(D_iD_k)
 \le K\sum_i c_i^2.
\]
第二步使用 $2c_ic_k\le c_i^2+c_k^2$、矩阵对称性和 (4)。

由凸性和两个样本的相同边缘律，$E s_i^{2k}\le E q_i^{2k}$。原板的单格点矩界给出 $E s_i^2\le1/\nu^2$，$E s_i^6\le15/\nu^6$。已验证的确定性不等式 [plane_position_gradient_bound](../../lean/SlabHeat3D/StorageGradient.lean) 对任意输入成立，代入 $s$ 得 $E\sum_i|\partial_i V_a(s)|^2\le NB$。再用 $|a_i|=1/2$，得到
\[
 E\sum_i c_i^2\le N[2B/\nu^4+1/(2\nu^2)].
\]
独立复本的方差恒等式给出 $\mathrm{Var}(V_a)=2E L^2$。动量独立于位置，且各 $p_i$ 独立服从标准正态，所以动能项的方差是 $\tfrac12\sum_i a_i^2=N/8$。相加即得 (1)。证明没有对截面做并集估计，也没有调用一维周期链的 Poincaré 定理。

若把 (1) 右侧除去 $N$ 后的常数记作 $C$，与原轨道的[截面涨落比较](../../lean/SlabHeat3D/PlaneFluctuation.lean)合用，偏差 $|\sqrt{F_T(Y_j)}-\sqrt{V_T}|$ 至多为 $\sqrt{2C(n+1)/T}$。这是平衡涨落一侧。响应一侧还要将温差导数作用于终点储能 $W_j(X_T)$。

### 机器验证范围

[ReplicaSlab.lean](../../lean/SlabHeat3D/ReplicaSlab.lean) 验证原势能的两样本展开及所有实际键的符号和。[ReplicaIntegration.lean](../../lean/SlabHeat3D/ReplicaIntegration.lean) 在定中点的真实权重下证明所有坐标单项式可积、任意奇次幂的两点积分非负。[ReplicaWard.lean](../../lean/SlabHeat3D/ReplicaWard.lean) 和 [ReplicaRow.lean](../../lean/SlabHeat3D/ReplicaRow.lean) 在未归一化的积分中验证 (3)、(4)，右边保留定中点配分函数。[ReplicaPlane.lean](../../lean/SlabHeat3D/ReplicaPlane.lean) 验证 (5) 以及定中点下真实截面势能差的平方积分界。[ReplicaMidpoint.lean](../../lean/SlabHeat3D/ReplicaMidpoint.lean) 在原来两份独立、已归一化的完整 Gibbs 样本上验证系数平方和的期望界。

[真实双样本测度的线性换元](../../lean/SlabHeat3D/ReplicaTransport.lean)保留雅可比与中点能量因子，[位置势能双样本估计](../../lean/SlabHeat3D/PositionPairVariance.lean)据此合并两次积分。[原 Gibbs 乘积分解](../../lean/SlabHeat3D/GibbsProduct.lean)和[独立高斯动量的精确方差](../../lean/SlabHeat3D/KineticStorageVariance.lean)给出动量项的贡献。[UniformPlaneStorage.lean](../../lean/SlabHeat3D/UniformPlaneStorage.lean)在原 Gibbs 律下完成式 (1)，并在原净热与原截面热上给出平衡涨落推论。该定理不含尚待验证的模型假设，仍按每块有限板与每个正的有限时长使用。下节给出终点储能温差导数的动力学证明。

## 终点动力学接合

[真实温差导数](../../lean/SlabHeat3D/TerminalStorageResponse.lean)与[截面命题](../../lean/SlabHeat3D/UniformPlaneResponse.lean)现已将上面的方差界用于截面热响应。任意正时窗内，截面响应与浴热读数之差至多为 $\sqrt{C(\nu,g)(n+1)/T}$。相关证明与增长记录的适用范围见[证明对照](PROOF_MAP.md)。
