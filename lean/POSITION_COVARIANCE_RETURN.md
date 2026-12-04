# 用原位置协方差估计有限板的四阶返回

[技术附录](../papers/three_dimensional_fourier/sections/technical.tex)在原微观区间 \([0,n]\) 使用 \(D_n=\int_0^nR_2^*e^{tC_4}R_2\,dt\)。上一轮从逐时收缩得到随 \(n\) 增长的估计。[本轮主定理](SlabHeat3D/PhysicalReturnMaximum.lean)改为控制同一块板上的可测量矩阵元。取 \(M>0\)、\(\nu>0\)、\(g,\varepsilon\ge0\)、\(3\varepsilon<\nu^4\)，对称二次系数 \(X\) 和任意二次系数 \(Y\) 满足
\[
 |\langle X,D_nY\rangle_2|\le 48\nu^{-4}\|X\|_2\|Y\|_2\int_0^n m(t)\,dt,
 \qquad m(t)=\max_{ij}|(E^{qq}(t)H_*^{-1})_{ji}|.
\]
下标 2 表示二阶张量，\(\|X\|_2^2=2!\sum_{ab}X_{ab}^2\)。\(E\) 始终是具有原端面摩擦的 Hartree 谐参考状态传播；完整非线性 Gibbs 生成元只在此前已核对的 \(\Pi_4KO_2=-n\varepsilon O_4R_2\) 接口出现。证明未假定尺寸条件、时间衰减或返回配对的符号。

## 系数、符号与求和

1. [四位置传播](SlabHeat3D/FourLegFactorization.lean)以 \(S(t)=e^{t C^\top}\) 传播每个系数向量。对四个传播结果的张量积求导，恰得到原 \(C_4\)。对任意固定 \(T\)，沿微分方程解验证 \(e^{(T-t)C_4}F(t)\) 为常值，得出精确分解。
2. [置换配对](SlabHeat3D/ReturnPermutations.lean)展开两处归一化对称化。记 \(a_i=(H_*^{-1/2}e_i,0)\)、\(v_i=Xb_i\)、\(w_j=Yb_j\)，其中 \(b_i\) 是动量基向量。令 \(H_{ij}=a_i^\top S a_j,\ Z_{ij}=v_i^\top S w_j,\ P_{ij}=a_i^\top S w_j,\ Q_{ij}=v_i^\top S a_j\)。则完整的四阶配对为
   \[
   24\sum_{ij}\bigl(H_{ij}^3Z_{ij}+3H_{ij}^2P_{ij}Q_{ij}\bigr).
   \]
   四个特殊位置重合的配对和其余十二个交叉配对均已计入。两类项在取绝对值前保留真实符号。
3. [单位置的平方和](SlabHeat3D/SingleLegFrame.lean)从逆平方根的欧氏界和两面摩擦推出。对 \(t\ge0\)，\(H\) 的每个行、列平方和至多 \(\nu^{-4}\)。[矩阵元估计](SlabHeat3D/ReturnEntryEstimate.lean)对第一项使用带权 Cauchy–Schwarz，对交叉项使用 \(P,Q\) 的完整平方和。[回到真实位置读数](SlabHeat3D/PositionReturnKernel.lean)给出 \(m(t)\le \nu^{-2}\)。逐时上界为 \(48\nu^{-4}m(t)\|X\|_2\|Y\|_2\)，因此只用其上确界时恰恢复旧的 \(48n/\nu^6\) 常数。

## 回到原坐标及每个横波数

[原坐标方程与对偶](SlabHeat3D/NativePositionCovariance.lean)将 \(H_{ij}(t)\) 识别为从 \(q(0)=H_*^{-1}e_i,\ p(0)=0\) 出发的第 \(j\) 个位置。该路径确实满足 \(\dot q=p,\ \dot p=-H_*q-\Gamma p\)。在 \(t=0\) 有 \(H_{ij}(0)=(H_*^{-1})_{ji}\)，整个区间都保持这个源点、读点次序。

[平移不变性](SlabHeat3D/HartreeLayers.lean)通过对自由端和两个周期方向的**实际**键逐一平移、共轭整个逆矩阵，再使用非负自洽解的唯一性证明。于是 \(v_l=(H_*^{-1})_{(l,x),(l,x)}\) 与面内位置 \(x\) 无关。[实弱式](SlabHeat3D/SlabLayerWeakForm.lean)和[复测试的弱式](SlabHeat3D/TransverseWeakComplex.lean)只在法向的现有 \(n\) 条层间键上求和。令 \(\Delta_f\) 为该非负自由端图 Laplace 算子。对横波数 \(k=(k_y,k_z)\in(\mathbb Z/M)^2\)，[变换后的刚度](SlabHeat3D/TransverseSlabModes.lean)和[原状态的模方程](SlabHeat3D/NativeModeEvolution.lean)给出
\[
 \dot Q_l=P_l,\qquad
 \dot P_l=-[\nu^2+3\varepsilon v_l+g\lambda(k)]Q_l-g(\Delta_fQ)_l-\Gamma_lP_l,
 \quad
 \lambda(k)=4-2\cos(2\pi k_y/M)-2\cos(2\pi k_z/M).
\]
\(\Gamma_l=\mathbf1_{l=0}+\mathbf1_{l=n}\)，包含同层时的端面重数。取前向变换的相位 \(\chi_k(x)=\exp(-2\pi i k\cdot x/M)\)。[初始 Green 列](SlabHeat3D/SlabCovarianceModes.lean)满足 \(P(0)=0\)、\(K_k Q(0)=\delta_{l,i_1}\chi_k(i_\perp)\)，其中 \(K_k\) 为上式刚度。[有限 Fourier 反演](SlabHeat3D/FaceFourierRecovery.lean)在全部 \(M^2\) 个模上恢复原读数，未舍弃零模或重复周期键。

## 色散仍须证明

[尾部定理](SlabHeat3D/ReturnCovarianceTail.lean)在任意 \(0\le T\le b\) 上保留原四阶积分。**如果**该块板在 \([T,b]\) 满足 \(m(t)\le K(1+t)^{-7/6}\)，则尾部配对的绝对值至多
\[
 288K\nu^{-4}\|X\|_2\|Y\|_2(1+T)^{-1/6}.
\]
系数 6 来自对 \((1+t)^{-7/6}\) 积分。此蕴含已形式化。[S4 式 (26)](../ROUND4_REFLECTED_PROPAGATION.md)本身要求在固定纵横比范围和固定倍数的穿越时间内给出同一个 \(K\)，本轮尚未证明。后续还须完成带符号的碰撞识别、固定次 Gibbs Gram 控制、有效逆及面源稳定性、增长次数试探的弱剩余项和静态配对极限。⑥.7保持开放。

## 下一步的端面质量估计（仅纸面推导）

[S4 式 (28)](../ROUND4_REFLECTED_PROPAGATION.md)需要控制与同尺寸三维周期参考板的质量差。对这个特定问题，一个直接的比较函数就够用。以下论证尚未计入 Lean 成果。

令 \(d_x=\min(l,n-l)\)，\(w_x=e^{-\alpha d_x}\)。还原法向跨端的键得到周期板；同层时跨端键贡献为零。\(d\) 对两板中每一条键的变化均至多一。令
\[
 \delta_\alpha=\nu^2-6g(e^\alpha-1)>0,\qquad
 \kappa_\alpha=\frac{3\varepsilon}{\nu^2\delta_\alpha}<1.
\]
由于 \(\kappa_0=3\varepsilon/\nu^4<1\)，可选择与板尺寸无关的正 \(\alpha\)。对两板任意非负对角剖面 \(v\)，在每一行使用 \(w_y\le e^\alpha w_x\) 及至多六个相邻格点（按弹簧重数计），得 \(H(v)w\ge\delta_\alpha w\)。另有 \(H(v)\mathbf1\ge\nu^2\mathbf1\)。若 \(H(v)u\ge0\) 而 \(u\) 的最小值为负，则在取最小值处每一项 \(g(u_x-u_y)\le0\)，钉扎对角项严格为负，矛盾。故 \(G_v=H(v)^{-1}\) 逐项非负且
\[
 G_v w\le\delta_\alpha^{-1}w,\qquad G_v\mathbf1\le\nu^{-2}\mathbf1 .
\]
在范数 \(\|z\|_w=\max_x|z_x|/w_x\) 中，利用逆差 \(G_v-G_u=3\varepsilon G_v\operatorname{diag}(u-v)G_u\)。取对角，逐项使用 \(0\le(G_u)_{yx}\le\nu^{-2}\)，可得原 Hartree 对角映射在此范数下的 Lipschitz 常数至多 \(\kappa_\alpha\)。

在周期板上，常数剖面映射到常数剖面（格点平移及逆矩阵共轭）。常数非负半轴上的自洽映射以 \(\kappa_0<1\) 压缩，得到常数固定点 \(\bar c\)。冻结此同一对角值，两块刚度只相差端面秩项 \(g\sum_a(e_{L,a}-e_{R,a})(e_{L,a}-e_{R,a})^\top\)。两逆之差取对角，每项是自由板和周期板两个端面列差的乘积。周期板列差的绝对值至多 \(\nu^{-2}\)。自由板列差的绝对值和至多 \(2(G_{\bar c}^{\rm free}w)_x\)，其中系数 2 同时覆盖两面重合。于是冻结的对角映射之差满足 \(\|T_{\rm free}(\bar c)-\bar c\|_w\le2g/(\nu^2\delta_\alpha)\)。对自由板固定点 \(c\) 吸收 \(\kappa_\alpha\|c-\bar c\|_w\)，得到原方程中的估计
\[
 |3\varepsilon(c_x-\bar c)|\le
 \frac{6g\varepsilon}{\nu^2\delta_\alpha(1-\kappa_\alpha)}e^{-\alpha d_x}.
\]
这给出了下一步形式化 (28) 所需的明确常数和有限板比较对象。它没有估计法向反射振幅、掠射频率或三维振荡积分，所以不能代作 (26) 的证明。
