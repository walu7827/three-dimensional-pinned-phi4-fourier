# 在指定两面布朗驱动上实现共同位置场

[首轮 (5)–(7)](../rounds/ROUND1_CROSSING.md) 的高斯项在四个时空点使用同一条轨道。现在可以先对每个样本在两个原时间单形上积分、求带号总和，再取期望。[drive_graph_eq](../../lean/SlabHeat3D/DriveGraph.lean) 证明结果恰等于[共同高斯律](GAUSSIAN_CROSS.md)给出的完整六项。减去另五项后，原中窗中的差趋于零。下文的构造使用指定的独立端口布朗运动。[同浴相空间解](REFERENCE_RECORD.md)已把这一构造接回完整位置、动量方程。[真实初始动量变分](MOMENTUM_RESPONSE.md)也已接回式 (5)。

## 实际样本与系数

取有限开板、单位摩擦、\(\nu>0,\ g,\epsilon\ge0,\ 3\epsilon<\nu^4\)，\(U=K_H^{1/2}\)。在能量坐标中，取协方差为单位矩阵的中心高斯向量 \(Z\)，独立于 [bathLaw](../../lean/SlabHeat3D/BathNoise.lean) 上的所有 \(B_o=\mathrm{bathPath}_o\)。端口 \(o\) 包含面标记和横向格点，\(b_o\) 为对应物理格点。用原系数传播得到位置读数行 \(A_i(t)\)。[driveField](../../lean/SlabHeat3D/DrivenField.lean) 定义
\[
 X_i(t)=A_i(t)\cdot Z+\sqrt2\sum_o
 \int_0^t E^{pp}_{i b_o}(t-r)B_o(r)\,dr,\qquad t\ge0 .
\]
这是普通时间积分。由[原状态方程](../../lean/SlabHeat3D/NativePositionCovariance.lean)，\(q(r)=E^{qp}_{i b_o}(t-r)\) 满足 \(q(t)=0,\ q'(r)=-E^{pp}_{i b_o}(t-r)\)。这解释了按分部积分写位置噪声时的符号和端点。[positionResponse](../../lean/SlabHeat3D/HartreeDrive.lean) 验证这两个等式。下面直接证明样本公式的分布，无需预设随机积分等距式。drive_continuous 对每个样本证明时间连续，drive_joint_measurable 给出联合可测性。

## 共同时间上限从哪里来

[PortReading](../../lean/SlabHeat3D/PortReading.lean) 在原浴概率空间的 \(L^2\) 中证明
\[
 \langle B_o(u), B_p(r)\rangle
 ={\bf1}_{o=p}\min(u,r),\qquad u,r\ge0 .
\]
它也给出均方连续性。不同面即使对应同一物理格点，端口仍独立。对连续权重 \(f\)，[PortFubini](../../lean/SlabHeat3D/PortFubini.lean) 用 \(\mathbb E|B_o(r)|\le1+r\) 控制有限时间上的绝对积分。[path_port_ae](../../lean/SlabHeat3D/PathPortIdentity.lean) 在每个可测事件上比较积分，证明 \(L^2\) 向量值积分与逐样本积分几乎处处相等。这里的等式逐个固定终点成立。后续连续版本直接使用逐样本公式。

设 \(s\le t\)。对终点为 \(t\) 的响应 \(G\)，将时间区间在 \(u\le s\) 处分开，[minimum_integral](../../lean/SlabHeat3D/MinimumIntegral.lean) 得到
\[
 \int_0^t -G'(r)\min(u,r)\,dr=\int_0^u G(r)\,dr .
\]
再对终点为 \(s\) 的响应 \(F\) 分部积分，右端与 \(-F'(u)\) 的积分等于 \(\int_0^s F(u)G(u)\,du\)。交换两时刻覆盖另一种顺序。[driven_pair](../../lean/SlabHeat3D/DrivenCovariance.lean) 因而给出噪声部分的二点函数
\[
 2\int_0^{\min(s,t)} \sum_o
 E^{qp}_{i b_o}(s-r) E^{qp}_{j b_o}(t-r)\,dr .
\]
加上 \(A_i(s)\cdot A_j(t)\)，恰好得到上轮的完整板协方差 \(H_{ij}(s-t)\)。

## 同一联合律

二点函数本身不足以识别四点期望。为此逐个验证任意有限组读数的每个实线性组合为高斯。

1. [PortSpan](../../lean/SlabHeat3D/PortSpan.lean) 从同一端口布朗运动的有限维分布得到线性张成空间中的高斯性。[GaussianLimitL2](../../lean/SlabHeat3D/GaussianLimitL2.lean) 从均方收敛抽取几乎处处收敛子列，对模为一的特征函数用支配收敛，并用范数连续性识别极限方差。这也覆盖零方差。
2. [DrivenGaussian](../../lean/SlabHeat3D/DrivenGaussian.lean) 在上述闭线性空间内积分，证明所有时刻的卷积仍联合高斯。每个端口的整组读数只依赖该端口的原始样本坐标，所以可在端口之间使用独立性。没有将同一端口的不同时刻独立化。
3. [EnergyNormal](../../lean/SlabHeat3D/EnergyNormal.lean) 和 [NormalProduct](../../lean/SlabHeat3D/NormalProduct.lean) 将独立初态加入同一联合律，两个混合项由零均值消失。[NormalBlock](../../lean/SlabHeat3D/NormalBlock.lean) 用有限向量的所有线性投影和对偶特征函数识别其分布。
4. [drive_finite_law](../../lean/SlabHeat3D/DrivenField.lean) 给出允许重复标签的任意有限组分布等式。[forward_law](../../lean/SlabHeat3D/ForwardLaw.lean) 再由柱集上的唯一性得到全部非负时间的共同分布。Lean 将两侧的负时间参数都读成零时刻，以便继续使用原索引类型。该约定没有构造负时间驱动。

## 先在样本上积分

写 \(S_i(t)=X_i(t)^2-c_i\)。由同点公式 \(\mathbb E S_i(t)^4=60c_i^4\)，[DriveFourth](../../lean/SlabHeat3D/DriveFourth.lean) 证明
\[
 \mathbb E|S_aS_bS_cS_d|
 \le 60(c_a^4+c_b^4+c_c^4+c_d^4).
\]
[DriveTracks](../../lean/SlabHeat3D/DriveTracks.lean) 将这个与四个观测时刻无关的界乘上两链权重的绝对值。在固定记录时长 \(u\) 下，权重连续，两个有序时间单形有界，故样本和四个内部时间的乘积测度上绝对可积。

[DriveGraph](../../lean/SlabHeat3D/DriveGraph.lean) 的 pathGraph 在同一条显式路径上计算两链，保留左右端口、两个符号和系数 \(((3\epsilon)^2)^2/(2M^2)\)。drive_track_exchange 交换期望与四个内部时间积分，path_graph_integrable 和 drive_graph_eq 给出
\[
 \mathbb E[\mathrm{pathGraph}(u)] = \mathrm{fieldGraph}(u).
\]
接着对这个期望做记录平均和中窗积分。drive_middle_difference 给出减去其余五项后与式 (7) 的严格等式。drive_cross_vanishes 在[原衰减定理](ORDERED_CROSS.md)的同一缩放下给出消失。固定板的绝对可积界没有被用作跨尺寸的衰减界。此处也没有将期望移到整个外窗之外。

## 后续接合

[参考方程与真实回返](REFERENCE_RECORD.md)已证明同一位置场来自归一化 Hartree 初态与原端口驱动下的唯一相空间解，并分别写出真实四次轨道和初态律的变化。[式 (6) 的迭代](ORDERED_INSERTION.md)已接到真实响应，保留完整余项。原动力学尺度上的期望差、其他配对、更深返回以及至⑥.6 的其余依赖仍开放。⑥.7 累计漂移保持开放。
