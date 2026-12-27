# 原开板的式 (26)、四阶返回和三角积分

[第四轮第一节](../rounds/ROUND4_REFLECTED_PROPAGATION.md#1-要证的传播界与它在原量中的位置)的式 (26) 已在 Lean 中证明。下面分别列出原坐标结论、色散输入的证明、代回的量和还未接上的图。命名空间为 SlabHeat3D，角度证明在其下的命名空间 Dispersion 中。

## 未截短的开板

取 \(\nu>0\)、固定 \(A,B\ge0\)，端面摩擦系数和键系数均为一。[slab_covariance_decay](../../lean/SlabHeat3D/SlabPositionDecay.lean) 给出 \(E,C>0,\ 3E<\nu^4\)。对所有 \(M>0,\ n\le AM,\ 0\le\epsilon\le E,\ 0\le t\le Bn\)，
\[
 \max_{i,j}\left|(E^{qq}(t)K_H^{-1})_{ji}\right|
 \le C(1+t)^{-7/6}.
\]
这里大写 \(E\) 单独出现时是耦合阈值，带时间的 \(E^{qq}(t)\) 是状态传播的子块。每个指标包含一层和两个周期坐标。源点 \(i\) 给初态 \((K_H^{-1}e_i,0)\)，读取点为 \(j\)。刚度是该尺寸开板的自洽 Hartree 刚度，漂移保留两个端面阻尼。阈值已保证构造正根所需的不等式。常数可依赖 \(\nu,A,B\)，没有对增长的 \(B\) 或任意长时间取一致上界。该结论属于谐参考传播，真实非线性轨道的替换误差仍需独立证明。

## 从局部相位回到原周期核

设 \(u=(m,v)\)，\(m\) 是完整质量平方，\(\Phi_u(z)=\sqrt{m+6-2\sum_j\cos z_j}-v\cdot z\)。沿用[全部驻点的局部估计](STATIONARY_DECAY.md)。其余点可以选固定方向 \(d\)，使 \(\partial_d\Phi\ne0\) 且质量为正，在同一联合邻域内成立。

1. [NonstationaryWeight](../../lean/SlabHeat3D/NonstationaryWeight.lean) 对联合振幅定义 \(La=\partial_d(a/\partial_d\Phi)\)。只在闭支撑上使用分母非零，外部振幅在邻域内为零。导数不扩大闭支撑。把紧支撑投影到三个角上，以其体积和振幅上界控制无振荡时的积分，常数对 \(u\) 一致。
2. [NonstationaryParts](../../lean/SlabHeat3D/NonstationaryParts.lean) 沿实直线求导，并在三维 Lebesgue 测度上分部，得到 \(\int e^{-\mathrm{i}t\Phi}La=\mathrm{i}t\int e^{-\mathrm{i}t\Phi}a\)。[两次应用](../../lean/SlabHeat3D/NonstationaryDecay.lean)给出 \(t^{-2}\)。结合短时间的粗界，所有中心均有 \(t^{-7/6}\) 局部界。
3. [CompactAngleDecay](../../lean/SlabHeat3D/CompactAngleDecay.lean) 选有限个局部截断，递推 \(P\leftarrow P+(1-P)\chi\)。在预定正质量紧集上最终 \(P=1\)，且对任意联合 \(C^3\) 振幅 \(a\)，\(aP\) 都有上述积分界。由此也得到任意支撑在正质量区的联合紧支撑 \(C^3\) 振幅的结论。
4. [PeriodWindow](../../lean/SlabHeat3D/PeriodWindow.lean) 用零到一的光滑过渡 \(S\) 构造 \(w_a(x)=S(x-a)-S(x-a-2\pi)\)。支撑包含于 \([a,a+4\pi]\)，在首周期上 \(w_a(x)+w_a(x+2\pi)=1\)。因此对连续周期函数 \(F\)，
   \[
      \int_a^{a+2\pi} F(x)\,dx=\int_{\mathbb R}F(x)w_a(x)\,dx.
   \]
   [LiftedAngles](../../lean/SlabHeat3D/LiftedAngles.lean) 对三个变量逐次使用，起点依次是 \(-\pi,0,0\)，并用紧支撑保证换序。边和角也随同各坐标拼回。
5. [KernelLift](../../lean/SlabHeat3D/KernelLift.lean) 使用整数频率 \(k\) 的精确周期性。令 \(v=k/t\)，负时间符号的原核成为
   \[
   (2\pi)^{-3}\int_{\mathbb R^3} e^{-\mathrm{i}t\Phi_u(z)}
     w_{-\pi}(z_1)w_0(z_2)w_0(z_3)\,dz .
   \]
   紧集选为质量闭区间、速度闭盒和这三个权重的联合闭支撑之积。先选 \(P\)，再取统一常数。周期性仅在代入整数频率后使用。
6. [ScalarDecay](../../lean/SlabHeat3D/ScalarDecay.lean) 接回[盒外移线、短时间和共轭](SCALAR_DISPERSION.md)。在任意固定正质量闭区间内，对所有整数频率、两个时间符号和 \(t\ge0\)，归一化常振幅核乘以 \((1+t)^{7/6}\) 后一致有界。对实际反射路径使用的 TripleStrip 振幅族，若条带半宽 \(r>0\)，上界 \(K\ge0\)，同一常数只需再乘 \(K\,\mathrm{spectralMass}(r)^3\)。该步复用有限傅里叶逼近和绝对系数和，允许随尺寸换振幅。

这给出[第四轮第六节式 (35)](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)在原反射证明实际调用的强度。论文另写到只假定统一光滑界的振幅族。此处未形式化任意此类族只用有限导数范数的全局常数，也未提取满秩的更快指数。两个额外结论都未用作 (26) 的前提。

[local_scalar_dispersion](../../lean/SlabHeat3D/ScalarDecay.lean) 可直接取单侧宽度一。[既有比较定理](../../lean/SlabHeat3D/LocalScalarDispersion.lean) 从同一块板的实际背景质量出发，已经计入原板与截短板之差、反射及横向像和误差。代入后得到上面的 (26)，无剩余色散假设。

## 两个不同的代回结果

**原四阶返回。** [SlabReturnTail](../../lean/SlabHeat3D/SlabReturnTail.lean) 将 (26) 代入[四位置张量配对](POSITION_COVARIANCE_RETURN.md)。对 \(0\le T\le b\le Bn\)，有
\[
 \left|\int_T^b\langle R_2X,e^{tC_4}R_2Y\rangle_4\,dt\right|
 \le C'\|X\|_2\|Y\|_2(1+T)^{-1/6}.
\]
取 \(B=1,T=0,b=n\)，对称 \(X\) 和任意 \(Y\) 满足
\(\left|\langle X,D_nY\rangle_2\right|\le C'\|X\|_2\|Y\|_2\)，其中 \(\|X\|_2^2=2!\sum_{ab}X_{ab}^2\)。这去除了随 \(n\) 增长的上界。带符号碰撞极限及有效逆控制仍开放。

**指定四顶点图的正上界。** [第三轮式 (21)–(22)](../rounds/ROUND3_RECEIVER_PAIR.md) 使用 \(V=(n+1)M^2\) 和 \(H=E^{qq}K_H^{-1}\)。[SlabBubble](../../lean/SlabHeat3D/SlabBubble.lean) 从原位置列逐项验证
\[
 b_n(t)=\left(V^{-1}\sum_{ij}H_{ji}(t)^4\right)^{1/2}
 \le \nu^{-2}\max_{ij}|H_{ji}(t)|.
\]
这里用了每行平方和至多 \(\nu^{-4}\)。若 \(b_n(t)\le K(1+t)^{-7/6}\)，对 \(0\le L\le Bn\)，[BubbleMoments](../../lean/SlabHeat3D/BubbleMoments.lean) 给出
\[
 I_j(L)=\int_0^L t^j b_n(t)\,dt,\qquad
 I_0\le6K,\qquad I_1\le(6/5)K(1+L)^{5/6}.
\]
对 \(n\ge1,\epsilon^2n\le D\)，[BubbleScale](../../lean/SlabHeat3D/BubbleScale.lean) 给出 (22) 右侧的 \(C_D n^{-1/6}\) 界。[EvenTriangle](../../lean/SlabHeat3D/EvenTriangle.lean) 用 \((x,y)\mapsto(-x,-y)\) 把偶对称上界的两个三角形拼成方形。[BubbleTriangle](../../lean/SlabHeat3D/BubbleTriangle.lean) 用 \(y-x\le|x|+|y|\) 得到
\[
 \frac{162\epsilon^4(n+1)}{4\nu^4}
 \int_{-L}^L\int_x^L(y-x)b_n(|x|)b_n(|y|)\,dy\,dx
 \le \frac{162\epsilon^4(n+1)}{\nu^4}I_0 I_1
 \le C_D n^{-1/6}.
\]
这里的偶延拓按绝对时差定义。[带号收缩与中窗](SIGNED_CROSS.md)已核对负时差的转置、式 (18)–(20) 和两层窗权，在时差坐标中达到同阶上界。[原有序时间域上的式 (27)](ORDERED_CROSS.md)已证明，覆盖首轮 (7) 写出的完整积分及可测截取。[高斯部分的重数](GAUSSIAN_CROSS.md)已证明，并已在[指定端口的连续位置场](BROWNIAN_FIELD.md)上逐样本积分。[完整相空间方程](REFERENCE_RECORD.md)已核对。[首轮 (5)](MOMENTUM_RESPONSE.md)已从真实变分证明。[式 (6) 的迭代](ORDERED_INSERTION.md)已接入该图并保留余项。式 (17) 的独立公式也待核对。其他配对、非线性余项、至⑥.6的剩余依赖及⑥.7累计漂移均未由此关闭。

[物理命题核对](../../lean/PhysicalStatementChecks.lean) 展开原核符号和归一化，检验阈值足以构造实际刚度，并将三角积分直接写成未截短开板的原坐标列。构建与审计见[证明对照表](PROOF_MAP.md)。
