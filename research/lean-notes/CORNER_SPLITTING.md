# 有界速度下秩一驻点的精确分裂

[第四轮第六节](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)需要在变化质量下证明式 (35)。对[实际 Hartree 板](SCALAR_DISPERSION.md)，已经归约到常振幅核。这里证明其秩一驻点的局部坐标、消元后的三次项以及三次导数对参数扰动的一致性。最后的振荡积分界仍开放。

## 原积分中的相位

[PhaseDifferential](../../lean/SlabHeat3D/PhaseDifferential.lean) 把核写成三角度平均，指数为 \(-it\Phi\)，其中 \(v=k/t\)，\(m\) 为完整质量平方，且
\[
 W=\sqrt{m+6-2\sum_j\cos z_j},\qquad \Phi=W-v\cdot z.
\]
以下对任意 \(m>0\) 成立。记 \(s_j=\sin z_j,\ c_j=\cos z_j\)。沿任意曲线及任意固定方向求导给出
\[
 D\Phi[u]=s\cdot u/W-v\cdot u,\qquad
 W D^2\Phi[u,d]=\sum c_j u_jd_j-(s\cdot u)(s\cdot d)/W^2.
\]
[PhaseRank](../../lean/SlabHeat3D/PhaseRank.lean) 用任意四方向的二阶子式定义秩至多一。坐标子式同时为零迫使三个余弦全为零，反向也成立。此时第一轴二阶导数是 \(-W^{-3}<0\)，故秩恰为一，核为 \(s\cdot u=0\)。其他点至少有一个非零二阶子式。[StationaryCurves](../../lean/SlabHeat3D/StationaryCurves.lean) 给出驻点方程 \(s_j=v_j W\) 与式 (36) 的圆约束。

## 带质量和速度参数的横向消元

固定秩一驻点的第一角 \(a\)。让 \(m,v\) 和两个自由角 \(b,c\) 在中心附近变化。设
\[
 D=m+6-2\cos b-2\cos c,\quad
 \Delta=v_1^4+1-v_1^2D,\quad C=v_1^2-\sqrt{\Delta},\quad
 A=a-\arcsin(\sin a\, C).
\]
中心有 \(\Delta=v_1^4>0,\ C=0,\ \sin a\,v_1>0\)。[NormalBranch](../../lean/SlabHeat3D/NormalBranch.lean) 证明在邻域中保持的严格条件 \(m>0,\ \Delta>0,\ \sin a\,v_1>0,\ |\sin a\,C|<1\) 足以固定分支。具体地，\(\cos A=C\)，\(\sin A=v_1 W(A,b,c)\)，因此横向导数为零，横向二阶导数为 \(-\sqrt\Delta/W(A,b,c)<0\)。符号选择覆盖所有正弦组合。

用 \(r\) 表示相对 \(A\) 的角位移。对 \(f=\cos,\sin\)，令
\[
 R_f(r)=[f(r)-f(0)-r f'(0)]/r^2,\qquad R_f(0)=f''(0)/2.
\]
[SmoothRemainder](../../lean/SlabHeat3D/SmoothRemainder.lean) 用两次解析差商处理零点。[NormalSquare](../../lean/SlabHeat3D/NormalSquare.lean) 代回平方根，得到精确恒等式
\[
 \Phi(A+r,b,c)=\Phi(A,b,c)-r^2 H,\qquad
 H=\frac{v_1^2+2\cos A\,R_{\cos}(r)-2\sin A\,R_{\sin}(r)}
 {W(A+r,b,c)+W(A,b,c)+v_1r}.
\]
零位移处 \(H=\sqrt\Delta/(2W(A,b,c))>0\)。[CornerSplitting](../../lean/SlabHeat3D/CornerSplitting.lean) 证明 \(u=r\sqrt H\) 连同全部参数有联合光滑局部逆。正反复合在各自邻域内都是恒等，逆映射保持参数。在新坐标中横向项严格等于 \(-u^2\)。另两个速度分量任意，因为它们在线性相位差里抵消。

## 真实剩余相位的三次导数

在中心 \(z\) 取方向
\[
 d=(s_1(x+\sqrt3 y),s_2(x-\sqrt3 y),-2s_3x).
\]
[CornerCoordinates](../../lean/SlabHeat3D/CornerCoordinates.lean) 证明这恰好一次参数化核平面，且 \(|d|^2=6(x^2+y^2)\)。[ReducedPhase](../../lean/SlabHeat3D/ReducedPhase.lean) 令两个自由角沿 \(d_2,d_3\) 走直线，第一角始终取上面的 \(A\)。微分横向驻点方程可知这条曲线的切向量正是 \(d\)。二阶及三阶求导中的曲线加速度项乘上核方向的 Hessian，三阶曲线导数项乘上零梯度。因而沿此实际曲线的相位 \(F\) 满足
\[
 F'(0)=F''(0)=0,\qquad
 F'''(0)=\frac{6P(x,y)}{\sqrt{m+6}},\qquad P=x^3-3xy^2.
\]
这里的 6 区分了三阶导数和 Taylor 系数。

[StableCubic](../../lean/SlabHeat3D/StableCubic.lean) 固定中心的方向坐标，让质量、三维速度、两个自由角独立移动。对任意误差容限，存在同一个参数邻域，使全部 \((x,y)\in[-1,1]^2\) 的实际三次导数 \(T(x,y)\) 都在上述中心值的容限内。证明使用联合光滑性和紧方向盒。

[CornerStrength](../../lean/SlabHeat3D/CornerStrength.lean) 验证
\(P(x,y)^2+P(-y,x)^2=(x^2+y^2)^3\)。在单位圆上的零方向，沿 \((-y,x)\) 的导数绝对值为 3。缩小上述联合邻域后，对所有单位方向同时有
\[
 |T(x,y)|+|T(-y,x)|>4/\sqrt{m+6}.
\]
右侧的质量取中心值。邻近参数无须仍为驻点，也无须保持 Hessian 秩一。

## 离积分估计还差什么

这个下界允许一个方向的三次项消失。它本身不能给出二维 \(t^{-2/3}\)。尚需把逆映射用于带局部截断和 Jacobian 的积分，控制横向二次积分及余下振幅的导数。在二维相位中还须控制无迹 Hessian 的中心、外环带求和和内球退化方向消元后的四次项。秩二点的一元有限阶、其余局部估计和紧覆盖也仍需验证。因此式 (26) 仍依赖未证的 LocalScalarDispersion。

[后续的移动中心与小梯度积分](PLANAR_SUBLEVEL.md)已接合原角度的局部逆，完成无迹 Hessian 的中心移动、外环带的梯度分离及小梯度部分求和。大梯度区和内区的剩余积分仍开放。

[完整二维积分](PLANAR_DECAY.md)已处理大梯度和内区。下一步须把这里的角度逆映射、Jacobian 和局部截断实际带入横向平方积分，并控制所得平面振幅及其一阶导数。

[原三角度积分的后续证明](RANK_ONE_ANGLES.md)已完成实际 Jacobian、横向平方、混合导数和全部秩一邻域的有限覆盖。原标量色散前提现已等价归约到一个在这些驻点附近恒为零的光滑振幅所对应的核。剩余估计仍开放。
