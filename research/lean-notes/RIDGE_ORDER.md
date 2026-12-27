# 秩二消元后的有限阶与一元积分

[第四轮第六节式 (35)–(36)](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)需要在秩二驻点消去两个方向，再从剩余一元相位得到至少 \(t^{-1/6}\)。这里直接对原驻点方程沿曲线求导，绕开局部商代数的重数比较。所有声明在 SlabHeat3D.Dispersion 中。

## 实际得到的局部结论

取完整质量平方 \(m>0\)，速度 \(v\)，角度 \(z\)，相位
\[
 \Phi_{m,v}(y)=W(y)-v\cdot y,\qquad
 W(y)=\sqrt{m+6-2\sum_j\cos y_j}.
\]
若 \(z\) 是驻点且 Hessian 秩至少二，[ridge_estimate](../../lean/SlabHeat3D/RidgeIntegral.lean) 构造固定基 \(e,d,k\)，联合解析图 \(g=(g_1,g_2)\)，阶数 \(2\le n\le6\) 及 \(\delta,M,K>0\)。对控制参数 \(u=(m',v')\) 和线坐标 \(s\)，定义
\[
 Y(u,s)=z+sk+g_1(u,s)e+g_2(u,s)d,\qquad
 f_u(s)=\Phi_{m',v'}(Y(u,s)).
\]
在 \(\|u-(m,v)\|\le\delta,\ |s|\le\delta\) 上，沿 \(e,d\) 的一阶导数为零，限制 Hessian 的首个主元和二阶行列式都非零，且
\[
 1\le M |f_u^{(n)}(s)|.
\]
对这个区间内任意 \([\alpha,\beta]\)，任意在各点为 \(C^1\) 的复振幅 \(a\) 和 \(t\ge1\)，有
\[
 \left|\int_\alpha^\beta e^{-it f_u(s)}a(s)\,ds\right|
 \le K t^{-1/6}
 \left(|a(\beta)|+\int_\alpha^\beta |a'(s)|\,ds\right).
\]
各常数可以依赖参考驻点。[OffCorners.stationary_estimate](../../lean/SlabHeat3D/RidgeIntegral.lean) 将此结论用于[原归一化核的剩余支撑](RANK_ONE_ANGLES.md)中的每个驻点，含满秩情形。

## 原梯度的五阶消失迫使切向量为零

设 \(y(s)\) 为过参考点的解析曲线。如果原相位各固定方向的一阶导数沿曲线在零处从零阶到五阶全部消失，则各坐标误差
\[
 r_j=\sin(y_j)/W-v_j
\]
同样消失。写 \(c_j=\cos y_j,\ w=W^2,\ a_j=v_j^2\)。[ApproximateCircle](../../lean/SlabHeat3D/ApproximateCircle.lean) 使用精确等式
\[
 c_j^2+a_j w-1=-r_j W(\sin y_j+v_j W).
\]
[FiveDerivatives](../../lean/SlabHeat3D/FiveDerivatives.lean) 用 Leibniz 公式把五阶消失传给左边。这里没有把曲线上各点假设成完整驻点。以下下标表示零点处的普通导数，不除阶乘。用 \(x,y,z\) 暂记三条余弦函数。[CircleJet](../../lean/SlabHeat3D/CircleJet.lean) 保留例如
\[
 2x_0 x_4+8x_1x_3+6x_2^2+a_x w_4=0,\qquad
 2x_0 x_5+10x_1x_4+20x_2x_3+a_x w_5=0.
\]
能量恒等式给出 \(w_j+2(x_j+y_j+z_j)=0\) 对 \(j=1,\ldots,4\) 成立。

### 三个余弦全非零

写 \(\lambda_i=a_i/c_i(0)^2\)。令 \(S_j=\sum_i c_i(0)\lambda_i^j\)。假设 \(w_1\ne0\)。从圆约束逐次解出一到四阶余弦导数并代入能量恒等式，依次得
\[
 S_1=1,\qquad S_2=S_3=S_4=0.
\]
第四阶代入时保留 \(4\lambda_i^2(4w_1w_3+3w_2^2)\)、\(36\lambda_i^3 w_1^2w_2\) 与 \(15\lambda_i^4 w_1^4\) 等项，见 CircleJet.regular 中的 \(16c_i^{(4)}(0)\) 公式。

[CosineMoments](../../lean/SlabHeat3D/CosineMoments.lean) 令三次多项式 \(P\) 的三个根分别为非零比值，零比值对应的根换成 1。重复根照留。于是 \(\lambda_iP(\lambda_i)=0\)，而 \(P(0)\ne0\)。按 \(c_i(0)\) 加权求和，二至四阶矩消失后只剩 \(P(0)S_1=0\)，矛盾。因此 \(w_1=0\)，三条余弦的一阶导数也为零。

### 一个或两个余弦为零

[VanishingCosines](../../lean/SlabHeat3D/VanishingCosines.lean) 先用零余弦处 \(a_iw_0=1\) 推出 \(w_1=0\)。非零余弦的一阶导数随即为零。只有一个零余弦时，由能量一次式即可结束。

若 \(x_0=y_0=0,\ z_0\ne0\)，则 \(a_x=a_y\) 且 \(y_1=-x_1\)。若 \(x_1\ne0\)，二阶式给 \(w_2\ne0\)。相减三、四、五阶圆约束，依次得到 \(y_j=-x_j\) 对 \(j=2,3,4\) 成立。故
\[
 w_2=-2z_2,\qquad w_4=-2z_4,\qquad z_2\ne0.
\]
第三个角的二阶式迫使 \(a_z=z_0\)，此时四阶式化为 \(6z_2^2=0\)，仍矛盾。这里第五阶用于确定 \(y_4\)，没有预先丢弃可能抵消的分支。

[GradientRigidity](../../lean/SlabHeat3D/GradientRigidity.lean) 最后还原角度。正频率及 \(w_1=0\) 给出 \(W'=0\)。梯度的一阶消失给出每个正弦的一阶导数为零。结合余弦导数和单位圆，三个角度导数都为零。这就完成了沿任意上述曲线的排除结论。

## 构造实际临界曲线并取得统一下界

[HessianPlane](../../lean/SlabHeat3D/HessianPlane.lean) 对实际对称 Hessian \(H\) 极化。若所有二次方向都为零，则 \(H=0\)。选定 \(H(e,e)\ne0\) 后，若任意 \(d\) 都使面内行列式为零，再极化得
\[
 H(e,e)H(x,y)=H(e,x)H(e,y).
\]
这迫使所有二阶子式为零，违反秩条件。[PlaneFrame](../../lean/SlabHeat3D/PlaneFrame.lean) 取平面外的 \(k\)，证明 \(B(s,x,y)=sk+xe+yd\) 是线性双射。

[StationaryMap](../../lean/SlabHeat3D/StationaryMap.lean) 和 [StationaryInverse](../../lean/SlabHeat3D/StationaryInverse.lean) 对联合映射
\[
 (u,s,x,y)\mapsto
 (u,s,\partial_e\Phi_u(z+B(s,x,y)),\partial_d\Phi_u(z+B(s,x,y)))
\]
证明中心微分可逆。核向量的参数和 \(s\) 分量先为零，余下两维由非零行列式消掉。[CriticalGraph](../../lean/SlabHeat3D/CriticalGraph.lean) 在局部解析逆的最后两个输入取零，得到 \(g\)。

固定参考参数，曲线的速度是 \(B(1,g'_1,g'_2)\)，必非零。图上两个方向导数恒零，故对任意固定 \(r=(r_1,r_2,r_3)\)，
\[
 \partial_{Br}\Phi(Y(s))=r_1 f'(s).
\]
若 \(f\) 的二至六阶全为零，再用参考点驻性给出的 \(f'(0)=0\)，则所有固定方向的梯度分量沿曲线消失至五阶。与前述切向量结论矛盾。[RidgeOrder](../../lean/SlabHeat3D/RidgeOrder.lean) 因而给出一个可用阶数。

[RidgeStability](../../lean/SlabHeat3D/RidgeStability.lean) 证明各阶线导数对全部参数联合连续，选定的阶数和面内非退化性在同一小盒中保持有效。[RidgeIntegral](../../lean/SlabHeat3D/RidgeIntegral.lean) 直接代入已证的带权区间振荡估计。原秩二与满秩驻点都适用这里的六阶上限。

[物理命题核对](../../lean/PhysicalStatementChecks.lean) 展开原相位符号、导数和权重，还核对了 \(m=17/8,\ z=(\pi/2,\pi/2,\arccos(1/8))\) 的特殊中心。此处第三余弦正好等于第三速度分量的平方。检查确认定理覆盖二次抵消情形，未断言六阶最优。

## 横向积分的推导起点

当前定理估计图上的一元相位。还要把图附近的完整三角度积分归约到该估计。下一步可令 \(h=xe+yd\)，在图上角度 \(Y\) 处使用精确恒等式
\[
 [\Phi(Y+h)-\Phi(Y)] [W(Y+h)+W(Y)+v\cdot h]
 =W(Y+h)^2-W(Y)^2-2W(Y)v\cdot h-(v\cdot h)^2 .
\]
右端一次项由面内驻性消去。可沿用[解析二阶余项](../../lean/SlabHeat3D/SmoothRemainder.lean)将剩余项写成系数随参数、\(s,x,y\) 解析变化的二次式。中心处除回正分母后，系数矩阵是面内 Hessian 的一半。拟用两个非零主元完成配方并证明局部可逆，再控制实际 Jacobian、截断和混合导数以取得两个 \(t^{-1/2}\)。这段换元与积分已在[全部驻点附近的三角度积分](STATIONARY_DECAY.md)中完成。非驻点、周期盒面和全局有限覆盖仍待接合。
