# 从有限横截面到固定有限个连续三维积分

[第四轮式 (34) 后的周期化](../rounds/ROUND4_REFLECTED_PROPAGATION.md)已接回未截短 Hartree 位置读数。[四条路径](ANGULAR_PATHS.md)给出的复邻域允许直接沿横向移线。这里用它把远像误差压到指数小，并保留近像的准确相位。

## 原式现在还需要什么

[weighted_hartree_images](../../lean/SlabHeat3D/HartreeImages.lean) 固定 \(\nu>0\)、穿越窗 \(B\ge0\) 和纵横比常数 \(A\ge0\)。存在 \(E,C>0\) 和固定整数 \(J>0,H,N\)，使得在
\[
 n\ge N,\quad M\ge1,\quad n\le AM,\quad
 0\le\epsilon\le E,\quad 0\le t\le Bn
\]
时，每对格点的原读数 \(P_{ij}(t)\) 都满足
\[
 (1+t)^{7/6}\left|P_{ij}(t)-
 \sum_{u,v\in S_H}\sum_b I_b(d_1+Mu,d_2+Mv)\right|\le C,
 \qquad S_H=\{-H-1,\ldots,H+1\}.
\]
\(d_1,d_2\) 是接收点减源点所得横向位移在 \([0,M)\) 中的整数代表。\(b\) 遍历两种时间符号、\(J\) 次往返取值和四条路径。总项数为 \(8J(2H+3)^2\)，与两种尺寸、位置及时间无关。这里仅用到 \(n\le AM\)，不要求另一个方向的比例界。

[continuousImage](../../lean/SlabHeat3D/ContinuousImages.lean) 展开为
\[
 I_b(l,m)=\frac{1}{(2\pi)^3}
 \int_{-\pi}^{\pi}d\theta\int_0^{2\pi}dy\int_0^{2\pi}dx\,
 e^{i(L_b\theta-lx-my+\sigma_b t\omega)}
 F_b(\theta,x,y).
\]
\(F_b\) 含 \(1/(2\omega^2)\)，频率平方用本板的 \(\nu^2+3\epsilon c_{\rm per}\) 加离散 Laplace 符号。自洽质量和两个端层都保持原值。横向负号来自仓内的端面特征约定，对式 (35) 的全整数频率上确界没有影响。

因此要得到 (26)，还需证明这些连续积分有一致的 \((1+t)^{-7/6}\) 衰减。现有误差界本身没有给出该衰减。

## 一个方向的精确恒等式

对 \(2\pi\) 周期、在 \(|\Im z|\le r\) 上复可微且模不超过 \(K\) 的函数，定义
\[
 c_l=\frac1{2\pi}\int_0^{2\pi}e^{-ilx}f(x)\,dx.
\]
[矩形移线](../../lean/SlabHeat3D/StripCoefficients.lean)按 \(l\) 的符号移到下边或上边。两条竖边因周期性相消，故 \(|c_l|\le K e^{-r|l|}\)。[逐点恢复](../../lean/SlabHeat3D/StripSeries.lean)由这个可和界和 Mathlib 的圆周 Fourier 定理得到。再用原网格特征正交，[grid_image_series](../../lean/SlabHeat3D/GridImages.lean)证明绝对收敛的等式
\[
 \frac1M\sum_{k=0}^{M-1}e^{-2\pi ikd/M}f(2\pi k/M)
 =\sum_{j\in\mathbb Z} c_{d+Mj}.
\]
取 \(d=M-1\) 时，\(j=-1\) 对应频率 \(-1\)。偶数周期的对径点保留正负两个最近代表。\(M=1\) 也成立。

## 远像的代价

当 \(j\notin S_H\) 时，[整数距离估计](../../lean/SlabHeat3D/ImageTail.lean)给出
\(2|d+Mj|\ge HM+|j|\)。于是单轴尾项至多为
\[
 T_H=K e^{-rHM/2}\sum_{j\in\mathbb Z} e^{-r|j|/2}.
\]
[第二个方向](../../lean/SlabHeat3D/TransverseImages.lean)先对已做一轴网格平均的函数用同一个估计。该平均的系数绝对值之和为一，保留条带界。对每个留下的系数，再把里面的另一个网格平均替换为有限像和。归一化积分不放大逐点误差，两轴合计至多 \((1+|S_H|)T_H\)。[法向积分](../../lean/SlabHeat3D/IntegratedImages.lean)仍保留该界。这样只需交换有限和与积分，没有用未经证明的二维无限和换序。

[实际波](../../lean/SlabHeat3D/PlaneWaves.lean)限制到原网格后逐项等于 (34)。[物理条带](../../lean/SlabHeat3D/PhysicalWaveRegion.lean)中，法向角保持实数，故 \(L_b\) 不带来模长损失。浴系数的界给出 \(|\sigma_b\omega|\le1+1/r\)。[所有项合并](../../lean/SlabHeat3D/PhysicalImageFields.lean)可取
\(K=K_J e^{Wt}\)，其中 \(W=1+1/r\)。由[穿越窗选参](../../lean/SlabHeat3D/BallisticImages.lean)，只需预先取
\[
 rH/2\ge WBA+1.
\]
于是 \(t\le Bn\le BAM\) 时，**横向截断本身**的误差至多为 \(D e^{-M}\)，乘上 (26) 的时间权重后仍一致有界。原读数还含先前移线、有限反射及端层截短的误差，合并时仅对总误差主张上述带权界。

## 后续证明

[常振幅归约](SCALAR_DISPERSION.md)已利用一致三角多项式逼近，将变化振幅移入整数频率平移。仅需有界速度、一个时间符号和单侧质量邻域内的常振幅色散。该步和后续的非线性输运尚未闭合。
