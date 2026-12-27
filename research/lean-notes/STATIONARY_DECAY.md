# 全部驻点附近的三角度积分

[第四轮第六节式 (35)](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)需要对随板厚变化的质量控制色散常数。本页完成其中的驻点局部估计，声明均在 SlabHeat3D.Dispersion 下。

## 量词与原相位

这里 \(m\) 表示完整质量平方，对应论文该节的 \(1+m_{\rm offset}\)。写
\[
 W_m(y)=\sqrt{m+6-2\sum_\ell\cos y_\ell},\qquad
 \Phi_{m,v}(y)=W_m(y)-v\cdot y.
\]
取任意 \(m>0,z\in\mathbb R^3,\ v_\ell=\sin z_\ell/W_m(z)\)。
[stationary_angle_decay](../../lean/SlabHeat3D/StationaryDecay.lean) 先取 \(\eta>0\)。对任意联合 \(C^3\) 复振幅 \(a(u,y)\)，若闭支撑包含于 \(((m,v),z)\) 的半径 \(\eta\) 球内，则存在 \(C_a>0\)，对每个 \(u=(q,w)\) 和每个 \(t>0\)，下式可积且
\[
 \left|\int_{\mathbb R^3} e^{-\mathrm{i}t\Phi_{q,w}(y)}a(u,y)\,dy\right|
 \le C_a t^{-7/6}.
\]
即使 \(u\) 偏离参考驻点，常数也保持不变。邻域外的零振幅包含在量词内。取 \(w=X/t\) 就得到原整数频率的正空间符号。原核的 \((2\pi)^{-3}\) 仍在全局接合时乘回。此处允许参数和三个角相互耦合，常数可依赖整个联合振幅。没有额外断言对任意振幅族自动有相同常数。

秩一使用[已有三角度估计](RANK_ONE_ANGLES.md)，只需要二阶振幅。以下证明同时覆盖秩二和满秩，使用式 (35) 所需的共同指数。满秩处更强的 \(t^{-3/2}\) 未在此推导。

## 两个平方来自精确差分

沿[已构造的临界图](RIDGE_ORDER.md)写 \(Y=Y(u,s)\)、\(f(u,s)=\Phi_{q,w}(Y)\)，取平面增量 \(h=xe+yd\)。令 \(R_g(r)\) 为 \(g\) 在零点的一阶 Taylor 余项除以 \(r^2\) 的解析延拓。定义
\[
 c_\ell=-2\cos Y_\ell R_{\cos}(h_\ell)+2\sin Y_\ell R_{\sin}(h_\ell),\qquad
 D=W_q(Y+h)+W_q(Y)+w\cdot h .
\]
[PlaneDifference](../../lean/SlabHeat3D/PlaneDifference.lean) 将相位差乘以 \(D\)。频率平方差的一次项 \(2\sin Y\cdot h\) 与 \(2W_q(Y)w\cdot h\) 由面内驻性抵消。于是
\[
 D(\Phi_{q,w}(Y+h)-f)=\sum_\ell c_\ell h_\ell^2-(w\cdot h)^2.
\]
中心有 \(D=2W_m(z)>0\) 且 \(c_\ell=\cos z_\ell\)。
[GraphQuadratic](../../lean/SlabHeat3D/GraphQuadratic.lean) 在联合邻域内除回 \(D\)，得到 \(Ax^2+2Bxy+Cy^2\)。三个系数依赖全部变量，在中心等于限制 Hessian 对应项的一半。

由正则平面的选择，\(A\) 和 \(L=C-B^2/A\) 在中心均非零。固定各自的中心符号 \(\sigma,\tau\)，缩小邻域使 \(\sigma A,\tau L>0\)。
[SignedSquares](../../lean/SlabHeat3D/SignedSquares.lean) 验证
\[
 X=(x+By/A)\sqrt{\sigma A},\qquad Z=y\sqrt{\tau L},\qquad
 \Phi_{q,w}(Y+h)=f+\sigma X^2+\tau Z^2.
\]
[ShearInverse](../../lean/SlabHeat3D/ShearInverse.lean) 对保留 \(u,s\) 的整个映射求导。在中心 \(x=y=0\)，系数导数所乘的项消失，横向导数为对角非零的三角矩阵。联合逆函数定理给出两侧局部逆。[GraphCoordinates](../../lean/SlabHeat3D/GraphCoordinates.lean) 先逆转固定线性基，再减去图位移。[RidgeChart](../../lean/SlabHeat3D/RidgeChart.lean) 复合这两对逆，得到原角度 \(y=T(u,s,X,Z)\) 和反向坐标 \(U\)。

## 雅可比、两次分部与常数

[AngleTransfer](../../lean/SlabHeat3D/AngleTransfer.lean) 只对三个积分变量取行列式。局部左逆保证行列式非零，故其绝对值在小邻域上有三阶连续导数。先在新坐标选紧支撑截断 \(\chi\)，再缩小原球，使所选局部逆的像点 \(U(u,y)\) 落在截断恒为一的区域。[TransferIntegral](../../lean/SlabHeat3D/TransferIntegral.lean) 在各参数切片逐一使用换元定理，得到联合 \(C^3\) 紧支撑振幅
\[
 b(u,r)=\chi(u,r)|\det D_rT(u,r)|a(u,T(u,r)),\qquad r=(s,X,Z).
\]
截断外振幅为零，证明不需要局部逆在外部正则。

[RidgeBox](../../lean/SlabHeat3D/RidgeBox.lean) 把闭支撑限制在图的一元估计适用区域，且 \(|X|,|Z|<1\)。偏导的闭支撑仍在同一区域。对实符号 \(\sigma=\pm1\)，令 \(P_\sigma(X)=\int_{-1}^X\exp(-\mathrm{i}\,t\,\sigma x^2)\,dx\)。[SquareParts](../../lean/SlabHeat3D/SquareParts.lean) 对两种符号都证明 \(|P_\sigma|\le12t^{-1/2}\)。
[PlaneParts](../../lean/SlabHeat3D/PlaneParts.lean) 先沿 \(Z\) 再沿 \(X\) 分部，边界值为零。各次换序均有可积性证明，最后积分为
\[
 \int_{[-1,1]^2} P_\sigma(X)P_\tau(Z)
 \int_{\mathbb R}e^{-\mathrm{i}t f(u,s)}\,\partial_X\partial_Z b(u,s,X,Z)\,ds\,dX\,dZ.
\]
[RidgeSlices](../../lean/SlabHeat3D/RidgeSlices.lean) 用混合导数和其 \(s\) 导数的全局上界，给内积分统一的 \(A_0t^{-1/6}\) 界。\(t\ge1\) 使用二至六阶中的一个固定阶，短时间直接按区间长度估计。[SquareBoxBound](../../lean/SlabHeat3D/SquareBoxBound.lean) 和 [ridge_decay](../../lean/SlabHeat3D/StationaryDecay.lean) 给出 \(4\cdot12^2 A_0t^{-7/6}\)。

## 接回式 (35)

[物理命题检查](../../lean/PhysicalStatementChecks.lean) 展开原频率、速度、指数符号和量词，另检验两个零余弦且发生抵消的中心，以及盒面交点 \((\pi,0,0)\)。后者是在整个提升邻域上的积分。把它直接截到原盒一侧会改变振幅正则性。

[后续的原开板证明](SLAB_DISPERSION.md)沿非零方向分部两次，得到非驻点界。整数频率的周期性和光滑过渡函数已经拼回各面。有限覆盖和归一化也已完成，并已代入实际反射振幅和原开板式 (26)。非线性输运至⑥.6及⑥.7累计漂移仍开放。
