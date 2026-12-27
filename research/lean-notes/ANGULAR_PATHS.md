# 式 (34) 的四条传播路径和一致复邻域

[第四轮第 5 节](../rounds/ROUND4_REFLECTED_PROPAGATION.md)要把所有长距离振荡移到指数里。[整圆公式](SLIT_TO_CIRCLE.md)只显式提出了格点间距和整板往返。这一步从两根传递列中再各提出一个相位，并在真实的两个端层上同时控制剩下的系数。

## 直接用于原读数的命题

[weighted_angular_paths](../../lean/SlabHeat3D/AngularPathReading.lean) 固定钉扎强度 \(\nu>0\) 和穿越窗 \(B\ge0\)，先选正数 \(E,C,r,H\) 和整数 \(J>0,N\)。在 \(n\ge N\)、任意 \(M>0\)、\(0\le\epsilon\le E\)、\(0\le t\le Bn\) 时，对每对原格点都有
\[
 (1+t)^{7/6}|P_{ij}(t)-S_{ij}(t)|\le C.
\]
\(P\) 是未截短 Hartree 板的实际位置读数。\(S\) 保留原横向相位和 \(M^{-2}\) 合成。每个横模在 \([-\pi,\pi]\) 上用 \(d\theta/(2\pi)\) 积分，求和遍历两种时间符号、\(0\le p<J\) 以及两个独立的反射选择 \(a,c\in\{0,1\}\)。若两法向位置排序后为 \(l\le h\)，每项为
\[
 e^{i(\ell\theta+\sigma t\omega)}
 F_{p,a,c}(\theta,x,y),\qquad
 \ell=h-l+2np+2al+2c(n-h).
\]
\(x,y\) 取横向网格角。长度重合时全部项照加。\(F\) 已包含 \(1/(2\omega^2)\)。记 \(m=\nu^2+3\epsilon c_{\rm per}\) 为完整背景质量平方，因而
\(\omega^2=m+6-2(\cos\theta+\cos x+\cos y)\)。
论文式 (35) 在单位钉扎下使用的质量偏移是这里的 \(m-1\)。

同一定理在**所有实角** \(k=(\theta,x,y)\) 上给出
\[
 \left|\left.\frac{d^d}{dz^d}F_{p,a,c}(k+zv)\right|_{z=0}\right|
 \le \frac{d!}{r^d}\,
 \frac{(2H)^2}{(r/2)^2}\left(\frac{H}{r/2}\right)^{2p}\frac1{2r},
 \qquad v\in\mathbb C^3,\quad\|v\|_\infty\le1.
\]
右侧对每个固定 \(J,d\) 一致。没有把它外推到无限次反射。三个角各自以 \(2\pi\) 为周期。Lean 的导数是复直线上的 `iteratedDeriv`。[后续常振幅归约](SCALAR_DISPERSION.md)直接使用三个角上的复邻域，避免了混合实偏导范数的换算。

## 同半板时如何避免板厚进入振幅

1. [两支波](../../lean/SlabHeat3D/TwoWaveContinuation.lean)在列深度 \(j\) 取 \(s=\min(j,\lfloor n/5\rfloor+1)\)。对 \(q=e^{i\theta}\) 和 \(q^{-1}\) 各自从 \((g,e)=(1,0)\) 开始。经过第 \(k\) 层时令 \(e'=q^2e+qV_k g\)，\(g'=g+e'\)。这里 \(V\) 是原截短质量与周期背景的差。自由段上初始常数解精确保留。进入远端层后仍用真实势继续递推。
2. [四项恒等式](../../lean/SlabHeat3D/FourPaths.lean)将 \((1-q^2)q^j u_{j+1}\) 写成 \(A_s g(q)+q^{2j}B_s g(q^{-1})\)。两个列长分别为 \(l,n-h\)。展开乘积，再乘 \(A^{-2}(B_*/A)^{2p}\)，得到上面的四个长度。证明只要求 \(q\ne0\)，双根处没有除以 \(1-q^2\)。[整圆代回](../../lean/SlabHeat3D/PathAngles.lean)保留了双根、对角、两端和同半板。
3. [远层估计](../../lean/SlabHeat3D/WaveTailBound.lean)对还剩 \(d\) 层的状态控制 \(|g|+dQ^{2d}|e|\)。每次势扰动付出的权重至多为 \((1+d)Q^{2d+2}\)。[实际端层求和](../../lean/SlabHeat3D/LayerAnnulusBudget.lean)取 \(Q=e^{\alpha/4}>1\)，其中 \(\alpha\) 来自已证 Hartree 局域化。近端用离左端的距离，远端用剩余列长，后者不超过离右端的距离。两个和都至多为常数乘 \(\epsilon\)。
4. [近端估计](../../lean/SlabHeat3D/AnnularFront.lean)用模较小的根控制未缩放的传递列，再用同一加权和支付两种反射和里的幂。因此在 \(|q|,|q^{-1}|\le Q\)、浴系数 \(b\) 有界时，两个端面振幅与自由值之差都为一致的 \(O(\epsilon)\)。[路径界](../../lean/SlabHeat3D/AnnularPaths.lean)在自由分母离零的区域控制实际分母和四个振幅。

## 共同半径及物理取样

[角变量](../../lean/SlabHeat3D/AngularSymbol.lean)用三个单位复数参数化整座环面。实角上 \(\omega^2>0\)，\(|1-i\sigma\omega|>1\)，故 \(1-(1-i\sigma\omega)q\ne0\)。[紧性论证](../../lean/SlabHeat3D/AngularTube.lean)同时对两种符号、整个环面和 \(m\in[\nu^2,2\nu^2]\) 取一个正半径。复扰动后平方根仍在同一解析支，两个根留在圆环内，自由分母和质量平方的模均有正下界。此后才缩小耦合区间控制实际分母。

[传递列的全纯性](../../lean/SlabHeat3D/PathHolomorphy.lean)、[物理质量范围和网格取样](../../lean/SlabHeat3D/PhysicalPathSymbol.lean)与[柯西估计](../../lean/SlabHeat3D/UniformPathDerivatives.lean)给出上述导数界。最后用逐项取样恒等式回到同一个有限横模和。延拓时固定该块板的自洽质量和端层势，改变的是三个角。没有把网格差分当作角导数。

## 尚缺的步骤

[横向周期化](TRANSVERSE_IMAGES.md)已把有限横模和化为固定有限个近像，并证明远像尾项随横周期指数下降。法向长度不参与横向移线。近像已归到单符号常振幅核，还需要有界速度下对实际背景质量一致的三维色散。上面的带权界只控制读数与主项之差，未证明 (26) 中主项本身按同一速率衰减。原非线性输运和⑥.7累计漂移均保持开放。
