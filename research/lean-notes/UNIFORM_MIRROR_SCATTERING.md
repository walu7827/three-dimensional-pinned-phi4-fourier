# 截短三维板的单面分母与有限次反射

对应[第四轮第 3–4 节](../rounds/ROUND4_REFLECTED_PROPAGATION.md)。固定钉扎强度 \(\nu>0\)，单位弹簧，保留原板双端摩擦。半径固定为 \(R=\lfloor n/5\rfloor\)。质量修正使用同尺寸开板及周期 Hartree 固定点。允许任意正横周期，包括单横模的退化情形。

## 单面估计的适用范围

[单面散射定理](../../lean/SlabHeat3D/PhysicalFaceBounds.lean)给出了在板尺寸、横模及频率之前选择的 \(\eta,E,\delta,C>0\)。若 \(0\le \varepsilon\le E\)，在 \(|\Re z|\le\eta\) 内，对所有满足 \(0<|\rho|\le1\)、\(\rho+\rho^{-1}=2+d+z^2\) 的根，均有
\[
 \delta\le|A|\le C,\qquad |A-(1-(1-z)\rho)|\le C\varepsilon,
 \qquad |\rho^{2R}B_*|\le C .
\]
这包括带内两岸和双根。自由端的关键代数式为
\[
 z^3+dz-d=(1-(1-z)\rho)\big[1+(1-z)\rho-(1-z)(2+d+z^2)\big] .
\]
在紧频区，窄条带内左侧的实部与零分离，因为 \(d\ge\nu^2\)。在高频区，色散式给出 \(|z|^2|\rho|\le4+d\)。由此得到[自由分母下界](../../lean/SlabHeat3D/FreeBoundaryStrip.lean)。由 (28) 得到[左层实际质量的一阶加权和](../../lean/SlabHeat3D/BoundaryMassMoment.lean)为 \(O(\varepsilon)\)。写 \(w_j=\rho^j u_j\)，利用 \(w_{j+1}=\rho^2w_j+A_{j+1}\) 与 (30) 对 \(|w_j|/(1+j)\) 归纳，得到带边同样有效的扰动界。

## 从往返因子到格点误差

写 \(Q=(B_*/A)^2\rho^{2n}\)。在两条线 \(\Re z=\pm\eta\) 和零点，根满足 \(|\rho|\le q<1\)，且 \(|Q|\le C q^{2n-4R}\)。[整板递推界](../../lean/SlabHeat3D/PhysicalContourBounds.lean)同时使用了两端真实势的总质量，给出所有 \(0\le j\le n\) 上的 \(|w_j|\le U\)。

对法向位置 \(i,j\)，令 \(l=\min(i,j), r=\max(i,j)\)。[受阻尼的法向格林矩阵](../../lean/SlabHeat3D/MirrorRoundTripKernel.lean)满足
\[
 (W(z)^{-1})_{ij}=F_{ij}(1-Q)^{-1},\qquad
 F_{ij}=\rho(1-\rho^2)\,\rho^{r-l} w_l w_{n-r}/A^2 .
\]
在这个等式中，左解走到另一端时保留第二端的真实质量。整板余子式恒等式和 Wronskian 给出可逆性，只需 \(n>0\)、\(A(1-Q)\ne0\) 和非零色散根。证明没有把整板逆矩阵移过慢阻尼极点。

取 \(G^{[J]}_{ij}=F_{ij}\sum_{p=0}^{J-1}Q^p\)。对于充分大的板，三处频率集合上[矩阵元余项](../../lean/SlabHeat3D/RoundTripGreenError.lean)满足
\[
 (1+|z|)^2 |(W(z)^{-1})_{ij}-G^{[J]}_{ij}|\le L(Cq^{2n-4R})^J .
\]
每个固定 \(B\ge0\) 可先选 \(J>0\)，使 \(J(-\log q)\ge\eta B+1\)。因为 \(2n-4R\ge n\)，这个选择抵消了整个 \(0\le t\le Bn\) 时窗的增长。记某横模的差为 \(e_k(z)\)，按原相位和 \(M^{-2}\) 恢复两格点的操作为 \(P\)。[格点截断](../../lean/SlabHeat3D/SlabContourTruncation.lean)与[绝对可积性定理](../../lean/SlabHeat3D/SiteContourIntegral.lean)共同给出
\[
 |P[e_k(0)]|\le K e^{-n},\qquad
 \int_{\mathbb R}|P[e^{zt}e_k(z)/z]|\,dy\le\pi K e^{-n},
 \quad z=\pm\eta+iy .
\]
这是通常的 Lebesgue 绝对积分。沿任一条竖线，从两个色散根的方程相减，得到 \(|u-v|(1-|v|)\le |w^2-z^2|\)。固定基点的根满足 \(|v|<1\)，由此证明[所选根的连续性](../../lean/SlabHeat3D/ContourRootRegularity.lean)。有限递推和矩阵的余子式公式给出实际被积函数的可测性，再以 \(K e^{-n}(1+y^2)^{-1}\) 为可积控制函数。静态残差不除以零。常数允许依赖固定钉扎及时间窗，不依赖尺寸、横模或格点。

## 代回原问题

[右竖线反演和谱带边界值](TIME_INVERSION_AND_BANDS.md)已将上述误差代回式 (29) 的原时间函数，并证明同阶零频小圆抵消静态项。后续移线只作用于有限反射项，因而无需假设两线之间没有完整腔模极点。[共同选参](../../lean/SlabHeat3D/JointMirrorContour.lean)保留了条带内任意充分窄的竖线，受控的左线项随时间指数下降。[移线及跳跃积分](SLIT_TO_CIRCLE.md)已经形式化。仍须分离剩余相位，证明带内振幅导数界、有限横截面周期化与三维色散估计 (35)。真实 Gibbs 有效碰撞极限仍开放。


## 独立核对

在仓库的 `lean/` 中使用锁定的工具链，可以重做聚合构建、格点算例、端面读数核对与公理查询。

```sh
lake -Kjobs=2 build
lake env lean PhysicalStatementChecks.lean
lake env lean FaceTemperatureChecks.lean
lake env lean Audit.lean
```

公共接口为 `SlabHeat3D.physical_site_absolute_contour_integral`。本轮内核重放逐模块执行，例如 `lake env leanchecker --verbose SlabHeat3D.SiteContourIntegral`。单次传入多个模块时工具会并行重放，在这台机器上内存占用明显更高。四个新增算例直接检查带边双根、两层静态板的往返系数与首个非对角反射项，以及横向常数模的面积归一化。

[独立分数算术核对](../scripts/check_mirror_entries.py)从开链逐边组装物理矩阵，以消元求逆。取四种板长，覆盖零频及正负实部，遍历每对法向格点，保留零个、一个或三个往返项。390 个精确逆矩阵元和 1,170 个截断残差全部一致。这个检查只涉及无非线性修正的零横模；任意横模与小非零耦合由 Lean 定理覆盖。
