# 从右竖线恢复三维板的位置协方差

[第四轮第 3–5 节](../rounds/ROUND4_REFLECTED_PROPAGATION.md)从式 (29) 推到式 (34)。当前 Lean 证明已经把有限反射近似接回原 Hartree 时间读数，并确定了零点小圆和两岸边界值。后续的[割线移线和整圆积分](SLIT_TO_CIRCLE.md)已经使用同一组参数完成。

## 已恢复的时间函数

固定钉扎强度 \(\nu>0\) 和时间窗系数 \(B\ge0\)，取单位弹簧、原两端摩擦和半径 \(R=\lfloor n/5\rfloor\)。记 \(P\) 为带原格点相位、除以 \(M^2\) 的全部横模之和，\(G^{[J]}\) 为[保留前 \(J\) 个往返项的格林矩阵](UNIFORM_MIRROR_SCATTERING.md)。定义
\[
 T_J(t)=P[G^{[J]}(0)]-
 \frac1{2\pi}\int_{\mathbb R}
 e^{(\eta+iy)t}\frac{P[G^{[J]}(\eta+iy)]}{\eta+iy}\,dy .
\]
[原板重建定理](../../lean/SlabHeat3D/HartreeTimeReconstruction.lean)给出 \(\eta,E,c,D>0\) 及整数 \(J,N\)。对 \(n\ge N\)、任意正横周期、\(0\le\varepsilon\le E\)、任意两格点和 \(0\le t\le Bn\)，有
\[
 \left|[E^{qq}(t)H_*^{-1}]_{ji}-T_J(t)\right|\le D e^{-cn}.
\]
左边的第一项使用未截短、自洽的开板 Hartree 刚度。这个结论没有将原非线性 Gibbs 演化等同于 Hartree 传播。

## 反演的依据

1. 对实际有限板的任一位置列 \(q\)，在正半轴取 \(e^{-xt}(q(t)-q(0))\)，在负半轴和原点延拓为零。减去初值使它在零点连续。[因果 Fourier 变换](../../lean/SlabHeat3D/CausalFourierLaplace.lean)使用 \(y=2\pi\xi\)，换元后保留 \(1/(2\pi)\)。
2. 令 \(f=q-q(0)\)。[两次分部积分](../../lean/SlabHeat3D/BoundedLaplaceDerivatives.lean)保留初速度，得到 \(z^2\widehat f(z)=\widehat{q''}(z)+q'(0)\)。[有限板运动方程](../../lean/SlabHeat3D/WaveCausalInversion.lean)和能量界保证正半轴的位置、速度、加速度有界。固定 \(x>0\) 后，\(\widehat f(x+iy)\) 绝对可积。此处允许常数依赖矩阵。
3. [真实端面阻尼下的反演](../../lean/SlabHeat3D/NativeTimeResolvent.lean)把变换识别为 \(-G(z)/z\)。[静态和动态矩阵分别还原到格点](../../lean/SlabHeat3D/PhysicalPencilSynthesis.lean)，保持源点、接收点的次序。此处的精确反演适用于每块有限板、任意右竖线和 \(t=0\)。
4. [时间域截断](../../lean/SlabHeat3D/RightLineTruncation.lean)使用上轮独立于尺寸的积分误差。若静态误差至多为 \(K e^{-n}\)，动态误差的绝对积分至多为 \(\pi K e^{-n}\)，则截短板的总误差至多为 \(3K e^{-n}/2\)。截断后的加权被积函数亦绝对可积。再用 (28) 控制恢复开板质量的代价，\((1+t)e^{-\alpha\lfloor n/5\rfloor}\) 在窗口内至多为常数乘 \(e^{-\alpha n/10}\)。

## 零频与谱带

[根的复导数](../../lean/SlabHeat3D/BulkSlitRoot.lean)在两条闭谱带之外成立。对固定的正背景质量 \(d\)，割线为 \(z=iy\)、\(d\le y^2\le d+4\)。由根方程得到
\[
 \rho'(z)=-2z\rho^2/(1-\rho^2).
\]
[有限反射项](../../lean/SlabHeat3D/FiniteMirrorHolomorphy.lean)在单面分母有下界的条带中、各自割线之外复可微。该论证不移动含完整腔模分母 \((1-Q)^{-1}\) 的预解式。

[零频小圆公式](../../lean/SlabHeat3D/StaticMirrorCircle.lean)与时间重建使用同一个 \(J\) 和同一个耦合范围。对充分小的任意正半径，逆时针小圆积分满足
\[
 \frac1{2\pi i}\oint \frac{-e^{zt}P[G^{[J]}(z)]}{z}\,dz
 =-P[G^{[J]}(0)].
\]
它精确抵消 \(T_J\) 的静态加项，即使该项恰好为零也适用。

[两岸定向](../../lean/SlabHeat3D/BulkBandRims.lean)来自色散关系的虚部。若 \(z=x+iv\)、\(y^2=d+2-2\cos\theta\)、\(0<\theta<\pi\)，在 \(xv\ge0\) 一侧有
\[
 |\rho-e^{-i\theta}|\sin\theta\le |z^2+y^2|.
\]
另一侧对应 \(e^{i\theta}\)。所以上割线从右边取负角，从左边取正角，下割线交换。到达双根 \(\tau=\pm1\) 时改用 \(|\rho-\tau|^2\le|z^2+y^2|\)。[整项的两岸极限](../../lean/SlabHeat3D/PhysicalBandLimits.lean)由此确定。固定尺寸和阶数后，未拆开的分子含 \(1-\rho^2\)，故整项在带边趋零。拆分成传播相位后各项的尺寸一致导数界仍需另证。

## 同一条带内的两条竖线

[共同选参定理](../../lean/SlabHeat3D/JointMirrorContour.lean)把反演、解析性、零频抵消和左线估计接在了同一组参数上。对固定 \(\nu,B\)，先由[单面下界](../../lean/SlabHeat3D/PhysicalContourBounds.lean)取得条带宽度。在其中任选充分小的正横坐标 \(\eta\)，才确定根间隙、允许的耦合范围、反射阶数和最小板厚。带后缀 `_on_narrow_lines` 的定理逐步保留这个选择，旧的存在性版本均为其推论。没有对 \(\eta\downarrow0\) 要求一致常数。

[两条线上的有限和估计](../../lean/SlabHeat3D/FiniteMirrorLine.lean)使用同一矩阵元在零阶和第 \(J\) 阶的余项。零阶有限和为空，两余项相减正好给出第 \(J\) 阶有限和。对充分厚的板，往返因子模至多为 \(1/2\)，所以两项都受同一频率权重控制。作归一化横向合成后，对所有 \(J\) 有
\[
 |P[G^{[J]}(z)]|\le L(1+|z|)^{-2},\qquad |\Re z|=\eta.
\]
这里只在两条竖线上用到了完整逆。对 \(x=\pm\eta\)，记
\[
 I_x(t)=\frac1{2\pi}\int_{\mathbb R}
 e^{(x+iy)t}\frac{P[G^{[J]}(x+iy)]}{x+iy}\,dy .
\]
因为 \(|x+iy|\ge\eta\)，被积函数的模至多为 \(Le^{xt}/(\eta(1+y^2))\)。两条线都绝对可积，且 \(|I_{-\eta}(t)|\le L e^{-\eta t}/(2\eta)\)。

记前述带负号的逆时针小圆积分为 \(C_r(t)\)。同一 \(\eta,E,J,N\) 下，存在 \(0<R<\eta\)，对 \(0<r\le R\) 及原穿越窗有
\[
 \left|[E^{qq}(t)H_*^{-1}]_{ji}-
 \bigl(I_{-\eta}(t)-I_\eta(t)-C_r(t)\bigr)\right|
 \le D e^{-cn}+K e^{-\eta t}.
\]
左侧的括号仍写成竖线和小圆。要将它识别为割线积分，还须对每个模执行移线。

## 水平边可以送到无穷远

[水平边定理](../../lean/SlabHeat3D/HorizontalMirrorEdges.lean)固定原板、横模、反射阶数、时间和任意有限条带。对任意 \(a,b\in[-\eta,\eta]\)，令 \(z=x+iy\)，则
\[
 \int_a^b -e^{zt}G^{[J]}_k(z)\,\frac{dx}{z}
 \longrightarrow 0\qquad (|y|\longrightarrow\infty).
\]
对同一板和模，这个极限对区间端点一致。证明同时给出充分高处的连续性与区间可积性。两条边都可以使用共同选参定理中的条带宽度。

设 \(u\) 为含端面条件的左传递解，\(w_j=\rho^j u_{j+1}\)。由频率加权根界，\(\rho\) 和 \((1-z)\rho\) 均趋零，故 \(w_0=1\)、\(w_1\to1\)。其余各步的递推为
\[
 w_{j+1}=(1+\rho^2+\rho V_j)w_j-\rho^2 w_{j-1}.
\]
固定板后每个 \(w_j\) 都趋于 1。取 \(s=\lfloor n/5\rfloor\)，单个端面的两个反射系数满足
\[
 A=w_{s+1}-\rho^2w_s\to1,\qquad
 \rho^{2s}B=w_s-w_{s+1}\to0 .
\]
因此往返项 \(Q=(\rho^{2s}B/A)^2\rho^{2n-4s}\to0\)。分子仍带一个 \(\rho\)，所以完整的有限反射核趋零。这个顺序允许未缩放的 \(B\) 增长。最后在水平线段上使用 \(|e^{zt}|\le e^{\eta t}\) 和长度上界 \(2\eta\)。[原方向核对](../../lean/PhysicalStatementChecks.lean)分别取上边从右向左和下边从左向右。

这里的高度可以依赖板尺寸。每块板只有有限多个模，先逐模完成移线即可。该极限没有给出随尺寸一致的带内导数估计。

## 怎样接到式 (26)

取 \(a=\min(\eta,c/(1+B))>0\)。在 \(0\le t\le Bn\) 内，共同选参定理中的误差上界至多为 \((D+K)e^{-at}\)。由 \(1+t\le(1+2/a)e^{at/2}\)，这两项乘以 (26) 的权重 \((1+t)^{7/6}\) 仍有与尺寸无关的上界。[物理命题核对](../../lean/PhysicalStatementChecks.lean)直接对原格点误差检验了这个结论。主项 \(I_{-\eta}-I_\eta-C_r\) 的同权估计仍然开放。

[整圆重建](SLIT_TO_CIRCLE.md)已经将该主项精确化为式 (34) 的有限往返和。移线时先减去共同极点，再分别把两个半矩形延拓到割线。后续还要分离传递列内的长度，证明振幅导数界、有限横截面周期化与 (35) 的三维色散估计。

核对反演约定时复用了[原有程序](../scripts/check_reflected_propagation.py)的[第四轮数值记录](../scripts/round4_reflection_check.json)，没有重复运行。该记录在 \(n=M=20\) 的截短线性板上比较两模、三个时刻和六对法向位置。细网格最大绝对差约为 \(1.26\times10^{-7}\)。该数值仅核对有限板移线公式的约定。新增 Lean 算例另用 \(1-e^{-t}\) 的显式变换检验反演系数、符号和零时刻，并核对上带中点与双根。
