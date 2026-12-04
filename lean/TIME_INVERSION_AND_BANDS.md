# 从右竖线恢复三维板的位置协方差

[第四轮第 3–5 节](../ROUND4_REFLECTED_PROPAGATION.md)从式 (29) 推到式 (34)。当前 Lean 证明已经把有限反射近似接回原 Hartree 时间读数，并确定了零点小圆和两岸边界值。把整条积分路径移到左侧的等式仍待证明。

## 已恢复的时间函数

固定钉扎强度 \(\nu>0\) 和时间窗系数 \(B\ge0\)，取单位弹簧、原两端摩擦和半径 \(R=\lfloor n/5\rfloor\)。记 \(P\) 为带原格点相位、除以 \(M^2\) 的全部横模之和，\(G^{[J]}\) 为[保留前 \(J\) 个往返项的格林矩阵](UNIFORM_MIRROR_SCATTERING.md)。定义
\[
 T_J(t)=P[G^{[J]}(0)]-
 \frac1{2\pi}\int_{\mathbb R}
 e^{(\eta+iy)t}\frac{P[G^{[J]}(\eta+iy)]}{\eta+iy}\,dy .
\]
[原板重建定理](SlabHeat3D/HartreeTimeReconstruction.lean)给出 \(\eta,E,c,D>0\) 及整数 \(J,N\)。对 \(n\ge N\)、任意正横周期、\(0\le\varepsilon\le E\)、任意两格点和 \(0\le t\le Bn\)，有
\[
 \left|[E^{qq}(t)H_*^{-1}]_{ji}-T_J(t)\right|\le D e^{-cn}.
\]
左边的第一项使用未截短、自洽的开板 Hartree 刚度。这个结论没有将原非线性 Gibbs 演化等同于 Hartree 传播。

## 反演的依据

1. 对实际有限板的任一位置列 \(q\)，在正半轴取 \(e^{-xt}(q(t)-q(0))\)，在负半轴和原点延拓为零。减去初值使它在零点连续。[因果 Fourier 变换](SlabHeat3D/CausalFourierLaplace.lean)使用 \(y=2\pi\xi\)，换元后保留 \(1/(2\pi)\)。
2. 令 \(f=q-q(0)\)。[两次分部积分](SlabHeat3D/BoundedLaplaceDerivatives.lean)保留初速度，得到 \(z^2\widehat f(z)=\widehat{q''}(z)+q'(0)\)。[有限板运动方程](SlabHeat3D/WaveCausalInversion.lean)和能量界保证正半轴的位置、速度、加速度有界。固定 \(x>0\) 后，\(\widehat f(x+iy)\) 绝对可积。此处允许常数依赖矩阵。
3. [真实端面阻尼下的反演](SlabHeat3D/NativeTimeResolvent.lean)把变换识别为 \(-G(z)/z\)。[静态和动态矩阵分别还原到格点](SlabHeat3D/PhysicalPencilSynthesis.lean)，保持源点、接收点的次序。此处的精确反演适用于每块有限板、任意右竖线和 \(t=0\)。
4. [时间域截断](SlabHeat3D/RightLineTruncation.lean)使用上轮独立于尺寸的积分误差。若静态误差至多为 \(K e^{-n}\)，动态误差的绝对积分至多为 \(\pi K e^{-n}\)，则截短板的总误差至多为 \(3K e^{-n}/2\)。截断后的加权被积函数亦绝对可积。再用 (28) 控制恢复开板质量的代价，\((1+t)e^{-\alpha\lfloor n/5\rfloor}\) 在窗口内至多为常数乘 \(e^{-\alpha n/10}\)。

## 零频与谱带

[根的复导数](SlabHeat3D/BulkSlitRoot.lean)在两条闭谱带之外成立。对固定的正背景质量 \(d\)，割线为 \(z=iy\)、\(d\le y^2\le d+4\)。由根方程得到
\[
 \rho'(z)=-2z\rho^2/(1-\rho^2).
\]
[有限反射项](SlabHeat3D/FiniteMirrorHolomorphy.lean)在单面分母有下界的条带中、各自割线之外复可微。该论证不移动含完整腔模分母 \((1-Q)^{-1}\) 的预解式。

[零频小圆公式](SlabHeat3D/StaticMirrorCircle.lean)与时间重建使用同一个 \(J\) 和同一个耦合范围。对充分小的任意正半径，逆时针小圆积分满足
\[
 \frac1{2\pi i}\oint \frac{-e^{zt}P[G^{[J]}(z)]}{z}\,dz
 =-P[G^{[J]}(0)].
\]
它精确抵消 \(T_J\) 的静态加项，即使该项恰好为零也适用。

[两岸定向](SlabHeat3D/BulkBandRims.lean)来自色散关系的虚部。若 \(z=x+iv\)、\(y^2=d+2-2\cos\theta\)、\(0<\theta<\pi\)，在 \(xv\ge0\) 一侧有
\[
 |\rho-e^{-i\theta}|\sin\theta\le |z^2+y^2|.
\]
另一侧对应 \(e^{i\theta}\)。所以上割线从右边取负角，从左边取正角，下割线交换。到达双根 \(\tau=\pm1\) 时改用 \(|\rho-\tau|^2\le|z^2+y^2|\)。[整项的两岸极限](SlabHeat3D/PhysicalBandLimits.lean)由此确定。固定尺寸和阶数后，未拆开的分子含 \(1-\rho^2\)，故整项在带边趋零。拆分成传播相位后各项的尺寸一致导数界仍需另证。

## 怎样接到式 (26)

下一步要在同一组轮廓和参数上接合上述结论。当前时间重建给出一条右竖线，复可微性另给出一个窄条带。两个存在量词本身没有证明这条线落在该条带内。可在单面估计后固定任意更窄的正横坐标，将它传入根间隙和往返截断的证明，统一反演与移线参数。随后还要控制无穷远的水平边，证明左线项的时间衰减，完成割线跳跃积分和式 (34) 的归一化。最终仍须支付振幅导数、有限横截面周期化与 (35) 的三维色散估计。

本轮复用了[原有程序](../check_reflected_propagation.py)的[第四轮数值记录](../round4_reflection_check.json)，没有重复运行。该记录在 \(n=M=20\) 的截短线性板上比较两模、三个时刻和六对法向位置。细网格最大绝对差约为 \(1.26\times10^{-7}\)。该数值仅核对有限板移线公式的约定。新增 Lean 算例另用 \(1-e^{-t}\) 的显式变换检验反演系数、符号和零时刻，并核对上带中点与双根。
