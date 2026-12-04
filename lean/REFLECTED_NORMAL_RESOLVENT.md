# 原位置读数的 Laplace 预解式与两端反射

对应[第四轮式 (29)、(30) 及中央 Wronskian](../ROUND4_REFLECTED_PROPAGATION.md)。这里的时间演化是从原开板构造的 Hartree 谐演化。它出现在微观证明的四阶返回中。下列等式本身未证明谐返回可以跨尺寸替代完整的非线性 Gibbs 演化。

## 从轨迹得到右半平面的逆

取钉扎 \(\nu>0\)、弹簧 \(g\ge0\)、\(\varepsilon\ge0\)、任意非负剖面，记真实自由端刚度为 \(K\)，两个面的动量摩擦为对角阵 \(\Gamma\)。取第 \(i\) 个初值 \(q(0)=K^{-1}e_i,p(0)=0\)，保留原方程 \(q'=p,\ p'=-Kq-\Gamma p\)。令 \(W(z)=K+z\Gamma+z^2I\)。对任意复 \(z\) 和有限实数 \(S\)，[端点公式](SlabHeat3D/WaveLaplaceBalance.lean)是
\[
 W(z)\int_0^S e^{-zt}q(t)\,dt
 =(zI+\Gamma)K^{-1}e_i-e^{-zS}[p(S)+(zI+\Gamma)q(S)].
\]
证明逐坐标求导，\(K\) 与 \(\Gamma\) 保持原次序。[绝对可积性](SlabHeat3D/LaplaceDampedTrace.lean)来自实际机械能界与 \(e^{-t\Re z}\)。对 \(\Re z>0\) 末端项趋于零。把所有列的 Laplace 积分排成 \(Q(z)\)，可直接核对 \(W(z)(K^{-1}-zQ(z))=I\)。[由此构造的右逆](SlabHeat3D/WaveGreenResolvent.lean)在有限维空间就是逆。于是
\[
 Q(z)=\frac{K^{-1}-W(z)^{-1}}{z},\qquad \Re z>0.
\]
[原板位置协方差和截短板位置协方差](SlabHeat3D/NativeLaplaceResolvent.lean)各自使用本板的逆刚度初值，均满足这个等式。

## 单个横模与两个自由端

[横向 Fourier 投影](SlabHeat3D/NormalModeStiffness.lean)取面上计数测度。模 \(k\) 的横向符号为 \(\lambda_k=4-2\cos(2\pi k_y/M)-2\cos(2\pi k_z/M)\)。每层对角势可变。法向算子 \(N_k\) 保留全部相邻层弹簧。把源放在横向原点，就得到该投影的右逆；由此可把[静态逆和频率预解式](SlabHeat3D/NormalModePencil.lean)都严格压到法向链。来自任意真实格点 \(i\) 的模读数含有[精确初始相位](SlabHeat3D/ModeLaplaceReadout.lean) \(\chi_k(i_\perp)\)。

以下取第四轮规定的单位弹簧。令 \(v_l\) 为截短后的自洽方差，\(a_l=2+\nu^2+3\varepsilon v_l+\lambda_k+z^2\)、\(b=1-z\)。[原法向方程](SlabHeat3D/DampedNormalBoundary.lean)为
\[
 a_l G_{lj}-G_{l-1,j}-G_{l+1,j}=\mathbf1_{l=j},\qquad
 G_{-1,j}=bG_{0j},\quad G_{n+1,j}=bG_{nj}.
\]
两面落在同一层时，两项摩擦均在方程里。无除法的左解取 \(u_{-1}=b,u_0=1,u_{l+1}=a_lu_l-u_{l-1}\)。Lean 的自然数索引统一比这些物理层标大一。

[递推及单位源跳跃](SlabHeat3D/ReflectedTransfer.lean)利用截短剖面真实的镜面对称性。令 \(D=u_{n+1}-bu_n\)。对任意两层，矩阵元为
\[
 G_{ij}(z)=u_{\min(i,j)}u_{n-\max(i,j)}/D .
\]
[分母非零的证明](SlabHeat3D/ReflectedGreenKernel.lean)先将未除以 \(D\) 的乘积矩阵代入方程，得到 \(D I\)；其两端角元恒等于一，因此法向预解式可逆时 \(D\ne0\)。[静态与动态两次代入](SlabHeat3D/CutoffReflectedResolvent.lean)分别给出 \(G(0)=N_k^{-1}\) 和 \(G(z)=(N_k+z\Gamma+z^2I)^{-1}\)。由[横模反演](SlabHeat3D/ReflectedSlabReadout.lean)，截短三维板的原位置读数满足
\[
 M^2\widehat H^R_{ji}(z)=\sum_{k}\chi_k(i_\perp-j_\perp)
                  \frac{G_{j_1i_1}(0)-G_{j_1i_1}(z)}{z}.
\]
这一式包含零模、相同源点和观测点、两个端面以及任意正整数横向周期。

## 中央无势区与反射系数

取 \(R=\lfloor n/5\rfloor\) 和同尺寸周期固定点 \(c\)。\(d=\nu^2+3\varepsilon c+\lambda_k\)。在 \(\Re z>0\)，[体内特征根](SlabHeat3D/NormalCharacteristicRoot.lean) \(\rho+\rho^{-1}=2+d+z^2\) 有唯一满足 \(0<|\rho|<1\) 的解。两根乘积为一。若有根落在单位圆，特征方程的虚部迫使 \(z\) 为正实数，这与右侧实部大于二矛盾。

用左端真实质量修正 \(V_r=3\varepsilon(v_r^{\rm open}-c)\) 计算两个系数
\[
 A=1-b\rho+\sum_{r=0}^R V_ru_r\rho^{r+1},\qquad
 B_*=b\rho-\rho^2-\sum_{r=0}^R V_ru_r\rho^{1-r}.
\]
[有限和与两波解](SlabHeat3D/ReflectedAmplitudes.lean)直接从原递推得到。势为零的区间内两个系数均保持常数。[中央边的 Wronskian](SlabHeat3D/CentralWronskian.lean)和[真实截短剖面](SlabHeat3D/CutoffScatteringAmplitudes.lean)给出，对于所有 \(n\ge1\)，
\[
 D=\frac{A^2\rho^{-n}-B_*^2\rho^n}{\rho(1-\rho^2)}.
\]
右半平面内这一式的分子与分母均非零。\(n=0\) 时仍可使用上一节的无除法递推和完整读数。

## 下一关

式 (26) 需要在 \(0\le t\le Bn\) 上一致地控制逐格点读数。下一步须用[实际质量的指数衰减](HARTREE_BOUNDARY_LAYER.md)估计左解与向左延拓的两支解，证明单面分母的尺寸一致下界，并控制往返级数在反演线的余项。目前只有逐点非零的结论。跨割线的延拓、带边的一致估计以及三维振荡积分 (35) 仍开放，尚不能由本页推出 (26) 或真实 Gibbs 碰撞极限。

### 下一步可直接核对的量（以下为纸面计算）

无需先避开 \(\rho=\pm1\) 来估计有限和。令 \(w_j=\rho^j u_j\)，\(S_m=\sum_{h=0}^{m-1}\rho^{2h}\)。对左端势的实际递推，预期的无除法变参数式为
\[
 w_j=1+(\rho^2-b\rho)S_j+
        \rho\sum_{r<j}V_r w_r S_{j-r}.
\]
其中 \(S_0=0\)。该式的 \(j=1\) 项保留了端点的 \(V_0\)。对 \(|\rho|\le1\)，有 \(|S_m|\le m\)。色散关系同时给出 \(z^2\rho=(1-\rho)^2-d\rho\)，故 \(|b\rho|\le1+\sqrt{4+d}\)。在原剖面的左层，上一轮的质量估计给出
\[
 \sum_{r=0}^R(1+r)|V_r|\le C\varepsilon/(1-e^{-\alpha})^2.
\]
这三项可用来控制 \(|w_j|/(1+j)\) 的离散 Gronwall 递推，并估计 \(|A-(1-b\rho)|\)。单面自由分母 \(|1-b\rho|\) 自身的一致下界仍须证明；上述量的上界不能代替它。此段未计入本轮 Lean 结论。
