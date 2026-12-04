# 自由端质量的指数衰减与原位置协方差的截断误差

[第四轮式 (28) 及紧随其后的截断](../ROUND4_REFLECTED_PROPAGATION.md)已在原三维板的 Hartree 方程中形式化。法向有 \(n+1\) 层，两个横向周期同为 \(M>0\)。固定 \(\nu>0,g\ge0\) 和 \(3e<\nu^4\)，再取任意板尺寸和 \(0\le\varepsilon\le e\)。\(v_i\) 表示原板的自洽方差，\(c\) 表示同尺寸周期板的自洽方差。下列常数满足 \(C\ge0,\alpha>0\)，均可先于尺寸、格点、耦合和截断半径选定。原文以 \(v_j\) 表示的质量修正在这里是 \(3\varepsilon(v_i-c)\)。

## 两个边界条件的直接比较

[周期弹簧](SlabHeat3D/PeriodicHartreeGeometry.lean)只在原开板刚度上加回 \(gE^\top E\)，其中 \((Eq)_a=q_{0,a}-q_{n,a}\)。单层时该项为零，两层时保留两根法向弹簧。[最小值原理](SlabHeat3D/SlabGreenComparison.lean)给出两种逆矩阵逐项非负。[周期固定点](SlabHeat3D/TorusHartreeProfile.lean)在非负常数中唯一，由周期平移保证每个格点都满足同一逆刚度对角方程。

令 \(d_i=\min(i_1,n-i_1)\)、\(u_i=e^{-\alpha d_i}\)。只有两根法向邻键能改变 \(u\)。[带权 Green 行和界](SlabHeat3D/HartreeDepthBarrier.lean)给出
\[
 Gu\le u/\delta,\qquad \delta=\nu^2-2g(e^\alpha-1).
\]
取正 \(\alpha\) 使 \(\nu^2\delta>3e\)。令 \(x=K_v^{-1}e_i\)、\(y=P_c^{-1}e_i\)，分别是开板与周期板的 Green 列。[精确逆差](SlabHeat3D/TorusHartreeResolvent.lean)为
\[
 x_i-y_i=3\varepsilon\sum_j(c-v_j)x_jy_j
          +g\sum_a(x_{0,a}-x_{n,a})(y_{0,a}-y_{n,a}).
\]
每个 \(y_j\) 落在 \([0,\nu^{-2}]\)，两端的 \(u\) 均等于一。令 \(B=\max_i|v_i-c|/u_i\)，[带权比较](SlabHeat3D/HartreeBoundaryLocalization.lean)直接给出 \(B\le(3\varepsilon B+2g)/(\nu^2\delta)\)。吸收同一方程里的 \(B\)，得到[原板质量界](SlabHeat3D/HartreeUniformBoundary.lean)
\[
 |3\varepsilon(v_i-c)|\le \frac{6g}{\nu^2\delta-3e}\,\varepsilon e^{-\alpha d_i}.
\]
这一步无需假设未知的周期协方差极限，也没有把自由端换成周期端来传播。

## 初值与有摩擦传播同时截断

在 \(d_i\le R\) 保留原剖面，深处改用同一个 \(c\)，刚度记为 \(L\)，原刚度记为 \(K\)。两者都保留开板所有弹簧和原面摩擦。[镜面对称性](SlabHeat3D/HartreeMirror.lean)由法向反射下正向键的反号以及自洽解唯一性导出。截断也保持该对称性。令 \(D=C\varepsilon e^{-\alpha R}\)。[初值协方差](SlabHeat3D/HartreeCutoffCovariance.lean)满足欧氏算子估计 \(\|K^{-1}-L^{-1}\|\le D/\nu^4\)。

[真实机械能](SlabHeat3D/NativeHartreeEnergy.lean)控制从 \((K^{-1}e_i,0)\) 或 \((L^{-1}e_j,0)\) 出发的路径。位置的欧氏范数至多 \(\nu^{-2}\)，动量范数至多 \(\nu^{-1}\)。记这两条路径为 \((q_x,p_x),(q_y,p_y)\)。[正反向配对](SlabHeat3D/NativeWaveComparison.lean)
\[
 F(s)=q_x(s)^\top Lq_y(t-s)-p_x(s)^\top p_y(t-s)
\]
的导数恰为 \(p_y(t-s)^\top (K-L)q_x(s)\)。两端的同一摩擦算子在导数中抵消。应用均值不等式并保留 \(s=0\) 的初值误差，得到动态误差 \(Dt/\nu^3\) 和端点误差 \(D/\nu^4\)。同一配对还证明单一刚度的 \(qq\) 读数关于源点与观测点互易，因此比较的是同一对有序指标。

[截短传播主定理](SlabHeat3D/HartreeCutoffDynamics.lean)直接使用四阶返回中的原位置读数 \(H_{ji}(t)=(E^{qq}_K(t)K^{-1})_{ji}\) 和从截短系统自身初值出发的 \(H^R_{ji}(t)\)。任意 \(t\ge0\) 满足
\[
 |H_{ji}(t)-H^R_{ji}(t)|\le
 C\varepsilon e^{-\alpha R}(\nu^{-4}+t\nu^{-3}).
\]
特别地，取 \(R=\lfloor n/5\rfloor\) 和固定 \(B_0\ge0\)，存在尺寸无关的 \(A\)，使所有 \(0\le t\le B_0 n\) 上
\[
 (1+t)^2 |H_{ji}(t)-H^R_{ji}(t)|\le A\varepsilon.
\]
证明使用 \(n\le5\lfloor n/5\rfloor+4\)，同时覆盖 \(n<5\)。这个误差快于 (26) 所需的 \((1+t)^{-7/6}\)。仍须在截短的镜面对称开板本身，证明关于端面反射、带边和全部横向频率的一致色散界。未得出真实四阶返回的跨尺寸极限、碰撞算子识别或闭合的动力学热导率。⑥.7 的累计漂移仍开放。

## 下一关的正实 Laplace 恒等式（纸面推导）

对已构造的截短开板，记刚度为 \(L\)，摩擦为 \(\Gamma\)，第 \(i\) 个 Green 初值为 \(q(0)=L^{-1}e_i,\ p(0)=0\)。固定实 \(z>0\)，令 \(W_z=L+z\Gamma+z^2 I\)。原方程 \(q'=p,\ p'=-Lq-\Gamma p\) 直接给出
\[
 \frac{d}{ds}\big[e^{-zs}(p(s)+(zI+\Gamma)q(s))\big]=-e^{-zs}W_zq(s).
\]
从零积分到有限 \(S\)，必须保留右端点的 \(e^{-zS}(p(S)+(zI+\Gamma)q(S))\)。上述机械能证明给出端点欧氏范数至多 \(e^{-zS}[\nu^{-1}+(z+2)\nu^{-2}]\)，其中 2 覆盖两端同层。又有 \(W_z\ge(\nu^2+z^2)I\)。利用 \(W_z-L=z(zI+\Gamma)\)，在左侧乘 \(W_z^{-1}\)，在右侧乘 \(L^{-1}\)，取 \(S\to\infty\) 得到
\[
 \int_0^\infty e^{-zs}q(s)\,ds=z^{-1}(L^{-1}-W_z^{-1})e_i.
\]
这样可核对第四轮式 (29) 的逆矩阵次序，不需要让面摩擦与刚度交换。这一段还未计入 Lean 结果。延拓至复频、处理带边及控制反射振幅仍是独立步骤。
