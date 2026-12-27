# 从短窗纯浴密度到三维原净热的有限时间响应

本文给出供 Lean 复现的纸面计算。已经过 Lean 验证的输入是 [FirstWindowDrift.lean](../../lean/SlabHeat3D/FirstWindowDrift.lean) 的 `physical_first_window_reduction`。纯浴密度与均方极限现已在 [BathKickLaw.lean](../../lean/SlabHeat3D/BathKickLaw.lean) 和 [KickScore.lean](../../lean/SlabHeat3D/KickScore.lean) 形式化。[WeakWindow.lean](../../lean/SlabHeat3D/WeakWindow.lean) 将其用于真实紧支撑测试。下文关于传播测试及有限时间 Duhamel 的进一步推导仍是纸面结果。

固定板尺寸，令 $n>0$、$M>0$，初态 $x=(q,p)$ 服从原相互作用 Gibbs 概率 $\mu$。设 $F$ 为两个端面格点的不交并，$\eta_i$ 在左面取 $+1$，在右面取 $-1$。取物理温差 $|d|\le2$，令 $a_i(d)^2=2+\eta_i d$。时窗长度为 $h\ge0$。只加浴增量的状态 $Y_h^d$ 保留原初态的位置和内点动量，把每个 $i\in F$ 的动量加上 $a_i(d)(W^i_h-W^i_0)$。

## 对原 Gibbs 律的密度

Hamiltonian 的动量项为 $\sum_i p_i^2/2$，势能只含 $q$。归一化后，所有初始动量是与 $q$ 独立的标准正态变量。不同端口的增量彼此独立，也独立于初态。因此 $Y_h^d$ 的端面动量方差为 $1+h a_i(d)^2$。位置与其余动量的联合律不变。逐坐标比较这两种正态密度，得到

$$
R_h^d(q,p)=\frac{d\operatorname{Law}(Y_h^d)}{d\mu}
=\prod_{i\in F}(1+h a_i(d)^2)^{-1/2}
\exp\!\left(\frac12\sum_{i\in F}\frac{h a_i(d)^2}{1+h a_i(d)^2}p_i^2\right).
$$

该公式也覆盖 $a_i(d)=0$ 的情形。对应因子恒为 1。由于 $n>0$，两个端面没有共用同一动量坐标。

## 差商在原测度下的收敛

令 $S_F=\sum_{i\in F}p_i^2$，$m=|F|=2M^2$。对 $0\le h\le 1/16$，利用 $a_i(d)^2\le4$ 和所有分母至少为 1，得到
$$
0 < R_h^d\le e^{S_F/8},\qquad
|\partial_h\log R_h^d|
=\left|\frac12\sum_{i\in F}a_i(d)^2
\left(\frac{p_i^2}{(1+h a_i(d)^2)^2}-\frac{1}{1+h a_i(d)^2}\right)\right|
\le 2(m+S_F).
$$
因而 $|\partial_hR_h^d|\le 2(m+S_F)e^{S_F/8}$。此上界对 $d$ 共用，在 $L^1(\mu)$ 与 $L^2(\mu)$ 中都可积到相应次数。平方后的指数系数为 $1/4$，低于标准高斯平方指数矩的临界值 $1/2$。由均值定理，差商也受此函数支配。支配收敛给出 $L^2(\mu)$ 收敛，因 $\mu$ 为概率测度也有 $L^1$ 收敛。极限保留了原端面的符号。
$$
\frac{R_h^d-R_h^0}{h}
\longrightarrow\frac12\sum_{i\in F}(a_i(d)^2-2)(p_i^2-1)
=d\,\sigma(p)\qquad(h\downarrow0).
$$
因此对任意固定的 $f\in L^2(\mu)$，纯浴增量两种温差的期望差除以 $h$，趋于 $d\int\sigma f\,d\mu$。这是纯浴增量分布的结论。

## 哪一步可以代回真实方程

对于紧支撑的 $C^1$ 测试，已形式化的漂移余项除以 $h$ 趋零。与上述计算合并，`physical_prepared_weak_score` 对真实方程给出
$$
\lim_{h\downarrow0}\frac{\mathbb E_\mu f(X_h^d)-\mu(f)}{h}=d\,\mu(\sigma f).
$$
此处没有证明真实方程的密度差商在 $L^1$ 或 $L^2$ 中收敛。尤其是，把 $f$ 换为 $P_u^d\sigma$ 时，须另证确定性漂移余项对该测试仍为 $o(h)$。纯浴密度的 $L^2$ 收敛只支付高斯那一项。

[真实轨道的重启公式](../../lean/SlabHeat3D/ThermalRestart.lean) 可用来比较 $u+h$ 与 $u$ 处的均值。如果能为每个 $u$ 支付上述余项，并证明所得右导数连续或给出等价的积分控制，即可沿时间积分。若沿[有限网格求和](../../lean/SlabHeat3D/SourceWindows.lean)，则须对相应测试族控制总余项。两种做法都仍要把有限偏置结果接回零温差响应。下文给出沿时间取右导数的纸面推导，并单列尚缺的 Lean 声明。

## 传播后的测试为何仍可用于漂移相消

以下只讨论固定有限板及给定 $T<\infty$。写 $b$ 为原相空间漂移，$\Phi_u^d(x,w)$ 为从 $x$ 出发、由两端面样本 $w$ 驱动的原解，$P_u^d f(x)=\mathbb E_w f(\Phi_u^d(x,w))$。对任意给定的 $p>0$，[ThermalEnergyTail.lean](../../lean/SlabHeat3D/ThermalEnergyTail.lean) 的证明内部实际构造了
$$
\sup_{|d|\le2,\ u\le T}\sqrt{H(\Phi_u^d(x,w))}
\le A_T\sqrt{H(x)}+V_{T,p}(w),\qquad
\mathbb E_w e^{pV_{T,p}}<\infty.
$$
具体地，右侧的随机项是常数加上短窗原浴最大增量平方的常数倍，与 $x$ 无关。原文件中 $U=\sqrt D\sqrt{H(x)}+K R^2+J$，且网格按 $2pK<1/(2h)$ 选择。$R$ 只依赖浴样本，所以在 Gibbs–浴乘积概率下对 $e^{2pKR^2}$ 的积分即为浴边缘积分。这里要保留这种分解，仅知道 $U(x,w)$ 在联合律下可积不足以推出逐初态导数界。

给定 $w$，减去可加驱动后是时间连续、对状态光滑的常微分方程。说明所需的一阶初值微分如下。对靠近 $x$ 的 $y$，上述能量界把所有轨道限制在同一个有界集合中，有限维下其闭包紧。以 $L$ 表示该集合凸包上 $Db$ 的上界。原积分方程之差及 Gronwall 不等式给出 $\sup_{u\le T}|\Phi_u(y,w)-\Phi_u(x,w)|\le e^{LT}|y-x|$。令 $J_u=I+\int_0^u Db(\Phi_r(x,w))J_r\,dr$。对两条轨道之差减去 $J_u(y-x)$，余项至多为 $Te^{LT}|y-x|$ 乘以 $Db$ 在相应紧集上尺度 $e^{LT}|y-x|$ 的连续模，再用一次 Gronwall 即为 $o(|y-x|)$。同一线性方程的系数随初态一致连续，给出 $J_u$ 随初态连续。这证明了路径对初态的 $C^1$ 性，导数通过该初值变分方程给定。

要对 $w$ 积分，需要保留随能量的真实增长阶。[QuarticHessian.lean](../../lean/SlabHeat3D/QuarticHessian.lean) 给出 $\|Db(y)\|\le B_0+B_1\sqrt{H(y)}$。故
$$
\|J_u(x,w)\|\le
\exp\{T[B_0+B_1(A_T\sqrt{H(x)}+V_{T,p}(w))]\},\qquad u\le T .
$$
对多项式 $f$，$|f(y)|+\|Df(y)\|$ 由 $1+\sqrt{H(y)}$ 的固定次幂控制。这使用正钉扎的相空间能量强制性，固定板允许常数依赖维数。先选足以吸收该多项式和 $TB_1$ 的 $p$，在任一紧致初态集合上使用共同的可积界。沿初态线段写一阶差商，再用支配收敛，得到
$$
g_u(x):=P_u^df(x)\in C^1,\qquad
Dg_u(x)=\mathbb E_w[Df(\Phi_u^d(x,w))J_u(x,w)].
$$
被积导数的可测性可由可测轨道的坐标差商逐点取极限得到。上式还给出 $|g_u(x)|+\|Dg_u(x)\|\le C_T e^{c_T\sqrt{H(x)}}$，常数可在 $u\in[0,T]$ 与 $|d|\le2$ 上共用。因 Gibbs 测度有任意系数的能量平方根指数矩，每个 $g_u\in L^2(\mu)$。

现在固定 $d,u$，用同一个 $g_u$ 比较初始短窗的温差 $e=d,0$。记 $D_h^e=X_h^e-Y_h^e=\int_0^h b(X_r^e)\,dr$。两端点趋于初态 $x$，且 $D_h^e/h\to b(x)$，故
$$
\frac{g_u(X_h^e)-g_u(Y_h^e)}{h}\longrightarrow Dg_u(x)b(x)
$$
逐样本成立。给出该差商可取期望的具体依据。对 $0<h\le1$，$\|D_h^e\|/h\le\sup_{r\le1}\|b(X_r^e)\|$。后者由某个固定多项式作用于 $1+\sup_{r\le1}\sqrt{H(X_r^e)}$ 控制，因为 $b$ 是三次多项式且能量强制。$H$ 为凸函数，线段 $[X_h^e,Y_h^e]$ 上 $H$ 不超过两端点的最大值。真实端点的能量平方根有任意给定系数的指数矩支配。纯浴端点满足 $H(Y_h^e)\le 2H(x)+C\sup_{r\le1,i\in F}|W^i_r-W^i_0|^2$，源于位置不变及动能平方和不等式。有限个布朗端口的该最大值有任意线性系数的指数矩。由线段上的梯度公式，差商绝对值由上述漂移多项式乘以 $C_T\exp(c_T\max(\sqrt{H(X_h^e)},\sqrt{H(Y_h^e)}))$ 控制。由于所需的任意固定指数系数均可事先选取，Cauchy–Schwarz 与上述两个上界给出对 $h,e$ 共用的可积支配。无需假定两个端点独立。

这样对传播测试也可取期望。两组 $e$ 给出相同首阶漂移并相消。将纯浴密度的 $L^2$ 极限与 $g_u\in L^2$ 配对，得到
$$
\lim_{h\downarrow0}\frac{(\mu P_h^d-\mu)(g_u)}h
=d\,\mu(\sigma g_u).
$$

## 由右导数得到有限时间响应

令 $m_d(u)=\mathbb E_\mu f(X_u^d)$。对任意固定 $u,h\ge0$，[ThermalRestart.lean](../../lean/SlabHeat3D/ThermalRestart.lean) 的原轨道重启恒等式给出 $m_d(u+h)-m_d(u)=(\mu P_h^d-\mu)(g_u)$。其中可积性由上面的有限时间能量矩保证。因此 $m_d$ 处处有右导数 $dC_d(u)$，其中 $C_d(u)=\mathbb E[\sigma(X_0) f(X_u^d)]$。$m_d,C_d$ 在 $[0,T]$ 连续，由轨道连续性及有限时间能量矩的支配收敛得到。减去导数的时间积分后是连续且右导数恒零的函数，故为常数（单侧中值不等式）。于是
$$
m_d(t)-\mu(f)=d\int_0^t C_d(u)\,du .
$$
当 $d\to0$ 时，同一浴样本下轨道在有限时窗内连续依赖驱动振幅。积分方程之差和两轨道能量的共同上界给出这一连续性。也可用 [ThermalDifference.lean](../../lean/SlabHeat3D/ThermalDifference.lean) 的实际两温差轨道估计。上述能量矩连同初态热源矩控制 $\sigma(X_0) f(X_u^d)$，可在时间与样本联合积分中使用支配收敛。因而
$$
\left.\partial_d\mathbb E f(X_t^d)\right|_0
=\int_0^t\mathbb E[\sigma(X_0)f(X_u^0)]\,du .
$$

取 $f=\sigma$，初态每个端面的中心化平方动量均值为零。把有限偏置等式直接代入 [BiasedHeat.lean](../../lean/SlabHeat3D/BiasedHeat.lean) 的原净热均值，交换有限三角区域的积分。再令 $d\to0$，对 $D=M^2$、$t>0$ 得
$$
\frac{1}{Dt}\left.\partial_d\mathbb E Q_t\right|_0
=\frac12-\frac1D\int_0^t(1-u/t)\mathbb E[\sigma(X_0)\sigma(X_u^0)]\,du .
$$
右侧与 [SourceCorrelation.lean](../../lean/SlabHeat3D/SourceCorrelation.lean) 已形式化的平衡涨落表达式相同。整个推导只用固定板和有限时间，未取热窗、低温或体积极限。

**形式化边界。** 已编译的是原净热对温差可导、重启恒等式、原热源的有限网格传播式以及紧支撑 $C^1$ 测试的短窗漂移相消。纯浴密度的 $L^2$ 极限及紧支撑测试的真实弱导数也已形式化。带初态依赖的传播测试 $C^1$ 估计、该类测试的漂移支配与末尾时间积分接合仍须分别写成 Lean 证明。本文不增加任何已审计声明，也不改变六阶段的完成标签。

**传播热源的 Lean 进展。** 对本文所需的端面源 $f=\sigma$，propagated_source_control 和 propagated_bathOnly_score 已在原 Gibbs 律下验证后续测试的平方可积性与纯浴配对。针对剩余漂移项，microscopic_source_four_points 直接比较同一未来浴下的四条轨道，可以避免先证明一般多项式传播测试处处可微。该四点估计的随机常数只承担逐路径极限，取期望另需可积控制。

**原净热公式的最终接合。** 上述时间积分与零温差极限，已对实际所需的二次端面源写入 [FiniteSourceResponse.lean](../../lean/SlabHeat3D/FiniteSourceResponse.lean) 和 [PhysicalHeatResponse.lean](../../lean/SlabHeat3D/PhysicalHeatResponse.lean)。逐路径归一化的漂移位移有相同极限；[MeanWindow.lean](../../lean/SlabHeat3D/MeanWindow.lean) 的两次支配收敛对原律证明传播热源的剩余漂移相消。由此得到全文开头所述净热公式、正确符号、面积与时间归一化，以及响应在 $[0,1/2]$ 内。独立的截面储能测试及一般多项式版本仍开放。
