# 有限三维板的真实热记录与试探函数

固定层数参数 $n>0$、端面边长 $M>0$ 以及参数 $\nu>0$、$g\ge0$、$\varepsilon\ge0$，记 $D=M^2$，平衡 Gibbs 测度为 $\mu$。以下不取体积极限。$P_t$ 是真实微观转移，$L_0$ 是零温差下具有原系数的微分表达式。取光滑且各阶导数具有多项式增长的实值试探 $p$，包括未截断的多项式。

## 已形式化的起点

[原始单步生成元](SlabHeat3D/WeightedGenerator.lean)证明，对每个可测的 $a\in L^2(\mu)$，
$$
 \lim_{h\downarrow0}\frac1h\mathbb E[a(X_0)(p(X_h)-p(X_0))]
     =\int a L_0p\,d\mu .
$$
该定理也覆盖端面温差 $|d|\le2$ 的生成元 $L_d$，初态仍为原 Gibbs 分布。以下时间平移只在零温差平衡过程上使用。[有限时窗的真实重启](SlabHeat3D/ThermalRestart.lean)、平衡过程的[状态分布与源配对](SlabHeat3D/SourceCorrelation.lean)、[原浴热的三角权公式](SlabHeat3D/TransitTriangle.lean)和[前缀与三角权估计](SlabHeat3D/TransitRecordCosts.lean)均有各自的 Lean 证明。

## 从初时导数到每个时刻

本节和下一节给出纸面推导。当前提交尚未将这两节的接合核对为 Lean 定理。

写 $F_q(t)=\mathbb E[a(X_0)q(X_t)]$。对每个固定 $t\ge0$，以当前状态为条件，取
$$
 b_t(X_t)=\mathbb E[a(X_0)\mid X_t].
$$
相空间是有限维实空间，其 Borel 结构允许选取可测的 $b_t$。由平衡性和条件 Jensen 不等式，$\|b_t\|_{L^2(\mu)}\le\|a\|_{L^2(\mu)}$。在固定的 $t$ 处取 $h\downarrow0$，始终使用同一个 $b_t$，无需联合选择 $t\mapsto b_t$。

真实重启保证，给定到 $t$ 为止的全部历史，$q(X_{t+h})$ 的条件期望为 $P_hq(X_t)$。对有界 $q$ 这直接来自未来浴增量独立和轨道重启。对 $q\in L^2(\mu)$，先截断 $q$，再用平衡性和 Cauchy–Schwarz 去除截断。条件 Jensen 还给出 $\|P_hq\|_2\le\|q\|_2$。因此
$$
\begin{aligned}
 F_p(t+h)-F_p(t)
 &=\mathbb E[b_t(X_t)(P_hp(X_t)-p(X_t))]\\
 &=\mathbb E[b_t(X_0)(p(X_h)-p(X_0))].
\end{aligned}
$$
用已证单步极限，得到每个 $t\ge0$ 的右导数 $F'_{p,+}(t)=\langle b_t,L_0p\rangle_\mu=F_{L_0p}(t)$。

这里可以直接检查连续性。对于 $q=p,L_0p$，[生成元保持温和增长](SlabHeat3D/TrialGeneratorGrowth.lean)，故 $q$ 连续且属于 $L^2(\mu)$。将 $q$ 的值截断到 $[-K,K]$ 得到有界连续函数 $q_K$。真实轨道连续，且 $K|a(X_0)|$ 可积，故 $F_{q_K}$ 连续。平衡性给出 $\sup_t |F_q(t)-F_{q_K}(t)|\le\|a\|_2\|q-q_K\|_2\to0$。于是 $F_p$ 和 $F_{L_0p}$ 均连续。减去连续函数 $F_{L_0p}$ 的原函数后，所得连续函数处处右导数为零。由单侧导数的均值不等式，它在每个紧区间上为常量。因此
$$
 F_p(t)-F_p(0)=\int_0^t F_{L_0p}(v)\,dv .
$$

## 代回原浴热

取 $B=\sqrt{n/D}\,\sigma$，$c_q(r)=\langle B,P_{nr}q\rangle_\mu$，$z=B+nL_0p$。$B,p,L_0p,z$ 均属于 $L^2(\mu)$。上式给出 $c'_p(r)=n c_{L_0p}(r)$（零点取右导数），故 $c_z=c_B+c'_p$。对 $s>0$ 写 $T_sc=\int_0^s(1-r/s)c(r)\,dr$。分部积分得 $T_s c'_p=-c_p(0)+s^{-1}\int_0^s c_p(r)\,dr$。原浴热线性响应与归一化热涨落均为 $V_{ns}=1/2-T_s c_B$，所以
$$
 V_{ns}-(1/2-\langle B,p\rangle_\mu)
   =s^{-1}\int_0^s c_p(r)\,dr-T_sc_z .
$$
对右侧两项应用已形式化的标量估计，得到
$$
 \boxed{\left|V_{ns}-(1/2-\langle B,p\rangle_\mu)\right|
       \le \|p\|_2/\sqrt s+\tfrac23\sqrt s\,\|B+nL_0p\|_2 .}
$$
这对每个试探 $p$ 都成立。右侧要给出跨尺寸衰减，仍需要构造论文中的试探序列、证明残差范数变小并识别静态配对极限。这里没有对生成元全定义域作出断言，也没有关闭 ⑥.7 的累计漂移。
