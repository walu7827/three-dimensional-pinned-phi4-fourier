# 真实分阶的唯一坐标、动量配对与下降范数

> 以下保留当时的有限层结果和条件。后续按 R21 第二节完成的 [R20 (176) 真实范数估计](GROWING_CUMULANTS.md)使用同一真实分阶的统一 Gram 界。当前剩余项见[六阶段总图](PROOF_MAP.md)。

对应 [R20 (173)–(176)](../rounds/ROUND20_TRUE_ENDPOINT.md) 和 [R24 (214)、(221)](../rounds/ROUND24_DRESSED.md) 中的实际下降项。以下均为原三维板、零温差、实系数的结论。使用真实相互作用 Gibbs 内积。有限板坐标与动量恒等式已经证明。一般下降估计明确保留静态假设。

## 每个真实分阶恰由一份对称系数表示

沿用[能量张量](ENERGY_SLOT_TOWER.md)的符号，\(V=(n+1)M^2\)，\(y=(Uq,p)\)，\(A=U^{-1}\)，\(P_U(a)=a:y^{\otimes j}\)。\(\Pi_j\) 投影到同奇偶的至多 \(j\) 次空间中正交于至多 \(j-2\) 次空间的部分。\(O_ja=\Pi_jP_U(a)\)。Lean 中表示此阶的参数是 \(j-2\)。

1. [逆坐标](../../lean/SlabHeat3D/EnergyDecoding.lean)将任意相空间线性函数展开为能量腿的线性组合。按多项式构造归纳，[最高次展开](../../lean/SlabHeat3D/EnergyTopExpansion.lean)得到 \(P_U(a)+r\)，余项低两次。零次和一次没有余项。补阶时整个旧函数归入余项。投影消去它，置换平均保留取值。[覆盖定理](../../lean/SlabHeat3D/SlotCoverage.lean)遂覆盖整阶。
2. 原密度处处正且配分函数有限正。[连续代表唯一性](../../lean/SlabHeat3D/GibbsFaithful.lean)把 Gibbs 几乎处处相等提升到逐点相等。若投影为零，\(P_U(a)\) 逐点等于低次多项式。
3. 对称系数沿逆坐标的第 \(i\) 个方向求导，得到 \(jP_U(a_{i,\cdot})\)。[切片](../../lean/SlabHeat3D/EnergySlice.lean)保留对称性，[逐次求导](../../lean/SlabHeat3D/EnergySeparation.lean)排除非零最高项。这给出[唯一性与严格正定](../../lean/SlabHeat3D/SlotBijection.lean)，包括 Hartree 坐标下的 `physical_unique_grade_array`。对 \(j\ge2\) 成立。没有取无限多项式的稠密性极限。

记
\[
 s_j(a)^2=j!\sum_t a_t^2/V,\qquad q(z)=\|z\|_{L^2(\mu)}/\sqrt V,\qquad
 E_j(a,b)=\langle O_ja,O_jb\rangle_\mu/V-j!\sum_t a_tb_t/V.
\]
固定板严格正定仍允许最小特征值随板尺寸下降。

## 动量腿在真实度量下的精确公式

写 \(H_i a\) 为首腿固定在动量 \(p_i\) 的数组，\(B_i b\) 为对应切片。左数组无需先对称化，右数组 \(b\) 对称。对 \(j\ge3\) 得到
\[
 \partial_{p_i} O_j b=j O_{j-1}(B_i b),\qquad
 E_j(H_i a,b)=j E_{j-1}(a,B_i b).
\]

- [分部与次数](../../lean/SlabHeat3D/MomentumGrade.lean)使用 \(\partial_{p_i}^*=p_i-\partial_{p_i}\)。低阶测试经伴随至多升一次，故真实分阶的动量导数正交于所需低次空间。[逐腿降阶](../../lean/SlabHeat3D/MomentumLowering.lean)进一步识别最高项和全部投影。
- [插入一腿](../../lean/SlabHeat3D/MomentumHead.lean)与[真实配对](../../lean/SlabHeat3D/MomentumPairing.lean)把左侧 \(p_iP_U(a)\) 换成 \((p_i-\partial_{p_i})P_U(a)\)，差项被正交性消去。[Gram 递推](../../lean/SlabHeat3D/MomentumGram.lean)同时追踪真实内积和阶乘。二阶纯动量起点直接对线性函数再分部一次，配对为 \(2b_{p_i,p_k}\)，允许 \(i=k\)。
- 按[单列展开](../../lean/SlabHeat3D/PointSlots.lean)迭代，若 \(a\) 仅在全部标签均为动量的列上有支撑，则对任意同阶对称 \(b\)，[真实误差](../../lean/SlabHeat3D/PureMomentumGram.lean) \(E_j(a,b)=0\)。若 \(a\) 也对称，则 \(q(O_ja)=s_j(a)\)。这些结论对所有 \(\epsilon\ge0\) 和 \(j\ge2\) 成立。
- 升阶至少插入三个位置标签，纯动量列上为零。用真实相邻块反对称和覆盖定理，[纯动量下降](../../lean/SlabHeat3D/PureMomentumReturn.lean)满足 \(\Pi_{j-2}L O_j b=0\)（\(b\) 纯动量，\(j\ge4,\ n>0,\ AU=1\)）。这里没有用尺寸一致 Gram 假设。

递推保留剩余位置腿的真实相关性。[按动量腿数求和](POSITION_GRAM_REDUCTION.md)已把全体混合输入的算子界等价归约到纯位置最小平方误差，仍须证明位置块本身的界。纸面依据为 [R15 §3](../rounds/ROUND15_SIXTH_WINDOW.md) 的生成式与 [R17 (147)](../rounds/ROUND17_RIGHT_SOURCE.md) 附近的跨槽论证。(147) 本身只列三组异阶配对。

## 一般输入需要的精确估计

令低阶为 \(j=d+2\ge2\)，上阶为 \(j+2\)。取 \(n>0\)，Hartree 根和逆满足已有的 \(3\epsilon<\nu^4\)。上阶对称输入为 \(b\)，\(w=L O_{j+2}b\)，\(z=\Pi_j w\)。下式对任一代表同一真实向量的相应次数多项式成立。记 \(\mathsf R\) 为不含 \(\epsilon\) 的升阶，\(\mathsf R^*\) 为已含阶乘比的伴随，\(P(b)^2=\mathrm{sameSiteSq}(A,b)/V\)。这里固定两条位置腿，按同一点和其余全部标签求和，因此是原文 \(p_2(b;0)\) 最大值所包含的一项。令
\[
 K_j=\sqrt{j^2(j+1)(j+2)/\nu^6},\qquad
 B_j=\sqrt{j!\,[j(j+1)(j+2)]^2/\nu^2}.
\]
[系数估计](../../lean/SlabHeat3D/SlotEstimates.lean)和[伴随估计](../../lean/SlabHeat3D/SlotResidualEstimate.lean)给出 \(s_{j+2}(\mathsf Ra)\le K_js_j(a)\)，以及 \(s_j(\mathsf R^*b)\le\min(B_jP(b),K_js_{j+2}(b))\)。

[整阶测试](../../lean/SlabHeat3D/SlotStrongTest.lean)只需下列两项即可估计 \(q(z)\)。对所有低阶对称 \(a\)，要求
\[
 s_j(a)\le2q(O_ja),\qquad
 |E_{j+2}(\mathsf Ra,b)|\le C\epsilon s_{j+2}(\mathsf Ra)s_{j+2}(b),\quad C\ge0.
\]
用覆盖选取 \(O_ja=z\)，把真实配对写为高阶误差和阶乘伴随之和。对非零 \(z\) 消去一次 \(q(z)\)，零向量单独处理。[下降强界](../../lean/SlabHeat3D/SlotStrongReturn.lean)为
\[
 q(z)\le 2 B_j\epsilon P(b)+2 C K_j\epsilon^2 s_{j+2}(b)=:T.
\]
低阶只需上述单侧比较，高阶只用到当前 \(b\) 与升阶像的配对。[完整双线性假设](../../lean/SlabHeat3D/SlotSizes.lean) \(|E_j(a,c)|\le\delta s_j(a)s_j(c)\) 在 \(\delta\le1/2\) 时足以给出低阶比较。若相邻两阶分别满足 \(D\epsilon,C\epsilon\) 的完整界，\(C,D\ge0,\ D\epsilon\le1/2\)，以 \(z+\epsilon O_j\mathsf R^* b\) 本身测试还能得到
\[
 q(z+\epsilon O_j\mathsf R^*b)\le2(C+D)K_j\epsilon^2s_{j+2}(b).
\]

[代回 (176)](../../lean/SlabHeat3D/SlotResidualEstimate.lean) 的公开声明 `physical_residual_estimate` 使用低阶完整界 \(\delta\le1/2\) 及高阶完整界 \(C\epsilon\)。对任意同阶候选 \(c\)，
\[
 q(w-O_{j+2}c-\epsilon O_{j+4}\mathsf R_{j+2}b)^2
 \le T^2+q(\Pi_{j+2}w-O_{j+2}c)^2.
\]
一般静态界尚须在原板上证明常数对尺寸一致。同阶取论文的 \(\mathsf C_{j+2}b\) 后，末项仍待 (174)–(175) 的估计。复系数接合、指定传播与增长阶尾也仍需核对。[独立命题检查](../../lean/PhysicalStatementChecks.lean)保留这些假设。未由此推出穿越极限、固定板 DC 或⑥.7 的累计漂移。
