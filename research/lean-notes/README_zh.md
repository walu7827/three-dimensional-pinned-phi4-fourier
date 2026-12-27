# 三维板的 Lean 形式化

**当前状态（2026-12-26）。** 按[最小证明集合](MINIMAL_PROOF_SET.md)的 M0–M7，目标为论文定理 2.1 与推论 2.3。**M0–M7 全部已验证，定理 2.1 与推论 2.3 已无条件组装**：见 [MainTheorem.lean](../../lean/SlabHeat3D/MainTheorem.lean) 的 `main_theorem`、`measurement_corollary`（模型 ν=g=1；只用纸面假设 $a\le M/n\le b$、$\varepsilon\ge0$、$n\varepsilon^2\to\ell>0$）。M2（[论文 §4.2](../../papers/three_dimensional_fourier/sections/microscopic.tex#L45-L99) 的 (twoslot)、(record)、(budget)）见 [TwoSlotRecord.lean](../../lean/SlabHeat3D/TwoSlotRecord.lean)，(main) 的观测极限由它们和命题 4.1 的结论推出，后者已由 M3、M4 验证，不再是前提。M3（估计 4.1 的稳定性 (stable)，对每个 $\ell>0$）见 [StableFinal.lean](../../lean/SlabHeat3D/StableFinal.lean) 的 `stable_estimate`。M4（估计 4.1 的 (weak) 与 (p)，对每个 $\ell>0$）见 [M4WeakFinal.lean](../../lean/SlabHeat3D/M4WeakFinal.lean) 的 `weakEstimate_of_pos` 与 `estimate_p`。

[完整六阶段路线图](PROOF_MAP.md)及其[稳态进度](PROOF_MAP.md#本轮按六阶段核对)保留。两条路线共用①②④⑤。③、⑥不计入论文最小集合，⑥.7 累计漂移仍开放。

**M5／① 已完成。** [r25_233](../../lean/SlabHeat3D/Crossing233.lean#L30) 证明命题 4.2 式 (17)，即 R25 (233)。令 $T=\tau/\epsilon^2$，原浴热的零温差响应除以 $M^2T$，在任意 $0<u\le\tau\le v$ 上一致收敛到给定的动理学浴平均。见[原物理量检查](../../lean/PhysicalStatementChecks.lean#L13810)。证明使用 [R24 (227)](../../lean/SlabHeat3D/Return227Physical.lean#L61)、[两个体积符号](../../lean/SlabHeat3D/Crossing231Symbols.lean#L25)、[谐板极限 (232)](../../lean/SlabHeat3D/Crossing232Limit.lean#L31) 和[逐时恢复](../../lean/SlabHeat3D/Crossing233Physical.lean#L39)。M6／② 的移动正宽识别将直接调用此结论。

[一次位置界](LINEAR_POSITION_GRAM.md)和[位置试探归约](POSITION_GRAM_REDUCTION.md)保留为历史结果。停止逐次扩展位置特例。

[真实分阶坐标与下降范数](SLOT_GRAM_RETURN.md)给出每阶唯一的对称系数、动量腿精确递推和纯动量输入下降为零。一般输入在 R21 范围内的下降强界见[真实下降项](../../lean/SlabHeat3D/ReturnStarComparison.lean)。

[能量张量与真实分阶](ENERGY_SLOT_TOWER.md)已将复系数三角系统接入 R24 (221)，给出任意阶升阶的尺寸一致系数界和下降项的精确度量误差。证明复用[有限层物理恒等式](GRADED_TOWER.md)、[真实加权源](WEIGHTED_SOURCE.md)与[生成元分部](GENERATOR_PARTS.md)。R20 (176) 的真实范数估计已验证。指定同阶传播已接入，(215) 两式、(217) 及其后的含旧腿读取、(218)–(220) 和 (221) 截断已对原历史成立。较早的增长阶尾见 [R21 (185)–(186)](../../lean/SlabHeat3D/SignedTailLimit.lean)。

## 持续目标与工作要求

当前从定理 2.1 和推论 2.3 倒推，只做所选纸面证明需要的步骤。原稳态路线保留至 R100 (2502) 及其实际依赖。阶段、卡和旧记录用于定位，已完成的结果保留。

从待证的论文公式往回找所需输入。先复用本包、一维武器库或上游库已有定理，核对原模型、假设、归一化和极限次序。只在具体推理缺少可用定理时补引理，保持论文需要的强度。若遇到纸面论证本身的缺口，记录具体原句、所缺假设及其影响。进度以原文哪一步已在真实模型上验证、哪一步还缺什么来报告。

例如 [001 的有限记录等式](../../papers/three_dimensional_fourier/sections/response.tex#L15-L37) 对每个固定终点成立。可直接沿温差导数与平衡涨落两侧推导它。若采用更强的跨时刻鞅或整段时窗估计，说明它给原文哪一步提供了固定终点结论尚未提供的输入。

本会话在应用内保留原 active Goal。以上工作要求和[逐行对照](PROOF_MAP.md)是该 Goal 的持久执行补充。原文第 31–36 行的二阶矩计算可直接使用固定终点等距式。原浴热的固定终点等距式和路径反演已在实际同浴过程上接合。同一两时刻联合律已给出论文的带权相关积分。真实偏置热浴的[净热平均漂移](../../lean/SlabHeat3D/BiasedHeat.lean) 已经验证。[原净热响应定理](../../lean/SlabHeat3D/PhysicalHeatResponse.lean)已在同一 Gibbs 初态、同一原浴下完成积分源与零温差导数的接合。

## 构建与验证

从三维仓库根目录运行以下命令。需要 Elan 或与 `lean-toolchain` 相同的 Lean 安装。当前工具链为 Lean 4.29.0。两个直接依赖是 mathlib 和 [BrownianMotion](https://github.com/RemyDegenne/brownian-motion/tree/d21d932245fb2fd561057709afe7bc1513fd98aa)，全部 Git 依赖均由 `lake-manifest.json` 固定。后者构造具有连续版本的标准布朗运动，在本项目中用于每个端面噪声端口。

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean AuditUnion.lean
lake env lean PhysicalStatementChecks.lean
lake env lean FaceTemperatureChecks.lean
```

[合并公理核查](../../lean/AuditUnion.lean)可在日常迭代中快速复查整份声明列表。它从当前包目录读取 [逐项清单](../../lean/Audit.lean)，对每个声明调用 Lean 自带的依赖遍历，复用已访问集合。未知声明、重复条目或三项标准公理之外的依赖会报错。要查单个声明依赖哪些公理，运行上面的逐项命令。

`lake build` 编译统一入口 `SlabHeat3D.lean`。首条 Lake 命令用于获取第三方的已编译缓存，可以跳过并从源码编译依赖。这个包不导入一维项目。公理审计逐个打印主要定理的传递依赖。[物理命题核对](../../lean/PhysicalStatementChecks.lean)直接以原观测量检查温差导数、端面积和时长归一化，并要求同一个储能常数适用于所有尺寸及截面。

证明范围和原文见[逐项对照](PROOF_MAP.md)。逐板 DC、逐时穿越响应及随后厚板极限是不同的命题。

[有限板热记录](FINITE_SLAB_RECORD.md)列出了从加权重启到原浴热线性响应和二阶矩误差界的 Lean 证明。[任意截面的时窗定理](../../lean/SlabHeat3D/TrialPlaneWindow.lean)给出对时间和截面一致的有限板估计。跨尺寸的格点试探构造和静态配对极限已由 M3、M4 与 `intercept_tendsto` 验证。[单端口温度核对](../../lean/FaceTemperatureChecks.lean)用原浴增量直接计算极端温差下左右端口动量平方的扩散贡献。

**固定板上的现有定理**

以下各段按完成先后记录固定板与穿越时间尺度上的中间结果，写于主定理组装之前。其中提到的开放项以本页开头的当前状态为准：仍开放的只有固定板先取无限时间的 DC 问题（⑥.7）。

- [原轨道](../../lean/SlabHeat3D/GlobalTrajectory.lean) 从真实 Gibbs 初态和两面独立布朗驱动构造全时连续、渐进可测、逐路径唯一的原积分方程解。
- [条件增量](../../lean/SlabHeat3D/BathIncrements.lean) 和[网格热和](../../lean/SlabHeat3D/GridHeat.lean) 给出全部端口对的条件矩，以及任意确定网格上局部化净浴热随机项的鞅性与等距式。
- [初态归一化](../../lean/SlabHeat3D/InitialHeat.lean) 给出等温准备时，使用未经截断的初始动量保持一个时步 $h$ 所得随机项的二阶矩 $hM^2$。
- [网格误差](../../lean/SlabHeat3D/HeatMesh.lean)、[均方极限](../../lean/SlabHeat3D/HeatRefinement.lean) 和[固定终点等距式](../../lean/SlabHeat3D/HeatIsometry.lean) 构造每个 $R,T$ 下的局部化随机热，并算出均值与二阶矩。半径 $R$ 只限制积分权重，轨道始终遵守原动力学。

[物理浴热](../../lean/SlabHeat3D/SymmetricHeat.lean) 由原端口冲量的对称和识别。[连续路径反演](../../lean/SlabHeat3D/PathReversal.lean) 证明在任意正时窗上，倒序并翻转动量后整段平衡记录同分布。[原浴热涨落](../../lean/SlabHeat3D/HeatFluctuation.lean) 给出 $\mathbb E_0[Q_TS_T]=0$ 和 $\mathbb E_0 Q_T^2+\mathbb E_0 S_T^2=M^2T$，以及 $0\le V_T\le1/2$ 和终点条件源的均方界。[时间相关函数](../../lean/SlabHeat3D/SourceCorrelation.lean) 给出带三角权的完整涨落公式，其中转移期望由原浴与真实轨道定义。[终点伴随源](../../lean/SlabHeat3D/EndpointAdjoint.lean) 已将终点条件期望识别为 Gibbs 空间中的唯一弱伴随积分，范数至多为 $\sqrt{M^2T}$。真实温差响应已在下方有限记录定理接合。固定板 DC 仍开放；阶段①的穿越时间极限已由 `r25_233` 完成。

[非零温差的平均浴热](../../lean/SlabHeat3D/BiasedHeat.lean)满足 $\mathbb E_d Q_T=M^2dT/2-\mathbb E_d S_T$。[轨道温差导数](../../lean/SlabHeat3D/TemperatureFlow.lean)在固定板、固定时窗上一致成立。[积分热源的导数](../../lean/SlabHeat3D/TemperatureSource.lean)等于两端面动量乘以动量变分的左右差在时间上的积分。上述随机量的温差导数已接入[真实 Gibbs 准备下的平均热响应](../../lean/SlabHeat3D/PhysicalHeatResponse.lean)。

[小窗能量估计](../../lean/SlabHeat3D/RestartEnergy.lean)在同一样本上用两端面原始浴的网格内最大增量控制所有物理温差的轨道能量。固定时长下，细分网格不增加初始能量的放大因子。对应的原浴最大值与指数矩证明见下文。

[原浴最大值](../../lean/SlabHeat3D/BathMaximum.lean) 与[平方根能量指数矩](../../lean/SlabHeat3D/ThermalEnergyTail.lean)将短窗估计落实到真实样本律。任给有限时窗和指数系数，能量平方根都有一个在所有物理温差下通用的可测上界，其对应指数矩有限。

[平均净热对温差的导数](../../lean/SlabHeat3D/ThermalResponse.lean) 保留原来的面积、时间和左右端面符号。瞬时热源及其时间积分都可以在原 Gibbs 初态和布朗浴的联合期望下求导。与平衡两时相关函数的接合见下方有限记录定理。

[真实轨道重启](../../lean/SlabHeat3D/ThermalRestart.lean)给出任一确定时刻后的偏置转移律。[有限热源网格公式](../../lean/SlabHeat3D/SourceWindows.lean)将原热源均值的变化写成短窗分布变化的传播和。[短窗漂移估计](../../lean/SlabHeat3D/FirstWindowDrift.lean)证明，对紧支撑 C¹ 测试，同一初态的确定性漂移在偏置与零偏置比较中首阶相消。

[从短窗纯浴密度到三维原净热的有限时间响应](FIRST_WINDOW_GAUSSIAN.md)给出相应的纸面推导，给出高斯密度、首阶漂移与时间积分的推导，末节列出已编译的热源结论和一般测试的范围。

[原浴增量的精确密度](../../lean/SlabHeat3D/BathKickLaw.lean)与[均方收敛](../../lean/SlabHeat3D/KickScore.lean)给出带号源 $d\sigma$。[真实出窗律的一阶式](../../lean/SlabHeat3D/WeakWindow.lean)已适用于全部紧支撑 $C^1$ 测试。

[真实传播热源](../../lean/SlabHeat3D/PropagatedSource.lean)满足上述纯浴密度的平方可积配对条件。[四条原轨道的增量估计](../../lean/SlabHeat3D/FlowIncrements.lean)给出比较后续热源在偏置和零偏置短窗上的漂移校正所需的路径控制。

**原净热的有限记录定理。** [PhysicalHeatResponse.lean](../../lean/SlabHeat3D/PhysicalHeatResponse.lean) 已将双侧温差导数、带三角权的平衡两时相关和同一原净热的平衡二阶矩接合。对任意固定有限板和 $T>0$，归一化响应等于 $\mathbb E_0 Q_T^2/(2M^2T)$，属于 $[0,1/2]$。任意截面的温差响应及涨落误差见下文。固定板直流仍开放；穿越时间极限已由 `r25_233` 完成。

[截面储能恒等式](../../lean/SlabHeat3D/PlaneHeatBalance.lean)在原轨道上逐条成立。[所有实际截面的平均](../../lean/SlabHeat3D/MeanSectionCurrent.lean)恢复 R25 式 (228) 的线性层权重和完整法向体流。[平衡涨落比较](../../lean/SlabHeat3D/PlaneFluctuation.lean)给出带中心化储能的路径比较。[尺寸一致方差定理](../../lean/SlabHeat3D/UniformPlaneStorage.lean)已将它化为只依赖 $\nu,g,n,T$ 的上界。

[单格点位移尾界](../../lean/SlabHeat3D/SiteDisplacementTail.lean)对真实三维 Gibbs 板的内点和端面均成立。[截面储能梯度](../../lean/SlabHeat3D/StorageGradient.lean)满足 $\mathbb E_\mu|\nabla W_j|^2\le C(\nu,g)(n+1)M^2$，适用于 $0\le\epsilon\le1$，常数与截面无关。[双样本直接证明](PLANE_STORAGE_VARIANCE.md)给出截面储能方差的线性体积界。完整方差界及其对平衡涨落的推论均已在 Lean 中接合。终点储能的温差导数由下方的原端面源配对给出。

[定中点的截面势能差](../../lean/SlabHeat3D/ReplicaPlane.lean)和[原双样本的中点平均](../../lean/SlabHeat3D/ReplicaMidpoint.lean)由[原双样本的变量变换](../../lean/SlabHeat3D/ReplicaTransport.lean)与 Fubini 接合。[动量方差](../../lean/SlabHeat3D/KineticStorageVariance.lean)恰为格点数的八分之一。

[任意截面平衡涨落定理](../../lean/SlabHeat3D/UniformPlaneStorage.lean)表明，设 $C=C(\nu,g)$ 为源码中的显式常数，则 $\operatorname{Var}_\mu W_j\le C(n+1)M^2$，且 $|\sqrt{F_T(Y_j)}-\sqrt{V_T}|\le\sqrt{2C(n+1)/T}$。常数与截面、板尺寸、时长和 $0\le\epsilon\le1$ 内的非线性强度无关。[终点储能的双侧温差导数](../../lean/SlabHeat3D/TerminalStorageResponse.lean)等于原端面源与传播储能的时间配对。[完整截面命题](../../lean/SlabHeat3D/UniformPlaneResponse.lean)给出 $|J_T(Y_j)-V_T|\le\sqrt{C(n+1)/T}$。

在 $T=ns$、$s\ge 1$ 时，[所有截面读数与浴热的比较](../../lean/SlabHeat3D/TransitPlaneReadings.lean)给出
\[
 \max_{j<n}\bigl(|J_{ns}(Y_j)-V_{ns}|+|F_{ns}(Y_j)-V_{ns}|\bigr)
 \le K(\nu,g)/\sqrt{s}.
\]
这里使用原二阶矩 \(F\)。即使尺寸、截面及非线性强度随序列改变，只要 \(s\to\infty\) 且最终 \(0\le\epsilon\le1\)，这个误差仍趋零。该定理保留每块板自己的 \(V_{ns}\)。它的极限是否等于预定动理学电导，仍须对原浴热另行证明。

在穿越时间单位下，[原浴热的三角公式](../../lean/SlabHeat3D/TransitTriangle.lean)使用 $B=\sqrt{n/M^2}\,\sigma$ 和真实时长 $nr$ 的转移期望。对原 Gibbs 板以及各阶导数至多按多项式增长的光滑测试 $f$，[端面源的耗散界](../../lean/SlabHeat3D/TransitSourceCost.lean)给出 $2\langle B,f\rangle_\mu^2\le\langle f,-nL_0f\rangle_\mu$。这里包括未截断的多项式测试。对传播函数的耗散积分以及跨尺寸的碰撞算子识别尚未验证。

[真实 Gibbs 多项式的分次与第一次四次耦合](GIBBS_POLYNOMIAL_GRADES.md)给出真实生成元的分次带宽、原残差的最后可达阶和二次至四次的带符号配对。对原热源，\(\|B\|_2^2=n\)，其第一次上升中的原多项式是带号端面和 \(\sqrt{n/M^2}\sum_i\eta_i p_iq_i^3\)。这里尚未估计四阶传播或跨尺寸有效逆。

[Hartree 能量坐标和有限板四阶返回](HARTREE_TENSOR_RETURN.md)从原自由端与横向周期弹簧构造自洽刚度，核对 \(\Pi_4 K O_2=-n\varepsilon O_4R_2\) 的符号和归一化，并构造 \(D_n=\int_0^n R_2^*e^{u C_4}R_2\,du\)。四阶系数能量的导数等于两个端面在四个张量位置的负耗散。逐时收缩给出含因子 \(n\) 的初等界。

[位置协方差与横向模](POSITION_COVARIANCE_RETURN.md)将含 \(n\) 的估计改进为 \(48\nu^{-4}\|X\|_2\|Y\|_2\int_0^n m(t)\,dt\)，其中 \(m(t)\) 是原坐标 \(E^{qq}(t)H_*^{-1}\) 的最大绝对矩阵元。证明保留同位置配对和三项交叉配对。源码还给出自由端法向链对每个横向模的方程、初始 Green 列及 \(M^2\) 归一化的重建。对 \(m(t)\) 的跨尺寸色散估计见下文，真实 Gibbs 有效逆仍开放。

[自由端 Hartree 质量与截短传播](HARTREE_BOUNDARY_LAYER.md)证明第四轮式 (28)，并在原端面摩擦下控制整个位置协方差的截断误差。取规定半径后，误差在每个固定穿越时间窗为尺寸一致的 \(O(\varepsilon(1+t)^{-2})\)。

[位置读数的预解式与两端反射](REFLECTED_NORMAL_RESOLVENT.md)在整个右半平面给出原 Hartree 读数的 Laplace 变换，并将截短板的每个格点读数写成两个镜面解的乘积，保留单面质量、两端阻尼和全部横向模。[单面分母与有限次反射](UNIFORM_MIRROR_SCATTERING.md)给出了尺寸一致下界，并在原归一化的每对格点上控制了静态与竖线截断误差。[右线反演与谱带边界值](TIME_INVERSION_AND_BANDS.md)把有限次反射接回未截短的 Hartree 位置读数，在每个固定穿越窗上误差随板厚指数下降。零频小圆精确抵消静态项。[共同选参定理](../../lean/SlabHeat3D/JointMirrorContour.lean)已将两条反演线置于同一条带内。左线项与截断误差都满足 (26) 的时间权重。[两条水平边](../../lean/SlabHeat3D/HorizontalMirrorEdges.lean)的积分在固定板上趋零。[从割线到式 (34) 的整圆积分](SLIT_TO_CIRCLE.md)已在原格点上恢复两种时间符号、角度归一化和有限往返相位。未截短 Hartree 读数与该积分之差乘以式 (26) 的时间权重后一致有界。

[四条路径与振幅导数](ANGULAR_PATHS.md)已在所有格点对上分离传播长度。两个时间符号的完整振幅在三个角上分别周期，任意复方向都有尺寸一致的各阶柯西界。该结论与未截短位置误差使用同一个耦合区间。

[从有限横模到连续三维积分](TRANSVERSE_IMAGES.md)已完成横向周期化。在固定穿越窗和板厚对横周期之比有上界时，只需保留固定有限个像，横向截断误差随横周期指数下降。未截短位置读数与这些连续积分之和的差满足 (26) 的时间权重。

[常振幅核与原板的无条件比较](SCALAR_DISPERSION.md)已去掉随板厚变化的振幅，合并两个时间符号，并证明任一频率分量超出固定速度盒时的指数衰减。盒内常振幅核已在下述周期拼接中处理。

[秩一驻点的局部解析换元](CORNER_SPLITTING.md)已从实际色散相位分离出一个负平方，算出剩余二元相位的三次项，并给出对附近质量、速度、自由角及全部单位方向同时成立的三阶导数估计。局部积分见下文的三角度证明。

[移动中心与小梯度积分](PLANAR_SUBLEVEL.md)已对真实消元相位证明中心方块及外环带小梯度部分的二维衰减。补集保留在定理中，尚需大梯度分部积分、内区退化分析和原角度积分的振幅接合。

[秩一相位的完整外区积分](OUTER_INTEGRAL.md)已达到二维所需衰减。中心曲率足够小时，完整局部二维积分也达到该速率。其他移动参数只剩一个已精确缩放的内区积分，其 Hessian 迹一致远离零。

[固定方块上的统一导数下界](FIXED_BOX_TYPE.md)已构造局部法向等值图，证明消元后的四阶修正公式。固定有限覆盖的每一块都可以选定一个导数阶数，在块内任意光滑等值图的整段开区间上得到统一的三阶或四阶下界。仍需将它用于实际振荡积分。

[原法向坐标中的驻点带积分](STRIP_DECAY.md)已证明带复振幅的一维振荡估计。在实际缩放相位的驻点带上，只用振幅一阶导数即可达到二维所需衰减，并已恢复面积因子和原时间尺度。下述整体证明补齐了带宽、非驻点梯度和截断控制。

[秩一消元后的完整二维积分](PLANAR_DECAY.md)已对附近移动质量、速度和所有正时间证明可积性及 $KA t^{-2/3}$ 一致界，并恢复原截断下整个固定方块的估计。横向平方的接合见下文。

[原三角度积分的秩一部分](RANK_ONE_ANGLES.md)已达到 $t^{-7/6}$。对预定正质量区间，Lean 已从带原归一化的标量核中分离全部秩一驻点，统一误差界覆盖所有整数频率。剩余核的光滑振幅在这些驻点附近恒为零，在角度盒各面附近仍为 1。

[秩二消元后的有限阶与一元积分](RIDGE_ORDER.md)已对剩余支撑中的每个驻点构造随质量和速度变化的临界曲线。图上相位在二至六阶中至少有一阶导数一致远离零，带复振幅的一元积分取得 $t^{-1/6}$ 衰减。

[全部驻点附近的三角度积分](STATIONARY_DECAY.md)已在原相位上完成两个横向平方的换元、雅可比和振幅估计。对任意驻点，可先选一个联合邻域，再对其中每个联合 $C^3$ 振幅取得对质量、速度和所有正时间一致的 $C_a t^{-7/6}$ 界。

[原开板式 (26)、四阶返回和三角积分](SLAB_DISPERSION.md)已完成非驻点、联合有限覆盖与周期拼接。在固定穿越时间窗、单位摩擦、键系数 $g=1$、$n\le AM$ 和充分小耦合下，原 Hartree 位置协方差满足尺寸一致的 $(1+t)^{-7/6}$ 界。原四阶返回也得到统一界。第三轮式 (21) 右侧已证为 $O(n^{-1/6})$，其中 $\epsilon^2 n$ 有界。[带号四顶点收缩](SIGNED_CROSS.md)在时差坐标中已接入同一上界，含观测窗与中窗平均。[首轮式 (7) 的原有序积分](ORDERED_CROSS.md)已通过五维保测换元接回，第四轮式 (27) 的两级界和动力学极限下的消失均已证明，也允许任意可测时差截取。[共同高斯律与配对重数](GAUSSIAN_CROSS.md)已从四个中心平方的联合矩分离出 (7)，保留另外五项。[指定布朗驱动上的位置场](BROWNIAN_FIELD.md)已实现共同联合律，并允许先在轨道上积分两个原时间单形。[同浴相空间轨道](REFERENCE_RECORD.md)已证明参考方程、物理初态与上述位置场的对应，并给出真实四次链的精确回返和初态换测度。[首轮式 (5)](MOMENTUM_RESPONSE.md)已从真实初始动量的两次变分和 Gibbs 分部得到，并代回原净热响应。[式 (6) 的有序插入](ORDERED_INSERTION.md)已从真实切向解推出。原净热中窗减去保留其余全部项的中窗，等于 (7) 中窗积分的负值，并在上述穿越尺度趋零。剩余带号合计尚未识别。式 (35) 已覆盖原证明使用的条带振幅族，更一般的统一光滑族仍待核对。
