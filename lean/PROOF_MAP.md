# 三维确定性板的 Lean 证明对照

原文基线为三维仓库的 `649415a362034968b8f010f49ca82fc26bab3c1e`。下表按本次委托的命题编号。六行纸面总图与本分支的机器验证分别维护。固定板先取温差导数和 DC，再沿所有满足 $M\asymp n,\ n\epsilon^2\to\ell>0$ 的序列取极限，最后才取厚板极限。

| 项目 | 原证明与所需接合 | Lean 声明与范围 |
|---|---|---|
| 原对象和①的观测量 | [R1 式 (1)](../ROUND1_CROSSING.md)，[论文模型](../papers/three_dimensional_fourier/sections/model.tex)，[有限记录引理](../papers/three_dimensional_fourier/sections/response.tex) | `Site`、`potential`、`hamiltonian`、`sectionCurrent` 和 `weight` 定义有限板及其未归一 Gibbs 权重。`netDrift_per_area` 给原态逐点漂移，`signedBathHessian_weight` 给温差扩散对权重的逐点作用。`weight_integrable`、`partition_pos` 和 `gibbs_probability` 证明在正钉扎、非负弹簧和四次耦合下该测度可归一且总质量为一。`gibbs_generator_bias_derivative` 从含两面摩擦与扩散的完整微分生成元得出对所有光滑紧支撑测试的弱源公式。`generator_energy` 与 `generator_exp_energy_le` 给撤能量截断所需的生成元估计。完整 (1) 还需平衡过程、反演、热鞅和温差响应。 |
| ① 穿越时间 | [R24 (211)–(227)](../ROUND24_DRESSED.md)，[R25 (228)–(233)](../ROUND25_POSITIVE_WIDTH.md)。依赖确定的四声子算子、带端面传播、真实 Gibbs 分阶、增长阶尾、谐基准与逐时识别。 | 穿越时间收敛尚无 Lean 定理。R24 (212) 采用 [R101 §5](../ROUND101_SLOW_DRIFT.md) 的订正，两端配对之差整体乘 n。 |
| ② 固定正频宽 | [R25 (234)–(235)](../ROUND25_POSITIVE_WIDTH.md)。把逐时结果用正宽核积分，在正宽紧区间一致，并支付两端截断。 | 尚未形式化。 |
| ③ 有限尺寸 NESS | [R26](../ROUND26_FINITE_DC.md) 与 [R50 (829)–(830)、(862)–(867)](../ROUND50_RESONANT_ACTIONS.md)。固定板的可控性、回程、唯一性与温差导数。 | 尚未形式化。 |
| ④ 增长记录的 Fourier 律 | [R56 (1019)–(1021)](../ROUND56_CROSS.md)、[R99 (2460)–(2463)](../ROUND99_DELAYED_HEAT.md) 与论文定理 2.1。包括浴热、任意截面的响应和涨落，还需储能误差。 | 尚未形式化。 |
| ⑤ 动理学厚板系数 | [R27 (251)–(262)](../ROUND27_KINETIC_DC.md) 与[论文接触修正](../papers/three_dimensional_fourier/sections/contact.tex)。依赖三维碰撞不变量、奇部逆矩、边界变分式与两端接触费用。 | 尚未形式化。 |
| ⑥.1 固定尺寸稳态导数 | R50 (867)。真实稳态的截面热流导数等于同一固定板的准备 DC。 | 依赖③，尚未形式化。 |
| ⑥.2 增长观测窗 | R56、R99 (2463)。将比较的早端与指定动力学厚度的读数接合。 | 依赖①④，尚未形式化。 |
| ⑥.3 极晚时间端 | [R94 (2360)、(2386)](../ROUND94_RETURN.md)。将极晚端与固定板 DC 比较，只能排除指定的慢谱区间。 | 尚未形式化。 |
| ⑥.4 高刚度轨迹 | [R95](../ROUND95_COLUMNS.md)、[R96 (2412)](../ROUND96_MIDPOINT.md)。保留源、时钟、出入状态和首出前跨阶读数。 | 尚未形式化。 |
| ⑥.5 同面与储能消去 | [R97 (2430)–(2436)](../ROUND97_PASSAGES.md)、[R98 (2439)–(2440)、(2456)–(2457)](../ROUND98_FACE_RETURN.md)、R99 §4.1。需真实总能量守恒及跨面浴热协方差。 | 尚未形式化。 |
| ⑥.6 时间与频率匹配 | R99 (2468)、(2470)，[R100 (2502)、(2507)](../ROUND100_COMMON_SCALES.md)。控制不匹配时段的总误差，保留匹配时段的带号和。 | 尚未形式化。 |
| ⑥.7 开放入口 | R100 (2502)、(2507) 的匹配项在允许尺寸序列上的累计漂移须趋零。单项界不足以控制累加。后续纸面归约由推导分支维护。 | 不列为已证，不作为前六阶段的输入。 |

上表定位主要命题。各行下尚未移植的纸面证明及递归依赖均未获 Lean 验证。未从一维仓复制任何项目定理。武器库对照为 ARC-3D-001（有限记录净热）及 ARC-3D-003（截面储能），不作为逻辑输入。

首个验证提交为 [`97062ca`](https://github.com/walu7827/three-dimensional-pinned-phi4-fourier/commit/97062ca5ac1177d560dc6bb89c48b20c340e1627)。在干净三维检出，九个锁定依赖各自还原 Git 源码并解压 mathlib 的标准缓存后，`lake build` 和 `lake env lean Audit.lean` 均成功。五个被审计的声明只使用 `propext`、`Classical.choice`、`Quot.sound` 中的公理。该提交覆盖初态、点态热漂移和点态源。

弱源的下一层是归一 Gibbs 下的两次分部积分。`gibbs_bathPerturbation` 同时求和左、右两面，`generator_bias` 保留体内确定性 Hamilton 漂移。测试类为整个相空间上的光滑紧支撑函数，未包含沿真实随机半群传播后可能失去紧支撑的测试。

第二个验证提交为 [`e65be19`](https://github.com/walu7827/three-dimensional-pinned-phi4-fourier/commit/e65be1990174207b4caf9d97065039c60625cdd1)。从独立远端拉取该提交后，在上述干净检出重新构建并核查七个声明通过。精确强度是紧支撑光滑测试上的静态弱源。

**有限时间局部化。** 对两浴温度分别满足 $\theta T_L,\theta T_R\le 1$ 的 $\theta\ge 0$，[能量估计](SlabHeat3D/Energy.lean)给出 $L_d e^{\theta H}\le 2M^2\theta e^{\theta H}$，并验证 $L_dH=2M^2-\sum_{i\in F}p_i^2$（两面分开求和）。它给 R1 (1)、(5) 的有限板局部化提供确定的生成元一侧。下一项是在真实两面 Brownian 驱动下构造停时解，结合初始 Gibbs 指数矩，将此不等式接到停时 Itô 公式和能量上确界尾界，再处理温差导数。这一步仍没有穿越时间的一致常数。

**双浴轨道的局部构造。** [Trajectory.lean](SlabHeat3D/Trajectory.lean) 的 `slab_local_record` 对每个初始状态、每对连续端面驱动记录构造某个正时长上的原积分方程解。`slab_record_unique` 证明在同一观测区间、同一初态与驱动下唯一。证明只对扣除加性驱动的轨道用 Picard–Lindelöf；输入驱动无须可微。两面噪声振幅为各自温度的两倍的平方根。时间下界可以依赖初态及驱动路径。尚未由此构造全时段的适应随机过程，也没有用路径唯一性推出 NESS 唯一性。

**轨道系数与生成元。** [TrajectoryGenerator.lean](SlabHeat3D/TrajectoryGenerator.lean) 证明 `generator_from_slabDrift`，逐坐标展开轨道的一阶漂移，两面的摩擦各求和一次。`generator_from_bath_amplitudes` 在两个温度非负时把二阶系数还原为实际噪声振幅平方的一半，含温度为零的端点。这里得到微分表达式的一致性。要把它用于随机解的期望演化，还须证明该过程满足相应的 Itô 或鞅公式。

**准备态的能量尾。** [PreparedMoment.lean](SlabHeat3D/PreparedMoment.lean) 对任意有限板、正钉扎和非负键与四次势系数，证明每个 $\theta<1$ 下归一 Gibbs 准备态的 $e^{\theta H}$ 可积。对 $0<\theta<1$，`prepared_energy_tail` 给出 $e^{\theta R}\mu(H\ge R)\le\int e^{\theta H}d\mu$。证明直接从含全部相互作用的 Hamiltonian 和 Lebesgue 坐标的有限维高斯支配得到。常数可以随板尺寸变化，该结论只控制初始时刻。

**两个热浴的独立布朗噪声。** [BathNoise.lean](SlabHeat3D/BathNoise.lean) 对 $2M^2$ 个端口取独立标准布朗路径，在同一概率空间上以真实 Gibbs 分布独立抽取初态。`prepared_bathPath_isBrownian` 验证各端口过程的布朗性质，`prepared_ports_independent` 给出整条路径族的独立性，`prepared_initial_indep` 给出初态与整个路径族的独立性。`prepared_sample_local_record` 对该空间中的每个样本构造一个正时间局部原轨道。此存在量词还没有选出可测、适应的全时过程。上游依赖为 [Rémy Degenne 等的布朗运动构造](https://github.com/RemyDegenne/brownian-motion/blob/d21d932245fb2fd561057709afe7bc1513fd98aa/BrownianMotion/Gaussian/BrownianMotion.lean) 和该版本锁定的 Kolmogorov 扩张定理。为复用上游原生锁定组合，三维包改用 Lean 4.29.0 正式版，所有此前的三维证明也在该版本下重编。旧 rc3 与相邻版本上游代码的直接组合曾因缺少 Gaussian/连续性 API 而失败。

**任意有限时窗上的局部化。** [Localization.lean](SlabHeat3D/Localization.lean) 为每个准备样本、每个光滑截断和任意给定的 $T\ge0$ 构造整段截断解。截断只作用于漂移，两个热浴的原始振幅保持不变。`cutoff_original_on_prefix` 证明只要整段前缀停留在内球，其上就满足原方程。`cutoff_consistent` 证明在小截断首次离开内球之前，大截断与它一致，无须另假设大截断轨道的范围。此结果可用于按半径拼接，未排除原方程在有限时间逃出所有内球。

**截断解的可测性与适应性。** [CutoffFlow.lean](SlabHeat3D/CutoffFlow.lean) 用 Grönwall 不等式证明给定时窗内，截断轨道关于初态与驱动在一致距离下 Lipschitz 连续。[AdaptedCutoff.lean](SlabHeat3D/AdaptedCutoff.lean) 把这条路径映射用于原 Gibbs 初态和两面布朗驱动。过滤族在每个时刻由初态和截至该时刻的全部端口读数生成。`preparedCutoff_record` 在每个有限窗逐样本满足截断积分方程；`preparedCutoff_progMeasurable` 证明同一个连续过程渐进可测。常数依赖截断半径、板尺寸和时窗。尚未给出原过程去截断的长时间控制。

**首次到达内球边界。** [ExitTime.lean](SlabHeat3D/ExitTime.lean) 将首次达到或超过截断内半径定义为连续时间的首达时刻；永不到达时取无穷。`cutoffExit_le_iff_prefix` 给出精确事件等价：截至 $T$ 已到达，当且仅当截至 $T$ 的连续轨道上确界范数至少等于该半径。由轨道前缀可测性得到 `cutoffExit_stopping`。每个严格早于该停时的有限窗上，`prepared_original_before_exit` 验证同一适应过程满足未经截断的原积分方程。初态已在球外时停时为零。尚未证明退出半径趋于无穷时有限时间逃逸概率消失。
