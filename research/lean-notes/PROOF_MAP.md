# 三维确定性板的 Lean 证明对照

原文基线为三维仓库的 `649415a362034968b8f010f49ca82fc26bab3c1e`。下表按本次委托的命题编号。六行纸面总图与本分支的机器验证分别维护。固定板先取温差导数和 DC，再沿所有满足 $M\asymp n,\ n\epsilon^2\to\ell>0$ 的序列取极限，最后才取厚板极限。

## 从原稳态 Fourier 结论倒推

**只做下列纸面证明实际调用的步骤及其依赖。** 六行和 ARC 卡供定位。旧记录和已验证的推广保留，以下表决定后续工作。原板取纸面的单位参数，先逐板取温差导数和 DC，再沿所有 $M\asymp n,\ n\epsilon^2\to\ell>0$ 的序列识别同一个 $G_\ell$，最后证明 $\ell G_\ell\to K_{3,11}=\langle v,A_-^{-1}v\rangle\in(0,\infty)$。预定 $A_3$、原浴、真实电流和面积 $M^2$ 均保留。

**保留的路径。** 用 R50 (867) 识别每板稳态导数 $G$。R100 (2502) 将 $G-g_p$ 化为一个带号匹配积分加趋零误差。R99 (2461) 给 $g_p\to G_\ell$，R27 (262) 给厚板首项。**唯一留给⑥.7的纸面问题是该匹配积分沿每条允许序列趋零。** 本次须验证归约及此前全部真实依赖，不能假定该积分消失。以下是调用关系的核对，尚未机器验证整条链。

**移出必做范围。** ②不单列所有正宽紧区间的统一推广。④不扩展全截面、涨落或全部增长窗。⑤不求高阶接触展开。⑥不并做 R95–97 的首出与反馈归约、R94 (2386) 的额外谱删除、R99 的几何窗求和、R100 §4 和 (2507) 的分离阶改写及后续等价读数。原式实际引用的基础估计仍保留。

| 下游使用处 | 所需纸面输入和强度 |
|---|---|
| 稳态目标的两个端点 | [R50 (867)](../rounds/ROUND50_RESONANT_ACTIONS.md#L412-L420) 需真实有限板 NESS、唯一性、温差导数与同板准备 DC 的等式。保留稳态截面与浴热的守恒识别。[R27 (261)–(262)](../rounds/ROUND27_KINETIC_DC.md#L141-L165) 只需有限正的奇部逆矩、变分上下界和两面有界费用。 |
| [R100 (2499)–(2502)](../rounds/ROUND100_COMMON_SCALES.md#L129-L162) | 用 (2493) 的跨面正弦积分、(2487)、(2490) 的端带绝对误差及原带号核。在 $J=1+\log(q'/a')$ 下总误差为 $O(k^{-1/2}+J^{-1})+O_m(n^{-m})$。保留 $W(t)-W(1/r)$ 的整个积分。 |
| [R100 (2484)–(2493)](../rounds/ROUND100_COMMON_SCALES.md#L15-L88) | 需要 [R31 (309)](../rounds/ROUND31_LOW_FREQUENCY.md) 的逐板可积性、耗散与虚轴边值、扇形积分。早端用 [R99 (2460)–(2462)](../rounds/ROUND99_DELAYED_HEAT.md#L15-L46) 的原多项式 $Kp=B+w$、$\|p\|\le C$、$\|w\|\le C\delta$ 和 $g_p\to G_\ell$，取 $q=k\delta^2$。晚端用 [R94 (2360)–(2361)](../rounds/ROUND94_RETURN.md#L15-L40) 对指定源的低宽平方积分和零宽范数，取 $a=n/T_{\rm dc}$，须足够支付对数段数。保留 R94 自身所用的轨道控制。 |
| (2493) 和 (2500) 中的跨面项 | [R98 (2438)](../rounds/ROUND98_FACE_RETURN.md#L15-L25)、[储能界](../rounds/ROUND98_FACE_RETURN.md#L183) 和 [R99 (2464)](../rounds/ROUND99_DELAYED_HEAT.md#L57-L66) 给镜像、共同储能消去、$(tW(t))''=n c_{LR}(nt)$ 与 $|W|\le1/2$。不要求延迟窗的另一套分解。 |
| R99 (2461) 中的试探与极限 | 保留 [R56 §§2–5](../rounds/ROUND56_CROSS.md#L56-L241) 和 R99 重选参数所用的 R44、R46 等估计，含全部升降和交叉。[R42 (556)、(567)](../rounds/ROUND42_SLOW_RESPONSE.md#L199-L301) 识别二次有效矩阵。固定 $t>0$ 先令尺寸增长，误差至多 $C\sqrt t$，再令 $t\downarrow0$。此处只用定性极限。 |
| R42 (567) 的正宽读数 | [R25 (233)–(235)](../rounds/ROUND25_POSITIVE_WIDTH.md#L80-L106) 需 $G_n(t/n)\to G_\ell^{\rm kin}(t/\ell)$。故保留 $\alpha_n=t/(n\epsilon^2)\to t/\ell>0$ 时的局部控制和积分两端截断。只证明固定 $\alpha$ 而遗漏移动参数会留下缺口。[R27 (259)](../rounds/ROUND27_KINETIC_DC.md#L101-L130) 仍需动理学正实轴识别及其零宽极限。 |
| R25 所用的真实净热 | 从 [R21 (190)](../rounds/ROUND21_MACRO_DENSITY.md#L133-L146) 的必要输入沿 [R22](../rounds/ROUND22_LOCAL_CONTACTS.md)、[R23 (210)](../rounds/ROUND23_ONE_LEG.md#L126-L146)、[R24 (211)–(227)](../rounds/ROUND24_DRESSED.md) 消去真实六阶读数。保留 (119)、(128)、(146)、(154) 和撤去合并测试的次序、谐基准与端面输运。R24 §8 直接回代原配对，不另要求一切弱极限推论。 |

## 本轮按六阶段核对

每轮沿用下表，逐行标明变化、对应原式、机器已证范围和余项。**纸面与 Lean 的界线。** 所选纸面证明给出①至⑤及⑥中通往 (2502) 的归约。表中“待证”指尚需在 Lean 中验证。⑥.4 未被调用，⑥.7 在纸面上仍开放。

①供②，②参与④的试探极限。③供⑥.1，④供⑥.2。⑥.6 将固定厚度接合归约到⑥.7，⑤给随后厚板极限的首项。

**本轮变化为①，与 [M5](MINIMAL_PROOF_SET.md) 共用一次证明。** [r25_233](../../lean/SlabHeat3D/Crossing233.lean#L30) 完成原浴热的穿越时间响应。对每个 $0<u<v$，收敛在 $[u,v]$ 上一致。下一项是②的移动正宽极限，⑥.7 仍开放。

| 总图 | 本轮变化与已验证范围 | 在所选证明中还缺什么 |
|---|---|---|
| ① 穿越时间 | **完成** [(231) 两个体积符号](../../lean/SlabHeat3D/Crossing231Symbols.lean#L25)、[(232) 谐板极限](../../lean/SlabHeat3D/Crossing232Limit.lean#L31) 与 [(233) 原热响应](../../lean/SlabHeat3D/Crossing233.lean#L30)。 | 本行所选路径无未证输入。正宽、增长记录、固定板 DC 均在后续各行。 |
| ② 正频宽 | 未变，尚未验证所需极限。 | R25 (234)–(235) 在移动正宽下的极限、两端截断及其在 (567) 的使用。 |
| ③ 逐板稳态 | 未变，已证有限时响应与等温 Gibbs 定态。异温逐板稳态待证。 | 可控性、高能回程、唯一 NESS、温差导数与同板 DC。 |
| ④ 增长记录 | 未变，已证有限窗截面与浴热的比较。 | (2461) 所需原板试探、残差和 $g_p\to G_\ell$。 |
| ⑤ 厚板首项 | 未变，已由①得到 (251) 中对角损失 $2\lambda$ 的严格正下界。 | 交叉紧性与 (252) 的算子识别、碰撞不变量、奇部逆矩、边界变分、(259) 与 (261)–(262)。 |
| ⑥ 逐板 DC 与固定厚度接合 | 未变，已有有限记录恒等式，整条归约待证。 | 本次终点是 R100 (2502)，分项如下。 |
| ⑥.1 固定尺寸 | 未变，待证 | 由③接 (867)。 |
| ⑥.2 早端 | 未变，待证 | 由④接 (2487) 与外弧。 |
| ⑥.3 极晚端 | 未变，待证 | (2360)–(2361) 所需部分接 (2488)–(2490) 与内弧。 |
| ⑥.4 高刚度历史分支 | 未变，移出队列 | 所选证明未调用 R95–96 的独立归约。R94 必需部分归⑥.3。 |
| ⑥.5 跨面与储能 | 未变，待证 | 共同储能消去和完整跨面界。 |
| ⑥.6 时间与频率 | 未变，待证 | (2493)、(2499)–(2502) 的匹配带归约与总误差。 |
| ⑥.7 累计漂移 | 未变，纸面开放，超出本次范围 | 证明 (2502) 整个带号积分趋零。 |

### M5 / ① 完成 R25 (231)–(233)

- 当前目标为[命题 4.2 的式 (17)](../../papers/three_dimensional_fourier/sections/microscopic.tex#L113-L123)，即 [R25 (233)](../rounds/ROUND25_POSITIVE_WIDTH.md#L81-L87)，供 M6／② 的 Laplace 积分使用。
- 原关口为 (231) 的两个实际 Hessian 期望。两者必须来自同一个有限时间协方差，时间 $T=\tau/\epsilon^2$，体积 $(n+1)M^2$。
- [wave_limit231](../../lean/SlabHeat3D/Crossing231Wave.lean) 复用 R6 (46)–(50) 的零时刻波包，先保留实际频率和整体相位，再取得位置振幅 $1/(\sqrt2\Omega)$。[storage_symbol231](../../lean/SlabHeat3D/Crossing231Storage.lean) 用包集中与层权冻结，显式控制 $r/n$ 和 $r/(n+1)$ 之差。能量坐标下未加权 Hessian 给单位。
- [edge231](../../lean/SlabHeat3D/Crossing231Edge.lean) 去掉末层并计算法向一步平移。代入[对称键流](../../lean/SlabHeat3D/Crossing231Current.lean)及[两极化](../../lean/SlabHeat3D/Crossing231Speed.lean)，恢复 $s\sin(k_1)/\Omega$。[symbols231](../../lean/SlabHeat3D/Crossing231Symbols.lean#L25) 给出两个几乎处处极限，代入 [physical232](../../lean/SlabHeat3D/Crossing232Physical.lean)。
- [r25_232](../../lean/SlabHeat3D/Crossing232Limit.lean#L31) 仅在有限前缀外用 $3\epsilon<\nu^4$。序列只需非负耦合、$n\epsilon^2\to\ell>0$ 和最终 $n\le D M$，包括原文的全部允许序列。预定右端采用 [Duhamel 解](../../lean/SlabHeat3D/PrescribedTimeTest.lean#L23) 与原带号出射权。限制到观察时刻时，由共同的逐时极限识别同一读数。
- [r25_233](../../lean/SlabHeat3D/Crossing233.lean#L30) 已消除谐基准前提。[原物理陈述](../../lean/PhysicalStatementChecks.lean#L13810) 在单位参数下展开 Gibbs 初态、两端布朗浴、原热记录、零温差导数和 $M^2 T$。当前结论只涉及正动力学时间的紧区间，不能取逐板无限时间极限。

**本地验证。** Lean 4.29.0 下整包构建、联合公理审计、物理陈述及端面温差检查通过。单独展开并复核 (233) 的陈述，`#print axioms SlabHeat3D.r25_233` 与全清单联合审计均只出现 `propext`、`Classical.choice`、`Quot.sound`。用 `leanchecker` 在各自导入环境重放 `Crossing231Symbols`、`Crossing232Physical`、`Crossing232Limit` 和 `Crossing233`，均通过。未运行托管 CI。

### M5 / ① R25 (229) 与 (230) 的精确连接

- 目标为 R25 (232) 左端的谐板读数，供 (233) 使用。
- 原关口为[能量恒等式](../rounds/ROUND25_POSITIVE_WIDTH.md#L15-L35)在层依赖 Hartree 刚度下的温差导数。只用谐板，真实板按 (227) 接入。
- [work229](../../lean/SlabHeat3D/Crossing229Storage.lean) 平分每根弹簧，横向键抵消。[energy_deriv229](../../lean/SlabHeat3D/Crossing229Derivative.lean) 给出两端耗散与总流项。
- [harmonic_balance229](../../lean/SlabHeat3D/Crossing229Balance.lean) 对带号端面脉冲求和后积分。[trace229](../../lean/SlabHeat3D/Crossing229Trace.lean) 用两槽速度反转得到 (230) 的有限时间归一迹。
- [两个矩阵](../../lean/SlabHeat3D/Crossing229Matrices.lean) 保留层权之差的完整修正。[原坐标检验](../../lean/SlabHeat3D/Crossing229Physical.lean) 用原对称键流和自洽层势，没有丢掉储能或取长时极限。
- [harmonic_trace229](../../lean/SlabHeat3D/Crossing229Physical.lean) 对任意正时间实现 (229)。系数为 $(n+1)/T$ 和 $(n+1)/(nT)$，两迹均含 $1/(2(n+1)M^2)$。[(231) 的两矩阵界](../../lean/SlabHeat3D/Crossing231Uniform.lean) 只依赖固定钉扎参数。用 [局部键界](../../lean/SlabHeat3D/Crossing231Local.lean) 控制法向和与差，正反向能量坐标控制位置和刚度。波包符号见上节。

### M5 / ① R25 §2 两个体积读数

- 目标为[英文附录的谐板热流与逐时恢复](../../papers/three_dimensional_fourier/sections/crossing.tex#L336)，供 (cross) 使用。
- 原关口为[(229)–(232)](../rounds/ROUND25_POSITIVE_WIDTH.md#L23-L71) 的谐基准。单射线收敛需要在同一帧上积分。
- [volume_pair231](../../lean/SlabHeat3D/Crossing231Polar.lean) 排除掠射与端点碰壁的零测集合，使用有限时间矩阵界、两极化与法向反射保测得到归一迹极限。
- [volume_bath232](../../lean/SlabHeat3D/Crossing232Volume.lean) 分别使用 $(n+1)\epsilon^2\to\ell$、$(n+1)/n\to 1$ 和总流的时间支配收敛。两个实际矩阵的符号已代入。
- [free_bath232](../../lean/SlabHeat3D/Crossing232Free.lean) 沿逆行特征逐段积分，保留反射与碰壁注入。它证明 (232) 末等号，不涉及 DC。
- (229) 的两项精确配对见上节。两个对角符号已完成 (232) 的首个等号。

### M5 / ① R25 的谐板波包和原响应

- 目标是附录 A 的 (cross)，即 (233)，供 M6 与完整路线②使用。按 [R25 §3](../rounds/ROUND25_POSITIVE_WIDTH.md#L58-L87) 先恢复积分再识别逐时极限。
- [tent_gap233](../../lean/SlabHeat3D/Crossing233Read.lean#L46) 由 R1 (1) 和面投影恢复 $V^H-V$。面积因子见 [harmonic_face233](../../lean/SlabHeat3D/Crossing233Trace.lean)。真实响应保留两面热浴与固定平衡初态。
- [fixed_gap233](../../lean/SlabHeat3D/Crossing233Fixed.lean#L25) 取 (227) 的 $\alpha=1$，以 (44) 控制谐板，原板用 $0\le V\le1/2$，端点从 $n\varepsilon^2(\delta,B)$ 移到 $(u,\ell B)$。定理不含谐基准收敛假设。
- [提取连续极限](../../lean/SlabHeat3D/Crossing233Compact.lean#L18)使用原热增量的平方根模量。[子窗唯一性](../../lean/SlabHeat3D/Crossing233Identify.lean)对下限求导，在两端用连续性。固定同一 $B$ 保持预定响应不变。[r25_233_of_232](../../lean/SlabHeat3D/Crossing233Physical.lean#L39) 所需的 (232) 已由 r25_232 提供。
- (230) 右端的[有限时间矩阵](../../lean/SlabHeat3D/Crossing230Matrix.lean)及[速度反转](../../lean/SlabHeat3D/Crossing230Reversal.lean#L24)均有 $1/2$ 界。按 (47)–(50) 在同一开间隙中允许观察时刻移动，保留截止时刻前的所有碰壁，撤掉窗外误差。[covariance_packet230](../../lean/SlabHeat3D/Crossing230Frame.lean#L31) 对两极化的周期波包给出位置 $\ell X$、时间 $\tau$ 的反向特征值 zeroCollisionStep。这里使用每块板在 Hartree 定义域内的序列，物理极限只需最终成立，需在迹极限中消去有限前缀。
- (229)–(232) 使用相同的 $M^2$ 与 $(n+1)M^2$ 归一。帧积分与两项实际测试均已验证。③、⑥与论文 A 线分开，⑥.7 仍开放。

### ① R24 §8 代回 (227) 与 R25 §3 平稳增量

- 当前目标是原热流 (233)，供 (234)–(235) 在移动正宽下调用。未改变 R100 (2502) 或⑥.7。
- 原关口是 [R23 (210)](../../lean/SlabHeat3D/Top210Physical.lean#L48) 误差积分外的绝对值。单个频率的 (211) 还不能消去整个返回。
- [固定层](../../lean/SlabHeat3D/Return227Layer.lean#L27) 按 (211) 恢复纯相位与完整单腿和，两种系数分别用 mean_eq211、diagonal_eq211。再用[线性性](../../lean/SlabHeat3D/Return227Linear.lean#L21)恢复同一合并输入，按 (111) 的可积时钟控制[全部频率](../../lean/SlabHeat3D/Return227Total.lean#L26)。
- [sixth227](../../lean/SlabHeat3D/Return227Total.lean#L72) 固定列表和足够大的 L，沿板序列用支配收敛，再按 (210) 撤 L。[list227](../../lean/SlabHeat3D/Return227Physical.lean#L28) 在 U=0 重用 source190_exact 和 return190，对应 (146)、(154)、(128)、(119)，保留 $\epsilon^2(n+1)$。最后才撤列表逼近。
- [r24_227](../../lean/SlabHeat3D/Return227Physical.lean#L61) 内部选取已构造的单位波包，不需要额外假设。左侧是面积归一的谐板减真实板的中窗读数，右侧为预定碰撞算子和端面读数之差。强度为每个固定正中窗。单独的谐读数仍待识别。
- [heat_increment233](../../lean/SlabHeat3D/Crossing233Increment.lean#L22) 按真实平衡重启定律证明原浴热增量的二阶矩等式。[flux233_modulus](../../lean/SlabHeat3D/Crossing233Scale.lean#L45) 用有限时温差导数及涨落等式给出任意 $c>0$ 下 $|\sqrt{t V_{ct}}-\sqrt{s V_{cs}}|\le\sqrt{|t-s|/2}$。随后取 $c=1/\epsilon^2$。不交换板极限与无限时间极限。

<details>
<summary>① 此前各式与机器证据</summary>

[R23 (208) 后的正最小值](../../lean/SlabHeat3D/Pos208Minimum.lean#L34)供⑤使用。所选推导没有调用 (209)，该辅助估计未形式化。

已证 [(208) 的测度等式](../../lean/SlabHeat3D/Loss208Measure.lean#L18)、[逐点非负](../../lean/SlabHeat3D/Loss208Density.lean#L73)和[对角损失系数](../../lean/SlabHeat3D/Loss208Diagonal.lean#L28)。此前已证 [(210) 完整极限](../../lean/SlabHeat3D/Top210Physical.lean#L48)，含[最后一次下降](../../lean/SlabHeat3D/Top210Sum.lean#L24)和[末层积分界](../../lean/SlabHeat3D/Top210Integral.lean#L26)。此前已证 [(206) 两个同极化块](../../lean/SlabHeat3D/Polar206Diagonal.lean#L63)、[两种作用次序](../../lean/SlabHeat3D/Polar207Transfer.lean#L20)、[(207) 分离输入和合并输入](../../lean/SlabHeat3D/Polar207Physical.lean#L25)及 [(210) 固定保留层的积分替换](../../lean/SlabHeat3D/Polar207Retained.lean#L29)。此前已证完整 (205)，含[原 Haar 公式](../../lean/SlabHeat3D/Haar205Physical.lean#L25)、[紧时间一致采样](../../lean/SlabHeat3D/Haar205Sample.lean#L63)、[无限晶格尾项](../../lean/SlabHeat3D/Haar205Return.lean#L57)及代回[两个分离输入](../../lean/SlabHeat3D/Haar205Physical.lean#L41)和[原权合并输入](../../lean/SlabHeat3D/Haar205Physical.lean#L56)。此前已证[两个分离输入](../../lean/SlabHeat3D/Bulk205Physical.lean#L26)和[合并输入](../../lean/SlabHeat3D/Bulk205Physical.lean#L43)上的短时周期比较、[有限网格公式](../../lean/SlabHeat3D/Bulk205Symbol.lean#L42)及[未先作用乘子时的漂移替换](../../lean/SlabHeat3D/Bulk205Board.lean#L20)。此前已证 [(204) 的两项分离输入](../../lean/SlabHeat3D/Band204Physical.lean#L42)和[原权合并输入](../../lean/SlabHeat3D/Band204Physical.lean#L58)。此前已证 [(202) 的单腿伴随替换](../../lean/SlabHeat3D/Leg202Physical.lean#L26)、[静态矩阵的算子余项](../../lean/SlabHeat3D/Local203Static.lean#L31)和 [(203) 代入真实配对的固定层极限](../../lean/SlabHeat3D/Local203Physical.lean#L29)。此前已证 [(201) 的两端界](../../lean/SlabHeat3D/Invar201Physical.lean#L26)、[合并输入的支配](../../lean/SlabHeat3D/Invar201Physical.lean#L51)和[固定有界时间推论](../../lean/SlabHeat3D/Invar201Board.lean#L34)。此前已证 [(199) 的原系数与真实源配对](../../lean/SlabHeat3D/Join199Layer.lean#L27)、[固定层误差](../../lean/SlabHeat3D/Join199Fixed.lean#L41)和 [(200) 的迭代极限](../../lean/SlabHeat3D/Join199Physical.lean#L28)。此前已证[完整 (196)](../../lean/SlabHeat3D/Near196Physical.lean#L29)和[恢复原系数的频率积分](../../lean/SlabHeat3D/Near196Integral.lean#L27)。此前已证[一次真实平均](../../lean/SlabHeat3D/Avg196Source.lean#L28)、[三腿谐平均](../../lean/SlabHeat3D/Avg196Triple.lean#L50)及[有界权固定偏移极限](../../lean/SlabHeat3D/Avg196Physical.lean#L95)。此前已证[完整 (194)](../../lean/SlabHeat3D/Slice194Result.lean#L30)，含[求导后的投影](../../lean/SlabHeat3D/Slice194Lower.lean#L27)、[梯度交叉](../../lean/SlabHeat3D/Slice194CrossPhysical.lean#L28)及[逆 Gram](../../lean/SlabHeat3D/Slice194Inverse.lean#L34)。已有[投影、梯度和正交 Gram 修正](../../lean/SlabHeat3D/Proj194Physical.lean#L30)，已[代回谐漂移项](../../lean/SlabHeat3D/Proj194Result.lean#L30)。此前已证[纯同阶二阶展开](../../lean/SlabHeat3D/Multi194Result.lean#L26)与[低次跨 Gram 小量](../../lean/SlabHeat3D/Multi194Result.lean#L60)。已有[全二点贡献和负号](../../lean/SlabHeat3D/Pair194Physical.lean#L26)。此前已证[分离读取](../../lean/SlabHeat3D/Sep194Physical.lean#L32)、[跨槽判别](../../lean/SlabHeat3D/Sep194Split.lean#L23)和[一阶乘积消去](../../lean/SlabHeat3D/Sep194Gram.lean#L29)。已证 [(195) 的真实下降和二阶小量](../../lean/SlabHeat3D/Down195Physical.lean#L28)。已有 [(198) 的真实投影极限](../../lean/SlabHeat3D/Cross198Physical.lean#L40)及[频率支配](../../lean/SlabHeat3D/Cross198Dom.lean#L35)。此前已证固定层的 [(197)](../../lean/SlabHeat3D/Matrix197Physical.lean#L27)、[返回核界](../../lean/SlabHeat3D/Matrix197Decay.lean#L23)、[(193) 的偏移界](../../lean/SlabHeat3D/Read193Physical.lean#L34)、[(192) 的两旧腿和晚时截断](../../lean/SlabHeat3D/Read192Old.lean#L25)、R1 (11) 所需情形、R11 (95)、R12 (106)–(107)、R13 (119)、R14 (128)、R17 (148)–(154) 中主线所需的真实右槽步骤、R21 增长阶统一估计和 (188)→(190)、R22 (191) 及 (200) 的带号截断。

</details>

**① 已有机器证明。** 此前已证 R1 (4)、R3 (17)、R5 (37)–(42)、R6 (43)、(46)–(54)、R21 增长阶估计、六次投影、R12 两支逼近、R11 (88)、R13 两类测试 (112)、(113) 射线矩阵与谐源极限、(114) 一次力消去。R13 (115) 第一项已归约到固定短时。第二项完成有限平移冻结，已[撤去两类输入近似](GROWING_CUMULANTS.md#r13-撤去原射线输入近似)。已证 R9 [(77) 的尺寸极限](GROWING_CUMULANTS.md#r9-力配对的尺寸极限)、[(78) 的无限体积分式](GROWING_CUMULANTS.md#r9-两个配对各自的无限体极限)和 [(79) 的两个衰减界](GROWING_CUMULANTS.md#r9-两个衰减界和半轴积分误差)。已证 [(80) 的碰撞识别和强估计](GROWING_CUMULANTS.md#r9-碰撞形式和对角强估计)。已证[逐板对角替换与冻结交换方程](GROWING_CUMULANTS.md#r13-逐板对角替换与冻结交换方程)。已证[实际板漂移和真实详细平衡](GROWING_CUMULANTS.md#r13-实际板漂移和真实详细平衡)，消去两端点与相位项。[消去非线性差并撤去短窗](GROWING_CUMULANTS.md#r13-消去非线性差并撤去短窗)后，已按原权积分，完成 (115)。

## 原式与机器证据

**当前已验证的固定板结论。** 从真实 Gibbs 初态和两面原布朗驱动得到唯一未截断轨道。等温时，任意时刻的边缘律为 Gibbs，任意正时窗的完整连续记录在倒序并翻转动量后同分布。原物理热 $Q_T$ 与积分源 $S_T$ 均平方可积，$\mathbb E_0[Q_TS_T]=0$ 且 $\mathbb E_0 Q_T^2+\mathbb E_0 S_T^2=M^2 T$。这给出 $0\le V_T\le 1/2$ 与真实终点条件源的均方界。原过程的转移期望给出带三角权的完整涨落公式。终点条件源在 Gibbs 空间中唯一表示弱伴随积分，其范数至多为 $\sqrt{M^2 T}$。在两端温度非负的偏置原过程中也已证明热流期望等于原 Itô 漂移的时间积分。原净热在零温差的双侧导数已经与同一 Gibbs 准备下的平衡净热二阶矩相等，归一化分别为 $M^2T$ 与 $2M^2T$。见下方有限记录恒等式。每个实际截面的储能方差至多按格点数线性增长。[截面储能命题](../../lean/SlabHeat3D/UniformPlaneResponse.lean)已同时控制全部截面的温差响应和平衡涨落。穿越次数趋于无穷时，两种截面读数与同一块板的有限时浴热读数之差一致趋零。固定板 DC 及穿越时间极限尚未取得。

| 项目 | 原证明与所需接合 | 对应武器库卡 ARC-3D | Lean 声明与范围 |
|---|---|---|---|
| 原对象和①的观测量 | [R1 式 (1)](../rounds/ROUND1_CROSSING.md)，[论文模型](../../papers/three_dimensional_fourier/sections/model.tex)，[有限记录引理](../../papers/three_dimensional_fourier/sections/response.tex) | [001][arc001]（原净热有限记录恒等式及终点伴随界均已验证） | 原微观轨道、Gibbs 定态性、路径反演、对称浴热、双侧温差导数及完整有限时长公式见 [PhysicalHeatResponse.lean](../../lean/SlabHeat3D/PhysicalHeatResponse.lean)、[SourceCorrelation.lean](../../lean/SlabHeat3D/SourceCorrelation.lean) 和 [EndpointAdjoint.lean](../../lean/SlabHeat3D/EndpointAdjoint.lean)。适用范围为任一固定正时长和正面积的有限板。 |
| ① 穿越时间 | [R24 (211)–(227)](../rounds/ROUND24_DRESSED.md)，[R25 (228)–(233)](../rounds/ROUND25_POSITIVE_WIDTH.md)。依赖确定的四声子算子、带端面传播、真实 Gibbs 分阶、增长阶尾、谐基准与逐时识别。 | [008][arc008]（横向传播），[010][arc010]（损失率），[011][arc011]（分阶尾），[012][arc012]（中窗），[013][arc013]（逐时部分） | [穿越时间单位的原浴热公式](../../lean/SlabHeat3D/TransitTriangle.lean)及[端面耗散代价](../../lean/SlabHeat3D/TransitSourceCost.lean)已用于相互作用 Gibbs 板。[R4 四条路径](ANGULAR_PATHS.md)已给出式 (34) 完整周期振幅的各阶方向导数界。[横向周期化](TRANSVERSE_IMAGES.md)把 (26) 归到固定有限个连续三维积分的色散。[常振幅归约](SCALAR_DISPERSION.md)进一步缩到单符号、有界速度及单侧质量邻域。[式 (26)](SLAB_DISPERSION.md)已在原开板上证明。[带号四顶点收缩](SIGNED_CROSS.md)和[原有序域](ORDERED_CROSS.md)已证明首轮 (7) 的中窗衰减，[四个中心平方](GAUSSIAN_CROSS.md)已给出该项在共同高斯律上的来源和重数。[指定布朗驱动上的位置场](BROWNIAN_FIELD.md)已验证共同联合律与两条时间单形的积分交换。[同浴物理参考轨道](REFERENCE_RECORD.md)已接入相空间方程和归一化初态，得到真实链的回返与初态权重。[原初始动量两次变分与式 (5)](MOMENTUM_RESPONSE.md)已证明并代回式 (1)。[式 (6) 的两次插入](ORDERED_INSERTION.md)已推出，并在原净热中窗中除去 (7)，保留初态差、轨道差、其他配对及完整变分余项。[真实加权源和时间测试](WEIGHTED_SOURCE.md)已证明 R12 (102)、时间权的平方误差界和 R24 (212) 第一式。[生成元分部和端点](GENERATOR_PARTS.md)已按 [R101 §5](../rounds/ROUND101_SLOW_DRIFT.md) 证明 (212) 对可微测试的第二式，并证明 (213) 所需的真实生成元读数消失。[真实分阶与三角系统](GRADED_TOWER.md)已证明逐腿升阶、真实三块分解和 (221) 有限层物理恒等式。[能量张量](ENERGY_SLOT_TOWER.md)已接入 (214)、(221)，并给出任意阶升阶系数界、同点下降主项界和真实 Gram 误差式。[真实分阶与下降范数](SLOT_GRAM_RETURN.md)证明对称表示唯一、动量误差递推和纯动量下降消失，并将一般下降强界归到低阶单侧比较与高阶升阶像配对。[位置试探与混合 Gram](POSITION_GRAM_REDUCTION.md)已将 (173) 投影度量和 (174) 分别等价归约到纯位置最小平方误差，并代回 (176)。[一次位置二阶界](LINEAR_POSITION_GRAM.md)已直接覆盖任意总次数中至多含一个位置标签的输入。[R21 增长阶证明](GROWING_CUMULANTS.md)已验证任意阶分组消去、条件直径界和实际插值的一、二次微分。插值矩及子集乘积和偏导界已验证。自由板图距离加权行和已验证。[R7 辅助流的半轴协方差恒等式](../../lean/SlabHeat3D/StaticCovarianceIdentity.lean)及[梯度界](../../lean/SlabHeat3D/StaticGradientBound.lean)已验证。固定一点后的全坐标绝对和包括至多两个插入点。已取得[单个跨槽累积量块的绝对行列和](../../lean/SlabHeat3D/MixedCumulantRows.lean)。[R15 两槽公式](../../lean/SlabHeat3D/StaticAppell.lean)及[任意两阶之间的算子界](../../lean/SlabHeat3D/RawGramOperator.lean)已验证，后者限原坐标。现已验证[完整两次变分与 Taylor 界](../../lean/SlabHeat3D/RawGramTaylor.lean)，并将一阶项还原为[谐端插入和](../../lean/SlabHeat3D/HarmonicInsertion.lean)。[能量坐标的整块预算](../../lean/SlabHeat3D/DegreeBudget.lean)已包含阶乘、各阶交叉和复系数。[度量与期望](../../lean/SlabHeat3D/DegreeEvaluation.lean)已接到真实多项式。[谐端单位阵](../../lean/SlabHeat3D/SymmetricDegreeGram.lean)、[低阶主块逆](../../lean/SlabHeat3D/PrincipalGramInverse.lean)和[全部低阶 Appell 测试的投影系数与正交式](../../lean/SlabHeat3D/LowDegreeOrthogonality.lean)已验证。以[完整低阶张成](../../lean/SlabHeat3D/AppellFiltration.lean)识别真实正交分阶，并证明[(173) 的统一结论](../../lean/SlabHeat3D/OrthogonalDegreeBudget.lean)及[投影的二阶误差](../../lean/SlabHeat3D/TopGramEstimates.lean)。由[单次插入](../../lean/SlabHeat3D/HarmonicVertexCumulant.lean)与[两槽选腿](../../lean/SlabHeat3D/TwoLegFactor.lean)得到[(174) 的完整估计](../../lean/SlabHeat3D/OrthogonalTwoLegExpansion.lean)。已验证 (175) 前的[真实分部](../../lean/SlabHeat3D/GradeGreen.lean)、[逐腿梯度及低阶差](../../lean/SlabHeat3D/GradeGradientPower.lean)、[正交消去](../../lean/SlabHeat3D/OrthogonalGradient.lean)和[向量余项](../../lean/SlabHeat3D/OrthogonalGradientPower.lean)。由[整块配对](../../lean/SlabHeat3D/DiagonalDriftForm.lean)与[真实对角投影](../../lean/SlabHeat3D/DiagonalCoefficient.lean)得 [(175) 第一行](../../lean/SlabHeat3D/DiagonalDriftFirstLine.lean)。由同一 Gram 逆得[第二行](../../lean/SlabHeat3D/DiagonalDriftSecondLine.lean)，再由[同点两腿读取](../../lean/SlabHeat3D/SameSiteReading.lean)得 [(176) 对角项](../../lean/SlabHeat3D/DiagonalStarComparison.lean)。已将[动量反演](../../lean/SlabHeat3D/GradeReversal.lean)、[三个正交阶](../../lean/SlabHeat3D/ThreeGibbsGrades.lean)、[精确下降系数](../../lean/SlabHeat3D/TrueGradeReturn.lean)和[二阶余项](../../lean/SlabHeat3D/ReturnExpansion.lean)接到[完整 (176)](../../lean/SlabHeat3D/FullGradeComparison.lean)。由[带时间的两腿读取](../../lean/SlabHeat3D/TimedPairMaximum.lean)、[平稳路径投影](../../lean/SlabHeat3D/PathTripleIntegral.lean)和[时间平方界](../../lean/SlabHeat3D/ThreeFreeLabels.lean)得到 [(177)、(183) 的旧腿单项](../../lean/SlabHeat3D/UniformInheritedRead.lean)。接入[新腿估计](../../lean/SlabHeat3D/FreshTimeCost.lean)、[对称升阶](../../lean/SlabHeat3D/RaisedPair.lean)和[逐层预算](../../lean/SlabHeat3D/AllLayerBudget.lean)，得到 [(177)](../../lean/SlabHeat3D/MinimumWindows.lean)、[(183)](../../lean/SlabHeat3D/MacroLayerEstimate.lean) 的系数界及 [(176) 在迭代输入上的误差](../../lean/SlabHeat3D/LayerGradeError.lean)。由[三角分部](../../lean/SlabHeat3D/TriangleGenerator.lean)和[真实源分部](../../lean/SlabHeat3D/SourceReadTime.lean)得到 [(178)](../../lean/SlabHeat3D/LayerSourceIdentity.lean)。证明[频率积分消去末端](../../lean/SlabHeat3D/TerminalCancellation.lean)并得到 [(184)](../../lean/SlabHeat3D/MacroDensitySum.lean)。按[增长阶小量条件](../../lean/SlabHeat3D/DegreeSmallness.lean)和[可求和逐层上界](../../lean/SlabHeat3D/SummableLayerWeights.lean)得到 [(185)](../../lean/SlabHeat3D/PhysicalTailCosts.lean)、[(182)](../../lean/SlabHeat3D/MacroWeightEstimate.lean)和 [(186)](../../lean/SlabHeat3D/SignedTailLimit.lean)。由 [(181) 的积分交换](../../lean/SlabHeat3D/TimeDensityIdentity.lean)、[短段与长段](../../lean/SlabHeat3D/DensityIntervals.lean)、[宏观缩放](../../lean/SlabHeat3D/DensityRescaling.lean)得到 [(187)–(189)](../../lean/SlabHeat3D/MacroDensityConclusion.lean)和[弱极限与有限合并结论](../../lean/SlabHeat3D/MacroDensityLimits.lean)。已证明 [R13 (111) 在二次 Wick 多项式上的积分等式](../../lean/SlabHeat3D/WickHessianIntegral.lean)和 [R15 (130) 的系数恒等式](../../lean/SlabHeat3D/LabelledSixth.lean)，接到 [(181) 的带号密度](../../lean/SlabHeat3D/LabelledDensity.lean)。已验证 [R9 任意阶传播](../../lean/SlabHeat3D/ConditionalWick.lean)及[原谐转移下的两族积分](../../lean/SlabHeat3D/HarmonicQuadraticInput.lean)。已从原力证明[逐时六次谐投影](../../lean/SlabHeat3D/HarmonicSixthProjection.lean)和[积分系数](../../lean/SlabHeat3D/IntegratedSixthProjection.lean)。已证[精确帧](../../lean/SlabHeat3D/SlabPacket.lean)及[连续符号下的体内输入](../../lean/SlabHeat3D/PacketDensityInput.lean)。已证[原包络到周期帧的体内误差](../../lean/SlabHeat3D/PhysicalEnvelope.lean)与[法向平移](../../lean/SlabHeat3D/NormalTranslation.lean)。已证[固定多项式作用和逐点平方极限](../../lean/SlabHeat3D/PacketSymbolLimit.lean)。已证[单元平均与固定多项式极限](../../lean/SlabHeat3D/PolynomialHS.lean)、[R12 投影前量化](../../lean/SlabHeat3D/BranchPolynomial.lean)、[投影后的两支极限](../../lean/SlabHeat3D/ProjectedSymbolLimit.lean)及[R13 原测试替换](../../lean/SlabHeat3D/PhysicalPacketReplacement.lean)。已证 [R6 (46) 的原板代回与反射权重](GROWING_CUMULANTS.md#r6-反射波包)。已证 [(47)、(48) 和原板完整源项趋零](GROWING_CUMULANTS.md#r6-移动包络和完整源项)。已证 [(47) 后的单包及初始能量](GROWING_CUMULANTS.md#r6-单包与能量坐标)。已证 [(48) 后的真实传播比较和 (49) 正向单包](GROWING_CUMULANTS.md#r6-真实传播与端面误差)。已证 [(49) 往返与剩余能量](GROWING_CUMULANTS.md#r6-往返与剩余能量)。已证 [(50) 前的端面局域化、面号和相位替换](GROWING_CUMULANTS.md#r6-碰壁区间和相位)。已证 [(50) 及 (51) 的固定多项式极限](GROWING_CUMULANTS.md#r6-带号向量极限与固定多项式)。已证 [(51) 的矩阵 Fejér 逼近与原板两重极限](GROWING_CUMULANTS.md#r6-矩阵-fejér-逼近)。已证 [(51) 后的量化算子范数界](GROWING_CUMULANTS.md#r6-滑动区间与量化算子)。已证 [刚度平方根与两侧矩阵乘积逼近](GROWING_CUMULANTS.md#r6-刚度平方根与两侧矩阵乘积)。已证 [R5 (39) 的积分识别与 (40) 中两条端面记录的替换](GROWING_CUMULANTS.md#r5-两项收缩中的端面矩阵替换)。已证 [R5 (41)、短时周期比较及 (42) 内积分误差](GROWING_CUMULANTS.md#r5-短时周期比较与内积分误差)。已证 [R3 (17)、(40) 的同频换序与 (42) 四次项外层误差](GROWING_CUMULANTS.md#r5-同频换序与四次项的外层误差)。已证 [R1 (4) 原配对及其代回 (40) 的换元](GROWING_CUMULANTS.md#r1-原配对与中窗换元)。已证 [R5 (37)–(38) 和完整 (42)](GROWING_CUMULANTS.md#r5-带号卷积与完整中窗误差)。已证 [R6 (52) 中的周期乘子与有限平移归约](GROWING_CUMULANTS.md#r6-周期两时乘子与有限平移)。已证 [R6 (52) 对固定平移的局部收缩](GROWING_CUMULANTS.md#r6-固定平移的局部收缩)。已证 [(52) 撤去逼近](GROWING_CUMULANTS.md#r6-撤去局部收缩中的多项式逼近)。已证 [(53) 四腿收缩及余弦形式](GROWING_CUMULANTS.md#r6-四腿收缩)。已证 [半轴积分与二对二归约](GROWING_CUMULANTS.md#r6-半轴时间积分与二对二共振)。已证 [R6 正宽测度的四条单腿边际界](GROWING_CUMULANTS.md#r6-正宽测度的单腿边际)。已证 [弱极限的退化腿排除和混合块秩界](GROWING_CUMULANTS.md#r6-弱极限与临界点的秩)。已证 [带参数 Morse 分裂和临界集包含关系](GROWING_CUMULANTS.md#r6-带参数-morse-分裂)。已证[一致邻域界和临界质量排除](GROWING_CUMULANTS.md#r6-临界质量排除)。已证[正则面识别、振幅恢复和 (54)](GROWING_CUMULANTS.md#r6-正则共振面与式-54)。已证[原板到同一频率平均](GROWING_CUMULANTS.md#r6-第五节的尺寸极限)。已证[两段历史识别和 (43)](GROWING_CUMULANTS.md#r6-式-43-的两段撞击历史)。已证[(113) 固定平移的终点、返回、时间积分和帧比较](../../lean/SlabHeat3D/ReflectedTranslationHS.lean)。已证[撤去逼近和原板上的统一矩阵界](../../lean/SlabHeat3D/SmoothBulkTail.lean)。已证[谐源频率积分至反向累积](../../lean/SlabHeat3D/SourceCumulativeTail.lean)。此前从原时间测试和原微观配对证明[谐源极限](../../lean/SlabHeat3D/HarmonicSourceTail.lean)及[一般测试 (112) 左端](../../lean/SlabHeat3D/WeakSourceLeft.lean)。此前已证[(112) 两类输入的逐时展开](../../lean/SlabHeat3D/PhysicalSourceDuhamel.lean)。此前接通[一般测试的频率配对](../../lean/SlabHeat3D/WeakSourceFrequency.lean)和[端面在 (88) 下的配对](../../lean/SlabHeat3D/FaceSourceFrequency.lean)。此前证明[(88) 的统一界与反演](../../lean/SlabHeat3D/FaceAngularInversion.lean)，并接回[原中窗损失](../../lean/SlabHeat3D/FaceMiddleFrequency.lean)。已证[(114) 并消去一次力项](GROWING_CUMULANTS.md#r13-一次力项消去)。此前在[(115) 中消去二次输入](GROWING_CUMULANTS.md#r13-二次输入的返回)。已得[完整谐二次投影](GROWING_CUMULANTS.md#r13-完整谐二次投影)。已证[整块矩阵时间尾与两种频率积分](GROWING_CUMULANTS.md#r13-整块矩阵的时间尾)。已证[固定短时逐频率的裸周期板逼近](GROWING_CUMULANTS.md#r13-固定短时的周期板逼近)。此前完成[有限平移冻结及真实源下的误差](GROWING_CUMULANTS.md#r13-有限平移冻结)。此前接到 [R9 (77) 冻结二次配对的正支读数](GROWING_CUMULANTS.md#r9-冻结二次配对)。此前[撤去原射线输入近似并消去交叉收缩符号积分](GROWING_CUMULANTS.md#r13-撤去原射线输入近似)。已接通[有限周期板力配对](GROWING_CUMULANTS.md#r9-有限周期板力配对)及其[尺寸极限](GROWING_CUMULANTS.md#r9-力配对的尺寸极限)。碰撞识别后已完成 (115)，证明[输运伴随与全空间弱式](../../lean/SlabHeat3D/PhysicalWeakReturn.lean)，再接到[原对称空间的 (116)](../../lean/SlabHeat3D/PhysicalParityReturn.lean)。已证[原端面权与 (117)](../../lean/SlabHeat3D/PhysicalFaceWeak.lean)。已证[(118) 与二次响应消去](../../lean/SlabHeat3D/PrescribedTimeTest.lean)。已接 [R1 (11) 在 $a=1$ 的原浴读数与中窗目标](../../lean/SlabHeat3D/PrescribedBath.lean)。[R13 (119)](../../lean/SlabHeat3D/MiddleReturnLimit.lean) 已在原次序下合并真实返回。已证 [R11 的体积界](../../lean/SlabHeat3D/EulerVolume.lean)及 [R14 (120) 的单图比较](../../lean/SlabHeat3D/PhysicalGraphComparison.lean)。已将全部中心化分拆接入[固定图协方差比较](../../lean/SlabHeat3D/WickCovarianceBound.lean)。现已接到[两段独立时间和有限和](../../lean/SlabHeat3D/WickSumBounds.lean)，含 $\|P_t^H Z\|_*$ 一致界。已补齐力作用后的全部谐收缩和整块矩阵界，得到[完整 (120)](../../lean/SlabHeat3D/FourthReturnBounds.lean)。已证 [R14 (121) 的短时替换](../../lean/SlabHeat3D/ShortAverage.lean)和[无偏移三条位置腿的原界](../../lean/SlabHeat3D/PositionSourceBound.lean)。已证 [R14 (122) 两种原频率权的消去](../../lean/SlabHeat3D/Return42Inputs.lean)及 [(123) 的四次投影与原式分解](../../lean/SlabHeat3D/Return44Projection.lean)。两类输入已接到 [(124) 所需的有限平移逼近与支配](../../lean/SlabHeat3D/Return44Inputs.lean)，已[删去接缝](../../lean/SlabHeat3D/Return44LocalInputs.lean)、[证明混合分量谐均方界](../../lean/SlabHeat3D/Return44Mean.lean)并[完成 (124)](../../lean/SlabHeat3D/Return44BoundedInterval.lean)。本行现已完成至 [R25 (233)](../../lean/SlabHeat3D/Crossing233.lean#L30)，后续见[六阶段表](#本轮按六阶段核对)。 |
| ② 固定正频宽 | [R25 (234)–(235)](../rounds/ROUND25_POSITIVE_WIDTH.md) 在 R42 (567) 的调用。 | [013][arc013]（正宽部分），[004][arc004]（确定时间权估计） | 须支付移动参数的局部一致性与两端截断。 |
| ③ 有限尺寸 NESS | [R26](../rounds/ROUND26_FINITE_DC.md) 与 [R50 (829)–(830)、(862)–(867)](../rounds/ROUND50_RESONANT_ACTIONS.md)。固定板的可控性、回程、唯一性与温差导数。 | [014][arc014]（逐板时间与 Abel 极限），[015][arc015]（准备直流），[021][arc021]（高能返回），[022][arc022]（稳态唯一与导数） | 已证有限时响应和等温定态。异温 NESS 与逐板稳态导数仍待证。 |
| ④ 增长记录的 Fourier 律 | [R56 §§2–5](../rounds/ROUND56_CROSS.md)、[R99 (2461)](../rounds/ROUND99_DELAYED_HEAT.md)。只取进入 R100 的原板多项式及界。 | [003][arc003]（浴热与截面流的储能差），[026][arc026]（有限窗误差），[027][arc027]（穿越次数增长），[028][arc028]（厚板推论），[071][arc071]（扩大观测窗） | (2461) 未验证。以下已证比较保留为历史结果。 [原截面响应与涨落](../../lean/SlabHeat3D/UniformPlaneResponse.lean)均已验证。[任意穿越次数增长的时窗](../../lean/SlabHeat3D/TransitPlaneReadings.lean)上，原截面响应和未开方二阶矩对浴热读数的最大误差趋零。浴热到指定动理学电导的识别仍开放。 |
| ⑤ 动理学厚板系数 | [R27 (251)–(259)、(261)–(262)](../rounds/ROUND27_KINETIC_DC.md)。保留奇部逆矩、边界变分及两面有界费用。 | [016][arc016]（碰撞核与逆矩），[017][arc017]（边界变分式），[018][arc018]（厚板首项及有界接触费用） | 尚未形式化。论文定理 2.2 的进一步接触展开只作索引。 |
| ⑥.1 固定尺寸稳态导数 | R50 (867)。真实稳态的截面热流导数等于同一固定板的准备 DC。 | [015][arc015]（准备直流），[022][arc022]（固定板导数，同③） | 依赖③，尚未形式化。 |
| ⑥.2 增长观测窗 | R99 (2461) 给 R100 (2487)、(2492) 的早端。 | [027][arc027]（增长时窗），[071][arc071]（扩展上限，同④） | 依赖④，尚未形式化。 |
| ⑥.3 极晚时间端 | [R94 (2360)–(2361)](../rounds/ROUND94_RETURN.md) 对 R100 (2488) 的输入。 | [063][arc063]（指定净热与逐板 DC） | 尚未形式化。 |
| ⑥.4 高刚度轨迹 | [R95](../rounds/ROUND95_COLUMNS.md)、[R96](../rounds/ROUND96_MIDPOINT.md) 的另一归约。 | [065][arc065]（稀有时段的时钟误差），[066][arc066]（返入夹逼），[067][arc067]（首出前的分离源） | 历史索引，移出队列。 |
| ⑥.5 同面与储能消去 | [R98 (2438) 及 §4](../rounds/ROUND98_FACE_RETURN.md)、R99 (2464) 和 R100 (2493) 的共同储能与跨面界。 | [068][arc068]（直接浴面项），[069][arc069]（浴面局部源），[070][arc070]（跨面相关与储能） | 尚未形式化。 |
| ⑥.6 时间与频率匹配 | [R100 (2484)–(2493)、(2499)–(2502)](../rounds/ROUND100_COMMON_SCALES.md)。两端及不匹配区间误差合计趋零。 | [072][arc072]（分离时段），[073][arc073]（正弦响应），[074][arc074]（频率与等待匹配） | 尚未形式化。 |
| ⑥.7 开放入口 | R100 (2502) 中匹配带的累计漂移。后续改写只作索引。 | [019][arc019]（充要比较），[075][arc075]（局部平坦度的边界），[084][arc084]（远隔双块），[096][arc096]（内点速度的等价读数） | 纸面开放，本次止于 (2502) 的归约。 |

表中卡号链接到武器库的固定版本。按本表的⑥.1–⑥.7读子项。根 README 的简表把⑥.2与⑥.3合在“固定比较的两端”，把⑥.4、⑥.5分别称为“轨迹部分”和“可测的热源”，把⑥.6及⑥.7放在“很晚的热流总量”中。⑥.1复用③的固定板导数。两表以命题及极限次序对应。⑥.7行的卡只定位已知归约和证明边界。

表内卡片可能含更强结论或另一条证明。只核对首表所列调用在原假设、归一化和极限次序下是否已经通过构建和公理审计。部分输入单列缺口，不以整张卡作为验收单位。后文按当时进度留存，待办以页首为准。

### ① · 按论文证明读 001

对照[论文的有限记录引理与证明](../../papers/three_dimensional_fourier/sections/response.tex#L7-L38)、[R1 式 (1)](../rounds/ROUND1_CROSSING.md#L18-L30)及[武器库 001][arc001]。固定一块板与一个 $t>0$，从同一 Gibbs 初态准备。论文从两边算同一个数。下表列出各行在本分支可直接调用的内容。

| 论文里的推理 | Lean 已有输入 | 接回这一行还差什么 |
|---|---|---|
| 响应一侧（论文第 16–29 行）。对温差求导，用 $\mathcal V^*1=\sigma$ 和净热漂移 $Dd/2-\sigma$ 得到带三角权重的相关积分。 | [静态弱源](../../lean/SlabHeat3D/Generator.lean)已对光滑紧支撑测试证明。[偏置原浴的平均漂移](../../lean/SlabHeat3D/BiasedHeat.lean) 已在全部物理温差下验证，源在时间与样本的乘积测度上可积。 | 对原过程的期望求温差导数。论文在固定时间先作能量截断，再用能量尾和流的变分估计撤掉截断，使公式适用于所需多项式测试。 |
| 涨落一侧（论文第 31–37 行）。物理热 $Q_T$ 反演变号，积分源 $S_T$ 反演不变。 | [未截断等距式](../../lean/SlabHeat3D/EquilibriumHeat.lean) 给 $\mathbb E_0(Q_T+S_T)^2=M^2T$。[整段路径律](../../lean/SlabHeat3D/PathReversal.lean) 和[原浴热读数](../../lean/SlabHeat3D/HeatFluctuation.lean) 给出交叉矩为零、$V_T\in[0,1/2]$ 及 $\mathbb E_0[(\mathbb E_0[S_T\mid X_T])^2]\le M^2T$。两时刻的联合分布仅依赖时间差。[相关函数的展开](../../lean/SlabHeat3D/SourceCorrelation.lean) 给出实际转移期望下的三角权公式。 | [终点配对与范数](../../lean/SlabHeat3D/EndpointAdjoint.lean) 已对所有 Gibbs $L^2$ 测试验证，给出了第 37 行的弱伴随积分。这一侧无需对温差求导。 |

两边得到同一相关积分即得卡上的等式。第 37 行的终点条件界已提升到真实 Gibbs 空间，伴随积分按它对所有 $L^2$ 测试的作用唯一确定。

**① 的首个完整目标为 001 的有限时净热涨落–响应等式。** 在提交 `e5d3c31`，已构建的输入包括 [Gibbs 准备态](../../lean/SlabHeat3D/Preparation.lean)、[真实生成元的静态弱温差源](../../lean/SlabHeat3D/Generator.lean)、[两浴的独立 Brownian 驱动](../../lean/SlabHeat3D/BathNoise.lean)和[首次出界前的原方程](../../lean/SlabHeat3D/ExitTime.lean)。具体声明包括 `gibbs_probability`、`gibbs_generator_bias_derivative`、`prepared_ports_independent`、`cutoffExit_stopping` 和 `prepared_original_before_exit`，均收录在[公理审计](../../lean/Audit.lean)。在该提交仍需证明有限时不爆炸，接上热鞅、平衡反演与温差导数，才能得到 001 的整条等式。独立检出该提交、复用锁定的第三方依赖缓存并从头编译三维包后，`lake build` 通过。`Audit.lean` 中 30 条声明均通过公理审计，合计仅使用 `propext`、`Classical.choice` 和 `Quot.sound`。

首个验证提交为 [`97062ca`](https://github.com/walu7827/three-dimensional-pinned-phi4-fourier/commit/97062ca5ac1177d560dc6bb89c48b20c340e1627)。在干净三维检出，九个锁定依赖各自还原 Git 源码并解压 mathlib 的标准缓存后，`lake build` 和 `lake env lean Audit.lean` 均成功。五个被审计的声明只使用 `propext`、`Classical.choice`、`Quot.sound` 中的公理。该提交覆盖初态、点态热漂移和点态源。

弱源的下一层是归一 Gibbs 下的两次分部积分。`gibbs_bathPerturbation` 同时求和左、右两面，`generator_bias` 保留体内确定性 Hamilton 漂移。测试类为整个相空间上的光滑紧支撑函数，未包含沿真实随机半群传播后可能失去紧支撑的测试。

第二个验证提交为 [`e65be19`](https://github.com/walu7827/three-dimensional-pinned-phi4-fourier/commit/e65be1990174207b4caf9d97065039c60625cdd1)。从独立远端拉取该提交后，在上述干净检出重新构建并核查七个声明通过。精确强度是紧支撑光滑测试上的静态弱源。

**证明过程（按取得顺序记录）。** 下列各段中当时尚未完成的项，其现状以本页首表和末段为准。

**有限时间局部化。** 对两浴温度分别满足 $\theta T_L,\theta T_R\le 1$ 的 $\theta\ge 0$，[能量估计](../../lean/SlabHeat3D/Energy.lean)给出 $L_d e^{\theta H}\le 2M^2\theta e^{\theta H}$，并验证 $L_dH=2M^2-\sum_{i\in F}p_i^2$（两面分开求和）。它给 R1 (1)、(5) 的有限板局部化提供确定的生成元一侧。下一项是在真实两面 Brownian 驱动下构造停时解，结合初始 Gibbs 指数矩，将此不等式接到停时 Itô 公式和能量上确界尾界，再处理温差导数。这一步仍没有穿越时间的一致常数。

**双浴轨道的局部构造。** [Trajectory.lean](../../lean/SlabHeat3D/Trajectory.lean) 的 `slab_local_record` 对每个初始状态、每对连续端面驱动记录构造某个正时长上的原积分方程解。`slab_record_unique` 证明在同一观测区间、同一初态与驱动下唯一。证明只对扣除加性驱动的轨道用 Picard–Lindelöf；输入驱动无须可微。两面噪声振幅为各自温度的两倍的平方根。时间下界可以依赖初态及驱动路径。尚未由此构造全时段的适应随机过程，也没有用路径唯一性推出 NESS 唯一性。

**轨道系数与生成元。** [TrajectoryGenerator.lean](../../lean/SlabHeat3D/TrajectoryGenerator.lean) 证明 `generator_from_slabDrift`，逐坐标展开轨道的一阶漂移，两面的摩擦各求和一次。`generator_from_bath_amplitudes` 在两个温度非负时把二阶系数还原为实际噪声振幅平方的一半，含温度为零的端点。这里得到微分表达式的一致性。要把它用于随机解的期望演化，还须证明该过程满足相应的 Itô 或鞅公式。

**准备态的能量尾。** [PreparedMoment.lean](../../lean/SlabHeat3D/PreparedMoment.lean) 对任意有限板、正钉扎和非负键与四次势系数，证明每个 $\theta<1$ 下归一 Gibbs 准备态的 $e^{\theta H}$ 可积。对 $0<\theta<1$，`prepared_energy_tail` 给出 $e^{\theta R}\mu(H\ge R)\le\int e^{\theta H}d\mu$。证明直接从含全部相互作用的 Hamiltonian 和 Lebesgue 坐标的有限维高斯支配得到。常数可以随板尺寸变化，该结论只控制初始时刻。

**两个热浴的独立布朗噪声。** [BathNoise.lean](../../lean/SlabHeat3D/BathNoise.lean) 对 $2M^2$ 个端口取独立标准布朗路径，在同一概率空间上以真实 Gibbs 分布独立抽取初态。`prepared_bathPath_isBrownian` 验证各端口过程的布朗性质，`prepared_ports_independent` 给出整条路径族的独立性，`prepared_initial_indep` 给出初态与整个路径族的独立性。`prepared_sample_local_record` 对该空间中的每个样本构造一个正时间局部原轨道。此存在量词还没有选出可测、适应的全时过程。上游依赖为 [Rémy Degenne 等的布朗运动构造](https://github.com/RemyDegenne/brownian-motion/blob/d21d932245fb2fd561057709afe7bc1513fd98aa/BrownianMotion/Gaussian/BrownianMotion.lean) 和该版本锁定的 Kolmogorov 扩张定理。为复用上游原生锁定组合，三维包改用 Lean 4.29.0 正式版，所有此前的三维证明也在该版本下重编。旧 rc3 与相邻版本上游代码的直接组合曾因缺少 Gaussian/连续性 API 而失败。

**任意有限时窗上的局部化。** [Localization.lean](../../lean/SlabHeat3D/Localization.lean) 为每个准备样本、每个光滑截断和任意给定的 $T\ge0$ 构造整段截断解。截断只作用于漂移，两个热浴的原始振幅保持不变。`cutoff_original_on_prefix` 证明只要整段前缀停留在内球，其上就满足原方程。`cutoff_consistent` 证明在小截断首次离开内球之前，大截断与它一致，无须另假设大截断轨道的范围。此结果可用于按半径拼接，未排除原方程在有限时间逃出所有内球。

**截断解的可测性与适应性。** [CutoffFlow.lean](../../lean/SlabHeat3D/CutoffFlow.lean) 用 Grönwall 不等式证明给定时窗内，截断轨道关于初态与驱动在一致距离下 Lipschitz 连续。[AdaptedCutoff.lean](../../lean/SlabHeat3D/AdaptedCutoff.lean) 把这条路径映射用于原 Gibbs 初态和两面布朗驱动。过滤族在每个时刻由初态和截至该时刻的全部端口读数生成。`preparedCutoff_record` 在每个有限窗逐样本满足截断积分方程；`preparedCutoff_progMeasurable` 证明同一个连续过程渐进可测。常数依赖截断半径、板尺寸和时窗。尚未给出原过程去截断的长时间控制。

**首次到达内球边界。** [ExitTime.lean](../../lean/SlabHeat3D/ExitTime.lean) 将首次达到或超过截断内半径定义为连续时间的首达时刻；永不到达时取无穷。`cutoffExit_le_iff_prefix` 给出精确事件等价：截至 $T$ 已到达，当且仅当截至 $T$ 的连续轨道上确界范数至少等于该半径。由轨道前缀可测性得到 `cutoffExit_stopping`。每个严格早于该停时的有限窗上，`prepared_original_before_exit` 验证同一适应过程满足未经截断的原积分方程。初态已在球外时停时为零。尚未证明退出半径趋于无穷时有限时间逃逸概率消失。

[arc001]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-001.md
[arc003]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-003.md
[arc004]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-004.md
[arc008]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-008.md
[arc010]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-010.md
[arc011]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-011.md
[arc012]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-012.md
[arc013]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-013.md
[arc014]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-014.md
[arc015]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-015.md
[arc016]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-016.md
[arc017]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-017.md
[arc018]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-018.md
[arc019]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-019.md
[arc021]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-021.md
[arc022]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-022.md
[arc026]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-026.md
[arc027]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-027.md
[arc028]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-028.md
[arc063]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-063.md
[arc065]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-065.md
[arc066]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-066.md
[arc067]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-067.md
[arc068]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-068.md
[arc069]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-069.md
[arc070]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-070.md
[arc071]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-071.md
[arc072]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-072.md
[arc073]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-073.md
[arc074]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-074.md
[arc075]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-075.md
[arc084]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-084.md
[arc096]: https://github.com/walu7827/hilbert-sixth-fourier/blob/3dfbc4bd429c1d3c6936414eebe773cb6e9b563e/harnessing_framework/archive/lemmas/ARC-3D-096.md

**原方程的全时轨道。** 在固定三维板、$\nu>0$、$g,\epsilon\ge0$ 上，[PotentialWork.lean](../../lean/SlabHeat3D/PotentialWork.lean) 对含全部自由端及横向周期键的原势证明
$D V(q)[w]\le4(V(q)+V(w))$。对连续累积动量驱动减去初值后得到 $w$，换变量 $v=p-w$。原 Hamiltonian 的位置力与速度项相消，摩擦剩余逐项至多 $\Gamma_i w_i^2/4$。在 [Nonexplosion.lean](../../lean/SlabHeat3D/Nonexplosion.lean) 中，整个截断漂移只乘一个介于零和一之间的因子，因而可以对所有半径使用同一有限时窗 Grönwall 界。正钉扎把能量界转为相空间范数界。界可以依赖样本、初态、尺寸和时窗，尚无热流或能量的随机矩一致界。

[GlobalTrajectory.lean](../../lean/SlabHeat3D/GlobalTrajectory.lean) 将内半径递增的解拼接。对每个样本和每个有限时窗，半径足够大后，整段轨道完全一致。`preparedState_record` 给出原未截断积分方程，`preparedState_unique` 给出逐路径唯一性，`preparedState_continuous` 与 `preparedState_progMeasurable` 给出连续性和对初态及布朗端口读数所生成过滤族的渐进可测性，`preparedState_initial_law` 识别其真实 Gibbs 初始分布。模型物理温区内两端振幅分别为 $\sqrt{2(1+d/2)}$ 与 $\sqrt{2(1-d/2)}$。这个构造消除了 R1 的有限板轨道存在和非爆炸前提，尚未得到平衡 Gibbs 的时间不变性、浴热二次变差或式 (1) 的温差导数。

上述全时轨道里程碑在两个本地检出上分别运行 `lake build` 和 `lake env lean Audit.lean`，两处对 37 个声明的公理输出逐字一致，只含 `propext`、`Classical.choice` 与 `Quot.sound`。发布前比对了两个检出的全部项目 Lean 源码与锁文件，并核对发布检出中的 13 个依赖提交。此次未运行托管 CI。

**R1 式 (1) 的端口噪声。** [FilteredBath.lean](../../lean/SlabHeat3D/FilteredBath.lean) 在同一个 Gibbs 准备空间把所有端口的未来增量路径与初态、截至 $s$ 的全部端口记录作乘积分解。由此得到每个端口相对于实际观测过滤族的鞅性。[BathIncrements.lean](../../lean/SlabHeat3D/BathIncrements.lean) 给出任意确定时刻 $s$ 和时长 $h\ge0$ 的条件增量均值零，条件交叉矩为 $h\,\mathbf 1_{i=j}$；异面、同面不同格点以及零时长均包括在内。这里只使用 Gibbs 的概率归一化和初态与热浴驱动的独立性，未使用 Gibbs 随时间不变。代回原式后，剩余的是沿真实轨道的随机积分、平衡下的期望二次变差、反演和温差导数。

**有限网格上的净浴热随机项。** [HeatStep.lean](../../lean/SlabHeat3D/HeatStep.lean) 取左端的 $+\sqrt{2(1+d/2)}/2$ 和右端的 $-\sqrt{2(1-d/2)}/2$，各乘同一个全时原轨道在该端口的动量。将动量夹在 $[-R,R]$ 内得到 $a_{ki}$，只局部化积分权重，不改变动力学。在任意给定样本及有限时间窗上，$R$ 充分大时全部权重与原值完全相同。给定时点 $t_k$ 的记录，增量 $J_k=\sum_i a_{ki}(W_i(t_{k+1})-W_i(t_k))$ 的条件均值为零，条件二阶矩为 $(t_{k+1}-t_k)\sum_i a_{ki}^2$。

[GridHeat.lean](../../lean/SlabHeat3D/GridHeat.lean) 在任意非降的确定网格上将这些增量累加成平方可积鞅，并证明任意有限段的精确等距式 $\mathbb E(\sum_{k<m}J_k)^2=\sum_{k<m}(t_{k+1}-t_k)\mathbb E\sum_i a_{ki}^2$。这里保留两面的每个交叉项，给出其消失理由。该式还未取网格极限；逐样本最终一致也未被当成撤截断的均方收敛。

**Gibbs 初态的面积系数。** [InitialHeat.lean](../../lean/SlabHeat3D/InitialHeat.lean) 从归一化相空间密度分离出高斯动量因子，证明任意格点的原初始动量服从标准正态。平衡准备时每个带号热权重的平方期望为 $1/2$，共有 $2M^2$ 个独立噪声端口。因此将真实初始动量固定一个时步 $h$，所得未截断热随机项的二阶矩恰为 $hM^2$。这一步没有使用 Gibbs 平稳性；时变动量下整段期望二次变差为 $tM^2$ 仍待证明。

**同一网格上改变取值时刻。** [HeatMesh.lean](../../lean/SlabHeat3D/HeatMesh.lean) 对固定板、有限时窗 $[0,T]$ 和局部化半径 $R$，由逐路径连续性与有界性证明，所有端口权重的均方差在时间对角线附近一致趋零。任给 $b>0$，取得 $\delta>0$ 后，在同一布朗增量网格上采用两组确定的过去取值时刻，每对相差小于 $\delta$，则截止 $t_m\le T$ 的两条累积热和满足 $\mathbb E|H_m-H'_m|^2\le t_m b$。现阶段尚未据此宣称整个未截断积分、平衡反演或温差响应。

**固定终点的随机积分。** [HeatRefinement.lean](../../lean/SlabHeat3D/HeatRefinement.lean) 证明左端权重保持不变时布朗增量细分后逐样本严格相加。分别含 $N$、$K$ 个时段的等距分割可在 $NK$ 个时段上直接比较。结合前述均方误差界，证明任给 $R,T$，全部等距分割的局部化带号浴热随机和在原准备空间上有唯一 $L^2$ 极限 $H_T^{(R)}$，其期望为零。取值使用原动力学上的动量，左右两端各保留带号的半热系数。

[HeatIsometry.lean](../../lean/SlabHeat3D/HeatIsometry.lean) 证明实际有限板上局部化功率随时间连续。由网格等距式及 Riemann 和收敛，得到
$$
\mathbb E (H_T^{(R)})^2=\int_0^T \mathbb E\sum_i |a_i^{(R)}(s)|^2\,ds.
$$
这直接识别 R1 (1) 中随机项在有限半径的二阶矩，并包括 $T=0$。未假设 Gibbs 驱动后的分布保持不变。尚须接合不同终点、撤去 $R$、将所得量与原浴热及其漂移识别，再支付平衡反演和温差导数。尤其不能用初态功率 $M^2$ 直接代替全时窗积分。

本轮两份本地检出均完成 `lake build` 与 `lake env lean Audit.lean`。65 个被审计声明的结果逐字一致，仅含 `propext`、`Classical.choice`、`Quot.sound`。两个检出的 30 个项目输入文件逐字节一致；按包内路径排序，依次拼接 UTF-8 路径、空字节与原始内容 SHA-256 后所得总摘要为 `5168a97db5806bdab180a4e33270e7b8aa8a00ff1cf41305082a236ed826a059`，公理审计输出的 SHA-256 为 `b0d877a412a8841409b556a650692cc82a8c3464b65c2d0423d68b27aa6d3328`。发布检出中 13 个依赖的实际提交均与锁文件吻合。未运行托管 CI。

**ARC-3D-001，原文第 28–35 行。** [FaceHeat.lean](../../lean/SlabHeat3D/FaceHeat.lean) 对有至少一条法向键的原板，逐端口从 `preparedState_record` 取出真实浴冲量
$$B_i(t)=\sqrt{2T_i}(W_i(t)-W_i(0))-\int_0^t p_i(u)\,du=p_i(t)-p_i(0)+\int_0^t\partial_{q_i}H(X_u)\,du.$$
[SymmetricHeat.lean](../../lean/SlabHeat3D/SymmetricHeat.lean) 的 `symmetricPortHeat_approximates` 对每个真实样本和任意足够细的分割，证明端点动量平均乘该冲量增量之和收敛到 $(p_i(t)^2-p_i(0)^2)/2+\int_0^t p_i\partial_{q_i}H\,du$。这给出原文第 34 行的 Stratonovich 热读数，未截断动量。两面作有向半差得到 $Q$。`recordQ_reversed` 与 `recordS_reversed` 证明第 32–35 行在记录反演 $(q(u),p(u))\mapsto(q(t-u),-p(t-u))$ 下的奇、偶两条路径恒等式。`integral_netDrift_record` 把第 28–29 行的已知点态漂移积分为 $tDd/2-S_t$。没有把这一步当成对 $d$ 的求导。

原 Goal 保持 active，按第 15–37 行选取工作。之前的固定终点等距式直接保留。任意时刻配对的鞅性质没有给固定终点提供物理热识别、撤截断、Gibbs 平稳性或反演输入，故未把它加入先决条件。下一步实际需要将 $Q+S$ 与原端口的未截断随机积分接合并识别其二阶矩；要得到 $\mathbb E_0[QS]=0$ 仍须同浴路径律的反演不变性。响应侧第 20 行仍须在真实准备动力学上证明温差导数以及第 22–28 行的去局部化。独立包未导入一维闭合假设。


**原文第 31 行，固定终点的物理随机项。** 取等温同浴、原 Gibbs 准备态，固定 $T\ge0$。只局部化随机积分的权重，动力学和读数使用原轨道。对每个布朗端口，[BathSquares.lean](../../lean/SlabHeat3D/BathSquares.lean) 由独立增量和四阶高斯矩算出 $N>0$ 等分上的精确均方误差
$$\mathbb E\left(\sum_{k<N}(\Delta W_{i,k})^2-T\right)^2=2T^2/N.$$
二分网格上平方误差可求和，故二次变差几乎处处收敛到 $T$。[ForwardPort.lean](../../lean/SlabHeat3D/ForwardPort.lean) 将未截断动量的左端点和与对称热之差逐格展开。两个有限变差功的左右标签给出相同积分，布朗修正保留 $-(\sqrt{2T_i})^2 T/2$。在第 $i$ 个端口得到 $Q_i(T)+\int_0^T p_i^2\,du-T_i T$。此处的温度记号限于物理温区，Lean 的单端口声明直接使用实际振幅平方。

[PhysicalHeat.lean](../../lean/SlabHeat3D/PhysicalHeat.lean) 按原定义取两面的有向半差。在 $d=0$，`forwardHeat_dyadic` 证明未截断左端点和几乎处处趋于 $Q_T+S_T$。`boundedHeatIntegral_eventually_eq_record` 进一步证明，对每个预先固定的 $T$，几乎每个样本 $z$ 都有整数 $r_0(z,T)$，使所有整数 $r\ge r_0(z,T)$ 满足 $H_T^{(r)}(z)=Q_T(z)+S_T(z)$。每个半径先用其已有均方极限选取几乎处处收敛的子列，再利用同一原网格、同一原轨道上的权重最终一致。没有在不可数时间上交换例外集，也未将逐样本最终相等当成撤截断的均方收敛。

代回第 31 行，还须控制二阶矩穿过半径极限，且要将整个时段的平均功率识别为 $D=M^2$。第 35 行还须证明同浴路径律在含动量翻转的时间反演下不变并保证乘积可积。原文第 20 行真实准备过程的温差导数仍待证明。前一轮已发布的局部化等距式继续使用。

本次在两份本地检出分别运行 Lean 4.29.0 的 `lake build` 与 `lake env lean Audit.lean`。35 个包输入逐字节一致，综合 SHA-256 为 `798a11f445d0844a10f57a280765c53c4ad4f16af9a09aa26a03e99028851bc2`，使用上一轮记录的路径及原始摘要拼接方式。发布检出中的 13 个依赖提交与锁文件一致。77 个声明的公理输出逐字一致，SHA-256 为 `c3ebf85b49184a58de34534295f6080503ae2b82029aed8303e5a58c4f80370c`，只含 `propext`、`Classical.choice` 与 `Quot.sound`。本次未运行托管 CI。

**原文第 31–35 行，同浴更新的联合分布。** [FullBathBalance.lean](../../lean/SlabHeat3D/FullBathBalance.lean) 在两面不同的有限板上，对同一时间格的全部 $2M^2$ 个端口同时作摩擦和驱动更新，保持位置及全部内点动量。每个端口满足
$$p'_i-p_i=-h(p_i+p'_i)/2+\sqrt{2}\,[W_i(t+h)-W_i(t)].$$
`standardizedBath_vector_law` 给出这组原布朗增量除以 $\sqrt h$ 后的联合标准高斯律，`prepared_reservoir_cell_law` 还保留它与已观测记录的独立性。两者适用于每个 $h>0$。这里的中点离散给出零温差的浴步，尚未推进该时间格的体内 Hamilton 运动。

在原 Gibbs 初态和上述整组噪声下，`reservoirMidpoint_stationary` 证明更新后的整块板仍服从同一 Gibbs 分布。`initial_reservoir_reversal` 在真实准备概率空间上给出 $(X,Y)\overset{\rm law}=(JY,JX)$，其中 $J(q,p)=(q,-p)$，$Y$ 为该浴步的末态。证明在每个端口同时变换动量和辅助高斯变量，直接验证变换为线性对合、绝对行列式为一，并保持原 Hamilton 能量加辅助变量动能。势能包含全部钉扎和键相互作用。两个端面不同格点的噪声没有合并为一个标量驱动。

对接原证明时，这一结果提供两面同时作用的等温浴步平稳性和反演。还须把包含 Hamilton 演化的有限记录传至同一原连续轨道，才能推出第 35 行对完整物理热的交叉矩为零。一维 `B1/VolumeInvariant` 处理光滑紧支撑无散场的确定性流，单独不能给出此处双浴路径律。数值采样无法判定路径律严格相等，本步采用精确换元。

双检出均完成固定工具链的聚合构建和 84 个声明的公理审计。36 个包输入的摘要为 `1684c4360c21d4caa872743611bb412ea66b738a37781b5b24142f74e6e0b310`，两个公理输出的 SHA-256 同为 `ca855bd1304a7f357c1a010eeac451ec04211f274731e336e7c0d078762ac632`。13 个依赖与锁文件对应。未运行托管 CI。

**完整一步的 Gibbs 权重差。** 原文第 35 行需要完整同浴轨道的反演。为将已证的浴步接到体内 Hamilton 演化，[HamiltonStep.lean](../../lean/SlabHeat3D/HamiltonStep.lean) 用原板势力构造速度 Verlet 步 $V_a$。两次力更新和中间的位置更新均保持 Lebesgue 体积，且 $V_a J V_a=J$。在 $a=0$ 求导，得到原 Hamilton 速度 $(p,-\nabla V(q))$。对每个有限 $R$，在 $\|x\|\le R$、$0\le a\le1$ 上有
$$|H(V_a x)-H(x)|\le C_R a^2.$$
常数可依赖板、势参数与半径。本证明利用原能量沿该速度的一阶导数为零，再在紧集上控制二阶导数。

[SplitBalance.lean](../../lean/SlabHeat3D/SplitBalance.lean) 将两个 $a=h/2$ 的 Hamilton 半步夹在一个长度 $h$ 的双浴步两侧。设 $P_h$ 为所得起止状态 $(x,y)$ 的联合律，$P_h^{\rm rev}$ 为 $(Jy,Jx)$ 的律。`prepared_splitCell_balance` 在原 Gibbs 准备空间、原两面布朗增量上给出精确等式
$$dP_h(x,y)=e^{\delta_h(x,y)}\,dP_h^{\rm rev}(x,y),\qquad
\delta_h=H(V_a x)-H(x)+H(y)-H(V_a^{-1}y).$$
因此有限网格上没有假定完整一步已经 Gibbs 平稳或反演不变。浴步的势能、热浴权重和噪声都已配平，余项可以直接从原 Hamilton 能量读出。

`splitRecord_defect_sum` 对 $N>0$、$a=T/(2N)\le1$，在每个 Hamilton 半步的输入均位于同一半径 $R$ 的记录上给出 $|\sum_{k<N}\delta_{T/N,k}|\le C_R T^2/(2N)$。这一估计直接对各格能量差求和。它尚未给出多格**联合路径测度**的换元式，也没有证明离散轨道在原布朗路径下趋于 `preparedState`。两点仍须支付，随后才可用第 32–35 行已证的物理热奇偶性。第 20 行的温差导数仍独立开放。

本次两个检出的全包构建均通过。95 个被审计的公开声明均只依赖 Lean 的 `propext`、`Classical.choice`、`Quot.sound`，两个输出的 SHA-256 为 `475ef65b16777e6e523a729171b1903f3e7b32be1675c25ff977c82e6eeaf0b1`。本轮只作本地验证。

**离散完整记录回到原布朗轨道。** [SplitConsistency.lean](../../lean/SlabHeat3D/SplitConsistency.lean) 将完整一步逐坐标写成“旧状态 + 原布朗冲量 + 步长乘剩余速度”。摩擦和真实势力都进入速度项。在步长和冲量趋零时，它在每个给定的有界状态集上一致趋于原漂移 `slabDrift`。

[SplitMesh.lean](../../lean/SlabHeat3D/SplitMesh.lean) 固定原 Gibbs 准备空间的任意样本和任意 $T>0$，每格使用这条布朗记录本身的增量。`splitMesh_converges` 证明
$$\max_{0\le k\le N}\left\|X^{(N)}_k-X_{kT/N}\right\|\longrightarrow0,$$
其中 $X$ 是此前已验证的唯一未截断三维双浴轨道 `preparedState`。证明使用原路径在有限时窗上的界，离散 Gronwall 估计同时保证近似轨道没有提前离开所用有界区域。阈值允许依赖该样本。此处没有要求 Brownian 路径有界变差，也没有重新选择或独立重采样数值噪声。

由此消除了上次累计误差界的有界记录前提。`splitMesh_realized_defect` 对每个原样本给出有限常数 $C(z,T)$，使充分大 $N$ 满足
$$\left|\sum_{k<N}\delta_{T/N}(X^{(N)}_k,X^{(N)}_{k+1})\right|
\le C(z,T)T^2/(2N).$$
`splitMesh_defect_tendsto_zero` 给出相应的零极限。第 35 行尚须把单步的测度换元沿整条离散记录迭代，再把该等式传至原过程的路径律。逐样本的指数权重趋于一单独不能把极限移入期望。第 31 行的未截断二阶矩、第 35 行的交叉矩和第 20 行的温差导数仍分别核验。

沿论文第 35 行继续时，可对有界非负连续的有限时刻测试先使用离散多时刻换元。一旦该等式对真实布朗增量的联合律成立，网格收敛和 Fatou 引理给出正反期望的一侧不等式，再将同一不等式用于反演后的测试即可得到另一侧。这条候选推导尚未计入证明，有限步的中间状态也未被假定为 Gibbs 分布。

两份本地检出均完成 Lean 4.29.0 聚合构建及 101 个声明的公理审计。40 个包输入的综合 SHA-256 为 `9e46a63a33aef05031f39e804a9d86feac4c06adb65d8eceefaa0a50792bbaa1`，采用上文所记的路径拼接方法。公理审计输出逐字一致，SHA-256 为 `a7cb56b6849e65979e698b026d815375ffae7e997900493b8d8b7e2fc2f5c64f`，仅列出 `propext`、`Classical.choice` 和 `Quot.sound`。发布检出的 13 个依赖提交与锁文件一致。本次未运行托管 CI。

### 原等温过程的 Gibbs 边缘律

- 目标为原板任意固定时刻的同浴 Gibbs 律，供第 31 行计算未截断端口功率。
- 第 35 行已有一步反演密度，整条布朗记录的概率换元待接。
- 本次把累计误差的指数作权重，在真实布朗增量上迭代一步换元。
- 已有逐样本权重趋一和轨道网格收敛，可尝试用 Fatou 引理把边缘律传回原轨道。
- 有限板和时间窗固定，常数允许依赖原样本，不宣称温差导数或跨尺寸估计。
- 已验证此前缺少的原轨道 Gibbs 边缘律，完整路径反演及未截断热流二阶矩另行推导。

[EquilibriumLaw.lean](../../lean/SlabHeat3D/EquilibriumLaw.lean) 对任意非负可测函数 `f`，证明每一步以正反端点密度比的倒数加权后，步末积分精确等于 `f` 的 Gibbs 积分。全记录的单时刻等式沿实际布朗增量归纳，过去状态和累计权重均在格点滤过中可测。原准备空间每个样本的权重趋一且终点趋于原态。对开集用 Fatou 引理得原态分布被 Gibbs 支配，外正则性与两个概率测度的总质量相等给出精确相等，对所有固定时刻均成立。这一步没有获得两时刻或整条路径的反演律。

两份本地检出均通过 Lean 4.29.0 聚合构建及 105 个声明的公理审计。41 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `11b9d8b7f9ac26c7862753d1f268517b1d46bd0b74a259dabdb193ea18e6a214`。公理输出逐字一致，SHA-256 为 `b58a4ae76217a38b5ff8598bba3946f49d322a1b387e5970d3854d90480d2769`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 原浴热的未截断二阶矩

论文第 31 行需要精确的 $\mathbb E_0(Q_T+S_T)^2=M^2T$。[EquilibriumHeat.lean](../../lean/SlabHeat3D/EquilibriumHeat.lean) 从同浴 Gibbs 边缘律得到各时刻的真实端口功率均为 $M^2$。对每个端口动量 $p$，写 $c_r$ 为在半径 $r$ 的对称区间上截断的带号热系数。对于 $r\le s$ 有 $(c_s-c_r)^2+c_r^2\le c_s^2$。用同一原布朗网格的等距式，再取步长极限，得局部化积分满足

$$\|H_s-H_r\|_2^2+\|H_r\|_2^2\le\|H_s\|_2^2.$$

截断端口功率由原始平方动量支配。用 Gibbs 二阶矩作控制可知 $\|H_r\|_2^2\to TM^2$，上式因而给出 $L^2$ 收敛。上一轮对物理热的逐路径识别将该极限唯一确定为 $Q_T+S_T$。由此证明该量的均值为零、二阶矩为 $M^2T$。固定有限板、正钉扎和等温双浴，允许 $T=0$，不要求跨尺寸尾界。第 35 行的交叉矩和第 20 行的温差导数仍各自开放。

两份本地检出均通过 Lean 4.29.0 聚合构建及 109 个声明的公理审计。42 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `569cfba9ea0aca7515cccad082747a5688bf1be40bb265ec50b87cc4c2434c67`。公理输出逐字一致，SHA-256 为 `f5014c9fa915f9ebcad3423dd6114c6a2d047a31c3c5a0a9b62c70a133f70a0d`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 完整离散记录的联合反演

[SplitRecords.lean](../../lean/SlabHeat3D/SplitRecords.lean) 对任意正步长 $h$ 和任意格数 $N$，令 $A=(X_k,X_{k+1})_{k<N}$ 为原布朗增量驱动的全部边，$R$ 将边倒序，并对每个端点作动量翻转及交换。若 $D_N$ 是原端点能量误差之和，$P$ 是原 Gibbs 准备概率，则有

$$A_\# P=(R\circ A)_\#(e^{-D_N} P).$$

先利用原布朗滤过在每条边上积分，再将单步伴随关系按相反次序迭代。所有边上任意非负可测测试的乘积都满足换元。可测矩形生成有限乘积的 σ 代数，因此结论对整份记录的任意可测事件成立。证明不假定中间状态保持 Gibbs。连续轨道、无截断热的交叉矩及温差导数尚未由这条离散定理直接给出。

两份本地检出均通过 Lean 4.29.0 聚合构建及 112 个声明的公理审计。43 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `1918e2f7db05db9bca580d4bc1b2fe8237b920aa46f012b62a1613de65ea3a4d`。公理输出逐字一致，SHA-256 为 `bb48d04b5c7e5b88a86635f8a38b6e9c8b3aae54ff7a7018bdebeb6db37cfa22`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 连续路径反演、物理交叉矩与终点条件界

- 原目标为 ARC-3D-001 第 31–37 行的同浴涨落侧。所有结论使用真实原轨道、同一对物理热与积分源及论文的面积 $D=M^2$。
- 所需反演是对整份记录的 Borel 分布等式。单时刻的 Gibbs 律已具备，单步或离散记录的反演都不能独自给出物理交叉矩。
- [PathReversal.lean](../../lean/SlabHeat3D/PathReversal.lean) 在 $C([0,1],\mathrm{Phase})$ 上验证 $u\mapsto X_{Tu}$ 与 $u\mapsto J X_{T(1-u)}$ 同分布，其中 $J(q,p)=(q,-p)$。在可数稠密时刻读网格记录，正反方向的取样均逐点收敛。对有界连续测试，两次换元与 Fatou 引理给出两个方向的不等式。连续路径由这些取样唯一决定，取样映射是可测嵌入，因而结论覆盖完整 Borel 路径律。没有将可能无界的密度当作被积控制函数。
- [HeatFluctuation.lean](../../lean/SlabHeat3D/HeatFluctuation.lean) 将原有路径热与源写为该记录的可测函数，验证 $Q_T+S_T$ 与 $S_T-Q_T$ 同分布。前者的均方等距式同时控制后者。取和差得到 $Q_T,S_T\in L^2$，故 $Q_TS_T$ 可积，比较两个平方的期望得到 $\mathbb E_0[Q_TS_T]=0$。
- 对任意 $T>0$，$V_T=\mathbb E_0 Q_T^2/(2M^2T)=\tfrac12-\mathbb E_0 S_T^2/(2M^2T)\in[0,1/2]$。对终点原相态生成的 σ 代数作条件期望，得 $\mathbb E_0[(\mathbb E_0[S_T\mid X_T])^2]\le M^2T$。这些结论没有使用温差导数。
- 对窗长 $s+u$ 和 $u$ 分别使用原路径反演，若 $u=0$ 则用 Gibbs 边缘律，得任意 $s,u\ge0$ 时 $(X_s,X_{s+u})$ 与 $(X_0,X_u)$ 同分布。接下来应在这个实际联合律上展开源方差并核验三角权，再处理响应侧的温差微分和终点条件源的算子表示。阶段①的穿越时间极限及之后的各阶段仍未据此得到。

两份本地检出均通过 Lean 4.29.0 聚合构建及 118 个声明的公理审计。45 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `efec67cc14098a7fd6cfefa2d77c12e95db04b9549819bb56edcd34a1acc6587`。公理输出逐字一致，SHA-256 为 `878b1e207e0cb62f6c1e0753473d371fc30b626b60454315025eb4fd13ece4ca`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 原微观涨落的时间相关公式

- 目标是论文有限记录引理中 $V_T$ 的完整右端，固定 $n,M>0$，使用原端面面积 $D=M^2$、真实 Gibbs 测度及两个等温热浴。
- 前一轮已证明 $V_T=1/2-\mathbb E_0 S_T^2/(2DT)$。此处需把同一个源方差化为真实转移期望的积分。
- [SourceCorrelation.lean](../../lean/SlabHeat3D/SourceCorrelation.lean) 从 Gibbs 动量的高斯边缘四阶矩推出 $\sigma\in L^2(\mu)$。任意两时刻的源乘积在准备空间上的绝对积分，都由 $\int\sigma^2\,d\mu$ 控制。这给出交换两重时间积分和概率积分所需的可积性。
- 两时刻的平移律将自相关写成 $\rho(|t-s|)$。积分正方形在对角线上分为两半，每个非负时差 $u$ 的可用起点区间长为 $T-u$，得到 $\mathbb E_0 S_T^2=2\int_0^T(T-u)\rho(u)\,du$。该式也允许 $T=0$。
- 对固定初始相态 $x$，令 $P_u f(x)$ 为原轨道 $f(X_u)$ 对原热浴噪声的期望。准备测度的乘积分解与 $X_0=x$ 给出 $\rho(u)=\langle\sigma,P_u\sigma\rangle_\mu$。这一步不需假定向后方程或将指数生成元作用在无界多项式上。
- 对任意 $T>0$，已验证 $V_T=\tfrac12-D^{-1}\int_0^T(1-u/T)\langle\sigma,P_u\sigma\rangle_\mu\,du$，以及前一轮的 $V_T\in[0,1/2]$。有限窗的温差响应 $J_T(Q)=V_T$ 仍需在偏置热浴下微分，终点条件源的伴随表示及跨尺度极限尚未从该公式得到。

两份本地检出均通过 Lean 4.29.0 聚合构建及 123 个声明的公理审计。46 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `b22550ba60a27aeebd7bb84e75e0df4bc1f6b4e3faf18a6b87054fd1ea089fd7`。公理输出逐字一致，SHA-256 为 `45ca47cc000e501794c58625fa9c1efb92612167d18ebd959a7211abea5ed1c3`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### Gibbs 空间中的终点伴随源

- 目标是固定板、固定 $T>0$ 时论文有限记录引理中的伴随源范数界。上一轮给出了样本空间的终点条件界以及原过程的转移期望。
- 还需在 Gibbs 相空间中识别代表 $H_T$，使其对每个平方可积测试 $f$ 的作用均为 $\int_0^T\langle\sigma,P_u f\rangle_\mu\,du$。
- [EndpointAdjoint.lean](../../lean/SlabHeat3D/EndpointAdjoint.lean) 先证明 $\mathbb E_0[S_T f(X_T)]=\int_0^T\langle\sigma,P_u f\rangle_\mu\,du$。可积性由源和终点测试各自的二阶矩给出。两时刻的平移律将中间时刻 $s$ 与终点 $T$ 的配对变为从 Gibbs 初态开始、时差 $T-s$ 的配对。
- 将 $\mathbb E_0[S_T\mid X_T]$ 按终点映射分解为 $H_T(X_T)$。由于 $X_T$ 的分布是原 Gibbs 测度，$H_T$ 平方可积，条件期望的提取性质给出上述所有测试的等式。
- `equilibrium_adjoint_norm` 在 $L^2(\mu)$ 中证明满足这些配对的向量存在且唯一，并且 $\|H_T\|\le\sqrt{M^2T}$。这里采用弱积分定义，不另行宣称已验证算子值半群的强连续性或 Bochner 时间积分。
- 这样，涨落的带权相关公式以及第 37 行的范数界都已回到原有限板。下一项是第 16–29 行对真实温差的求导，尤其是多项式测试的局部化及撤限。现有静态生成元公式只是其中一项输入。未运行任何跨尺寸数值实验，本轮给出固定板恒等式的形式证明。

两份本地检出均通过 Lean 4.29.0 聚合构建及 128 个声明的公理审计。47 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `6ce475a30d7cce926d72e77ae7c227b34763dc4847971cce6a2c90a5d4e3dee1`。公理输出逐字一致，SHA-256 为 `a99dc42237c52ddf01758c840890f6f48c915c06ddd3ea221015ded3b70094c5`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 非零温差下的物理浴热平均漂移

- 目标是有限记录引理响应侧第 28–29 行。需要对原热流求温差导数，先将其期望在温差 $d$ 下准确写成积分源的期望。此前已证明零温差的涨落侧。
- [BiasedMoments.lean](../../lean/SlabHeat3D/BiasedMoments.lean) 对原轨道减去连续动量驱动增量 $Z_t$。所得能量 $F(t)=H(X_t-(0,Z_t))$ 满足 $F'\le4F+K(t)$，其中 $K=|\mathrm{driveEnergyCost}(Z)|$。对 $F(t)+\int_t^T K(s)\,ds$ 使用 Grönwall 不等式，得到每个原动量平方均受 $4e^{4T}(H(X_0)+\int_0^T K)+2 Z_{t,i}^2$ 控制。
- 四次成本的时空可积性来自真实高斯浴增量的四阶矩 $3t^2$，初始能量的可积性来自相互作用 Gibbs 指数矩。于是每个动量平方及带号源在 $[0,T]\times\Omega$ 上可积，可以在非平衡原轨道上交换时间积分与期望。此处没有使用偏置状态的平稳性，也未估计整段轨道最大能量的指数矩。
- [PhysicalHeat.lean](../../lean/SlabHeat3D/PhysicalHeat.lean) 从两面的实际二次变差计算不同噪声振幅的 Itô 修正。对 $1\pm d/2\ge0$，左端点和的逐样本极限为 $Q_T+S_T-DdT/2$。保留了原端面面积 $D=M^2$ 与净热中左右差的一半。
- [BiasedHeat.lean](../../lean/SlabHeat3D/BiasedHeat.lean) 用可积的原端口功率控制截断功率，将加权布朗和的收敛提升为 $L^2$ 收敛。其极限均值为零，二阶矩是该偏置下实际端口功率的时间积分，无需将它取为平衡值 $DT$。
- 代回原式得 $\mathbb E_d Q_T=DdT/2-\int_0^T\mathbb E_d\sigma(X_u)\,du$。所有结果限固定板与有限时间，不排除零温端面或 $T=0$。求零温差导数的核心仍是源期望的 Duhamel 公式及多项式测试的撤限，当前未据此声称可交换微分和期望。

两份本地检出均通过 Lean 4.29.0 聚合构建及 137 个声明的公理审计。49 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `f1daf923ce02201cae3deae532a44ddb937b3b6998520e3fa381923707308006`。公理输出逐字一致，SHA-256 为 `e54c93e7c461e3832bc42a1213afc8152a8b34aa0330159c3e15bd5b6154c235`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 有限时窗内原轨道和积分热源的温差导数

- 本轮推进 ARC-3D-001 原文第 22–27 行。前一项已给出非零温差下净浴热的期望，现在需要对其中的原轨道热源求导，并判断导数能否移入期望。
- [QuarticHessian.lean](../../lean/SlabHeat3D/QuarticHessian.lean) 把原漂移写成完整谐性漂移减去逐格点的四次势梯度。法向自由边和双周期边均保留。其一阶导数满足 $\|Db(x)\|\le\|B\|+6\sqrt\epsilon\sqrt{H(x)}$，其中 $B$ 是原板的谐性漂移。沿任意相空间直线的二次、三次余项都有精确系数。
- [TemperatureTangent.lean](../../lean/SlabHeat3D/TemperatureTangent.lean) 在连续路径的一致范数中对两面实际驱动的增量求导。左右面振幅的导数分别为 $1/(2\sqrt 2)$ 和 $-1/(2\sqrt 2)$。将这个驱动导数 $w$ 代入原轨道的线性化方程，得到 $Y_t=w_t+\int_0^t Db(X_s)Y_s\,ds$ 及显式界。
- [TemperatureFlow.lean](../../lean/SlabHeat3D/TemperatureFlow.lean) 比较原偏置轨道与候选 $X_0+dY$。在覆盖该样本基准轨道的固定球内，积分漂移的精确余项从二次开始。局部解对驱动记录的 Lipschitz 界与原方程的唯一性给出两条轨道之差为 $o(|d|)$，误差对 $[0,T]$ 一致。截断半径允许依赖样本，结论适用于原轨道。
- [TemperatureSource.lean](../../lean/SlabHeat3D/TemperatureSource.lean) 将这个导数代回 $S_T$。两端面动量与其变分的乘积按左右差求和后积分，得到原多项式积分热源的逐样本导数。这里交换的是温差导数与有限时间积分。
- 尚需证明温差差商在 Gibbs 初态与布朗浴的联合测度下可控，或直接用可积的弱演化证明 Duhamel 配对。现有增长界含整段能量上确界的平方根；单时刻 Gibbs 尾界或生成元不等式本身均未给出所需的轨道尾界。本轮没有把逐样本求导移入期望，也没有断言已证明轨道的二阶温差变分、固定板 DC 或任何跨尺度极限。

两份本地检出均通过 Lean 4.29.0 聚合构建及 146 个声明的公理审计。54 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `9c9acab5859d578b37eeaba7de5b37a504a15d97e88b654247bcbbf936495f32`。公理输出逐字一致，SHA-256 为 `3fa5422dec2343f728b2823460d08aee3e01b50dcd4ab82f553923740f699d7d`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 把偏置轨道的能量控制归结到短窗布朗增量

- 目标是为第 22–27 行的概率极限找到对邻近温差共同有效的支配。已有的变分界含 $\sqrt{\sup H}$。直接在整段时间上减去一次浴驱动，会留下来自四次势的成本，需要区分它的系数如何随时间分割变化。
- [RestartEnergy.lean](../../lean/SlabHeat3D/RestartEnergy.lean) 在每个长度为 $h>0$ 的小窗重新以左端点为原点减去动量驱动。移回真实动量时用 Young 参数 $h$，乘在入窗能量上的系数是 $(1+h)e^{4h}\le e^{5h}$。
- 因此在固定总时长 $T=Nh$ 下，初始能量的放大至多为 $e^{5T}$。单窗驱动成本按 $h$ 累加，在边界移回动量时另加的二次成本则须逐窗保留。
- 定义 $r$ 为同一原始布朗样本在所有小窗和端面上的最大增量绝对值，以各自小窗左端点为基准。这个量可测，与温差无关。令 $m$ 为板上格点总数。对所有 $|d|\le2$ 及网格覆盖的时间，`physical_oscillation_energy` 证明 $H(X_t^d)\le e^{5T}[H(X_0)+TC(1+(4r)^4)+N(1+1/h)m(4r)^2/2]$。这里 $C$ 依赖固定板与原势参数。
- 取平方根后，$r^2$ 项的系数至多为 $16e^{5T/2}\sqrt{TC}$，不随网格细分增长。其余依赖 $r$ 的项是一阶项，允许系数随 $N$ 改变。这是本轮对原变分增长界的实际改进。
- 尚须对连续小窗上的真布朗最大增量证明适当的高斯尾界，再把它与初态 Gibbs 尾界用于温差差商。单时刻增量的四阶矩和方差都不足以完成这一步。本轮未声称已对概率期望求导，也未使用模拟替代尾界证明。

两份本地检出均通过 Lean 4.29.0 聚合构建及 153 个声明的公理审计。55 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `a7ba42aadfa2a49dd5746204babbc7ba8fceeb85546de00e7fdca2c1b98b4103`。公理输出逐字一致，SHA-256 为 `48be435a590457df306133d02de9d2eb0b532acc17e4985d32ca298376837041`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 原浴短窗最大增量与共同能量尾界

- 原文第 22–27 行的局部化需要对固定板、有限时窗上的温差差商做概率控制。已知网格能量界中唯一需要任意大平方指数系数的噪声量，是短窗最大增量 $r$。
- [BathMaximum.lean](../../lean/SlabHeat3D/BathMaximum.lean) 对任何有限观测集按最后一个时刻归纳。在新出现的越阈事件上，过去可测，剩余端口增量独立且关于零对称。至少一半事件在窗末仍超过阈值。用可数稠密集和原浴路径的连续性得到连续时间结论，连同零时长与退化增量也成立。
- 对所有端口、小窗和两个符号取并，`meshNoise_tail` 给出 $\mathbb P(r>u)\le 4N(2M^2)\,\mathbb P(|G_h|>u)$，其中 $u\ge0$，$G_h$ 的方差是 $h$。系数无需最优，没有假定不同窗最大值独立。
- [BathTailMoment.lean](../../lean/SlabHeat3D/BathTailMoment.lean) 对尾分布积分，并与真实高斯密度核对，得出每个 $0<b<1/(2h)$ 的 $\exp(br^2)$ 可积。小窗及端口的个数不进入这一指数范围。
- [ThermalEnergyTail.lean](../../lean/SlabHeat3D/ThermalEnergyTail.lean) 将此结论代入已证原能量界。给定 $p>0$ 可选足够细的确定网格并构造样本可测的 $U$，使所有 $|d|\le2$、$0\le t\le T$ 的 $\sqrt{H(X_t^d)}\le U$，且 $\mathbb E\exp(pU)<\infty$。对初态使用真实相互作用 Gibbs 测度的指数能量矩。$U$ 可随 $p$ 改变，常数仅用于固定板和固定时窗。
- 这付清了变分增长因子所需的平方根能量尾界。尚需将其用于原热源的有限温差差商，并将所得期望导数与 Duhamel 的转移配对识别。未证明整段能量本身的指数矩或跨尺寸一致性。

两份本地检出均通过 Lean 4.29.0 聚合构建及 157 个声明的公理审计。58 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `f80030a16f64707deb73064ddbd765168b9632647b243ed2ac02ba5a28cf88cd`。公理输出逐字一致，SHA-256 为 `beeee0e608428531dc85371375c6cdefdd56faa1c24586b039c890a40a42f6e3`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 原净热和瞬时热源的均值在零温差处可导

- 当前目标是原三维板第 ① 阶段有限时间响应，原关口是论文 response.tex 第 22–29 行中对物理净热的温差求导。初态始终服从同一个平衡 Gibbs 律，固定板、有限时窗和真实两端面浴。
- [QuarticHessian.lean](../../lean/SlabHeat3D/QuarticHessian.lean) 从两个端点状态的真实能量界控制立方力之差。[CutoffFlow.lean](../../lean/SlabHeat3D/CutoffFlow.lean) 只在所比较的两条实际轨道之间使用此界。
- [ThermalDifference.lean](../../lean/SlabHeat3D/ThermalDifference.lean) 将上轮的能量平方根指数矩和原浴最大增量代入轨道差估计，得到对任意两组邻近温差及整个时窗通用的可积热源差商上界。该界依赖板和时长。
- [ThermalResponse.lean](../../lean/SlabHeat3D/ThermalResponse.lean) 将温差求导移入原联合律下的期望。瞬时热源及其时间积分均适用。积分导数的被积函数是左端面动量乘以其真实轨道变分的总和，减去右端面的同一总和。
- 对原始未除面积的净热，在零温差处得到 $\partial_d\mathbb E Q_T= M^2T/2-\mathbb E[\partial_d S_T]$。这同时证明该导数存在并保留原端面的符号、面积和时间因子。
- 仍须把热源导数的期望识别为平衡二时热源相关的积分。这里的支配和微分没有提供这个等式，未取长时间或体积极限。

两份本地检出均通过 Lean 4.29.0 聚合构建及 166 个声明的公理审计。60 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `a766ef10eae7c93c159ad805742014a6b6a8fdacc5df490f09d9adf368917a4b`。公理输出逐字一致，SHA-256 为 `0d63b5186c9c8b81454b7897b50950a3be853eb6c5b9488b8f857872e866713a`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 从真实轨道的重启公式到短窗初态分布的变化

- 目标仍是论文 response.tex 第 20–29 行的有限时间 Duhamel 配对。本轮处理初态先演化一小段时间，再通过真实偏置浴传播到任一后续网格时刻的步骤。
- [ThermalRestart.lean](../../lean/SlabHeat3D/ThermalRestart.lean) 将原浴未来增量的连续实现和原轨道的积分方程接在一起。对每个给定的确定时刻，几乎每条轨道都能同时在所有后续时刻重启。任意过去可测的观测与整条未来浴独立，由此得到真实相空间边缘律的传播式。
- [SourceWindows.lean](../../lean/SlabHeat3D/SourceWindows.lean) 对原来的二次端面热源逐时验证可积性，并在任意有限网格上证明精确求和公式。各项均为同一个短窗的出窗律与原 Gibbs 律之差，作用在该项真实的后续偏置转移期望上。
- [FirstWindowDrift.lean](../../lean/SlabHeat3D/FirstWindowDrift.lean) 从原可加驱动方程提取确定性漂移。有限时窗内，真实漂移对所有物理温差有通用的可积上界。对全局 Lipschitz 的 C¹ 测试，补回漂移后期望的首阶时间系数等于初态测试梯度作用在原微观漂移上的 Gibbs 期望，对浴温无依赖。
- 对紧支撑 C¹ 测试，利用平衡定态性，在短窗出窗律与原 Gibbs 律的差中扣除“同一初态只加偏置布朗增量”与“同一初态只加零偏置布朗增量”这两个期望的差，所得余项除以窗长趋零。该结论没有用离散分裂近似取代原微观轨道。
- 有限网格传播已适用于热源。短窗余项的极限目前只对上述测试类成立。要在网格求和中得到相关函数，还须识别纯浴增量的高斯首阶项，并控制真实的后续转移期望作为测试函数时的余项，包括网格细化。这里没有声称已取得测度的全变差导数或完成 Duhamel 识别。

[短窗纯浴增量的高斯计算](FIRST_WINDOW_GAUSSIAN.md)另列纸面证明。原 Gibbs 律下纯浴密度差商的候选极限为 $d\sigma$，给出同时支配其 $L^1$ 和 $L^2$ 极限的显式高斯界，并说明紧支撑测试与真实传播热源之间尚缺哪项估计。这部分不计入 Lean 声明数。

同一笔记后半给出传播测试 $P_u^df$ 的初态一阶导数与能量增长的纸面估计，利用 Hamiltonian 的凸性控制短窗两端点间的梯度，再由每个固定时间的右导数积分，导出原多项式测试及净热的有限时间响应。对应的 Lean 接合均在笔记末尾单列，尚未计为机器证明。

两份本地检出均通过 Lean 4.29.0 聚合构建及 177 个声明的公理审计。63 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `3f637e0855c6fd40cc200cfbca873a0a138807b28246f689bcb75bb2c8183d95`。公理输出逐字一致，SHA-256 为 `bb86958a31bd325e94fa79a905797ac150c01a54aff785e1143aac0605150650`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 原 Gibbs 律下短窗纯浴分布

- 当前目标是三维原净热在有限时间上的响应公式。
- 本轮关口是从真实两端面增量得到纯浴状态的分布，并识别其一阶温差热源。
- 直接计算 Gibbs 动量平移后的密度，在各端面上对独立标准正态增量积分。
- 此处用到真实初态与两端面整组增量的乘积律。后续传播测试的初态微分另行处理。
- 固定有限板、有限时间，核对零温度端点和左右端面的系数。所需平方可积性针对原 Gibbs 概率。
- [KickGaussian.lean](../../lean/SlabHeat3D/KickGaussian.lean) 对每个端口完成配方并积分。[BathKickLaw.lean](../../lean/SlabHeat3D/BathKickLaw.lean) 对原 Gibbs 动量做平移，从真实初态与标准化原浴增量的乘积律出发，证明全体纯浴状态的推前测度等于原 Gibbs 律乘以显式密度。证明包括 $|d|=2$ 时的零振幅端口。
- [KickScore.lean](../../lean/SlabHeat3D/KickScore.lean) 将两种密度在同一窗长的差除以窗长，证明其与 $d\sigma$ 之差的平方在原 Gibbs 律下积分趋零。一个平方可积的上界对邻近零的窗长、全部物理温差和原两端面共用。端面互不重合保证端面动量平方和至多为原能量的两倍。
- [WeakWindow.lean](../../lean/SlabHeat3D/WeakWindow.lean) 将该极限与任意 Gibbs 平方可积测试配对。再用原轨道上已经证明的漂移相消，对于每个紧支撑 $C^1$ 测试，真实出窗均值相对初态的右时间导数为 $d\int \sigma f\,d\mu$。这是初始时刻的原演化结论。用于有限时间 Duhamel 公式的 $P_u^df$ 一般失去紧支撑，仍需为它支付漂移余项。

两份本地检出均通过 Lean 4.29.0 聚合构建及 188 个声明的公理审计。67 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `4b3d3091d17d4572d1dd239684c4fa54da5e4b69de62d4cee8c776bc4ae49b4f`。公理输出逐字一致，SHA-256 为 `414d8a838fe5db2e09986df75cf8b2d05f9d80670402f6f4a49ceb55d70e2a35`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 将真实传播热源代入短窗纯浴项

- 当前目标是原净热的固定体积、有限时间响应。
- 本轮消除纯浴首阶式对后续热源测试的平方可积性要求，并建立比较四条实际轨道所需的估计。
- [ThermalEnergyTail.lean](../../lean/SlabHeat3D/ThermalEnergyTail.lean) 将轨道能量平方根界分成确定性初态项与未来浴项。后者在任给指数系数下有可选的有限指数矩，对同一浴样本和全部初态同时成立。
- [PropagatedSource.lean](../../lean/SlabHeat3D/PropagatedSource.lean) 从原微观积分方程控制同浴、不同初态的轨道。对任意给定初态，端面热源在浴律下可积。其均值至多按初态能量线性增长，故在原 Gibbs 律下平方可积。两初态间的热源差还有一个仅依赖未来浴的可积因子。
- 尝试限于有限板、有限后续时窗。对同一浴、同一球内的四个初态，[FlowIncrements.lean](../../lean/SlabHeat3D/FlowIncrements.lean) 将两个源增量之差控制为位移之差和一个二次交叉项。该局部常数允许依赖浴样本，只用于逐路径极限。
- 代回真实测试后，propagated_bathOnly_score 给出纯浴部分的极限为 Gibbs 律下带号热源与传播热源的配对。完整短窗尚须比较补回漂移后的两个传播增量，并对原初态与原浴取期望。

两份本地检出均通过 Lean 4.29.0 聚合构建及 196 个声明的公理审计。69 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `fd29225da17626f5f9167cc7ea964e0d5aa1db01bc622dbe92a5b9eb23c7a5f0`。公理输出逐字一致，SHA-256 为 `cacb77b6c3b1bbe84dabedb6f82226f645e117e73bb58c049d4f1f8a091d2bb1`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 原净热的有限记录恒等式

- 当前目标是 [response.tex 第 7–13 行](../../papers/three_dimensional_fourier/sections/response.tex) 与 R1 式 (1) 在原三维有限板上的完整响应公式。
- 关口是将偏置与零偏置短窗中的确定性漂移同时补回，再把出窗律的导数作用在真实的后续二次端面源上。
- [PropagatedDrift.lean](../../lean/SlabHeat3D/PropagatedDrift.lean) 对每个真实样本证明两个归一化漂移增量趋于同一个初态力，并用真实四轨道估计得到传播热源的相消。[WindowEnvelope.lean](../../lean/SlabHeat3D/WindowEnvelope.lean) 对原出窗状态与纯浴状态同时控制能量平方根的指数矩，并给出漂移位移除以时间的平方可积上界。
- [MeanWindow.lean](../../lean/SlabHeat3D/MeanWindow.lean) 分别对未来浴与原准备律使用支配收敛，证明传播后漂移校正的均值相消。[SourceDuhamel.lean](../../lean/SlabHeat3D/SourceDuhamel.lean) 接入精确纯浴配对、平衡律、真实重启与 Fubini，得到任意非负时刻 $m_d'(u+)=d\,\mathbb E[\sigma(X_0)\sigma(X_u^d)]$。这里 $m_d(u)=\mathbb E\sigma(X_u^d)$。
- [FiniteSourceResponse.lean](../../lean/SlabHeat3D/FiniteSourceResponse.lean) 用固定窗连续性积分时间右导数，再以分部积分产生权重 $T-u$。[PhysicalHeatResponse.lean](../../lean/SlabHeat3D/PhysicalHeatResponse.lean) 在同一时窗验证偏置相关随 $d\to0$ 收敛，并直接在原净热均值中求双侧导数。有限偏置等式取 $|d|\le1$，足以覆盖零点两侧。
- 代回 R1 式 (1)，对任意 $T>0$，面积 $D=M^2$，$J_T(Q)=\partial_d\mathbb E_d Q_T|_0/(DT)=\mathbb E_0 Q_T^2/(2DT)\in[0,1/2]$。它也等于 $1/2-D^{-1}\int_0^T(1-u/T)\langle\sigma,P_u\sigma\rangle_\mu\,du$。先前的终点伴随界同时适用。没有取无限时长、板尺寸或低温极限。原文第 20 行对一般多项式测试的主张强于本轮热源结果，特别是用于截面储能 $W_j$ 时仍须验证。

两份本地检出均通过 Lean 4.29.0 聚合构建及 216 个声明的公理审计。75 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `c8ed28f9ead5932cac21898cf43ada90cd53e28eed45a624efe8f4b11efd0832`。公理输出逐字一致，SHA-256 为 `211ca70ea2839a316fd3e1857fb9fe69e2b59e626e5fe192a2142e3a997dfd28`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 任意截面的守恒恒等式与平衡涨落比较

- 当前目标是 [response.tex 第 40–68 行](../../papers/three_dimensional_fourier/sections/response.tex)的原截面储能比较，以及 [R25 式 (228)](../rounds/ROUND25_POSITIVE_WIDTH.md)的真实板恒等式。
- 本轮关口是带号浴热和截面体流之间的精确路径差，保留原键方向、两端各半的键能与两个端时刻。
- [SectionStorage.lean](../../lean/SlabHeat3D/SectionStorage.lean) 将势能对加权动量方向的导数与加权势能对实际速度的导数逐键比较。横向键和未跨测量面的法向键全部抵消，仅剩指定截面的原电流及其符号。
- [PlaneHeatBalance.lean](../../lean/SlabHeat3D/PlaneHeatBalance.lean) 从原积分方程证明每个内点的动能变化加内力功为零。两面剩余项恰为原净热，逐条轨道给出 $Q_T-Y_j(T)=W_j(X_T)-W_j(X_0)$。[MeanSectionCurrent.lean](../../lean/SlabHeat3D/MeanSectionCurrent.lean) 对每个真实测量面取平均，验证层权重 $1/2-r/n$，得到 R25 式 (228) 及唯一的 $1/n$ 系数。该式在这里针对原相互作用板。
- [PlaneFluctuation.lean](../../lean/SlabHeat3D/PlaneFluctuation.lean) 证明 $|W_j|\le H/2$，在真实 Gibbs 律下验证平方可积，并给出有限偏置下原截面热的均值恒等式。以相同 Gibbs 均值中心化两端储能，归一化均方根差至多 $2\sqrt{\mathrm{Var}_\mu(W_j)}/\sqrt{2M^2 T}$。[StorageConvexity.lean](../../lean/SlabHeat3D/StorageConvexity.lean) 证明原 Hamiltonian 与任意单坐标线性倾斜的强凸不等式，动量系数为一，位置系数为 $\nu^2$，均无尺寸损失。
- 尚须在原 Gibbs 律下证明 $\mathrm{Var}_\mu(W_j)\le C(n+1)M^2$，并将零温差 Duhamel 公式用于终点储能。上述较粗的能量界只用于有限板可积性。强凸性本身没有在 Lean 中推出 Brascamp–Lieb 方差不等式。固定板 DC、跨板极限和⑥.7的累计漂移仍分别开放。

两份本地检出均通过 Lean 4.29.0 聚合构建及 230 个声明的公理审计。80 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `9c38497d4f5753e844c8d24535bd4f8084b5615526e99ed58605f5cc8f7c34cf`。公理输出逐字一致，SHA-256 为 `b7c1776abc47f427bc2d06cb531c5d5e6fab061ded4723abdace97b117f61cf6`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 原 Gibbs 位移尾界与截面储能梯度

- 当前目标是论文[截面储能命题](../../papers/three_dimensional_fourier/sections/response.tex)中的尺寸一致误差。本轮处理每个截面的 $\mathbb E_\mu|\nabla W_j|^2$。
- 在归一化的三维 Gibbs 律中，[GibbsPositions.lean](../../lean/SlabHeat3D/GibbsPositions.lean) 对指定格点的奇次幂做坐标分部积分。原密度的多项式加权导数绝对可积，两端边界项消失。
- [SummedPositionMoments.lean](../../lean/SlabHeat3D/SummedPositionMoments.lean)按键合并相邻格点的力，奇次幂的单调性给出总偶矩递推。[SitePositionMoments.lean](../../lean/SlabHeat3D/SitePositionMoments.lean)在所考察阶的偶矩最大点应用同一分部积分式和偶次幂的凸性，得到每个格点的 $\nu^{2k}\mathbb E_\mu q_i^{2k}\le\prod_{r=0}^{k-1}(2r+1)$。两个端面也满足此界。
- [SiteDisplacementTail.lean](../../lean/SlabHeat3D/SiteDisplacementTail.lean)对正项级数取积分，得到 $\mathbb E_\mu e^{\nu^2 q_i^2/4}\le2$，故对 $R\ge0$ 有 $\mu(|q_i|\ge R)\le2e^{-\nu^2R^2/4}$。取 $\nu>0,\ g,\epsilon\ge0$，对固定的钉扎强度 $\nu$，该界与板尺寸、格点、$g$ 和 $\epsilon$ 无关。
- [StorageGradient.lean](../../lean/SlabHeat3D/StorageGradient.lean)按自由法向端点和周期横向键计数，证明 $\sum_b (v_{b^+}-v_{b^-})^2\le12\sum_i v_i^2$。对 $0\le\epsilon\le1$，把二阶、六阶位移矩与动量二阶矩代入真实 $W_j$ 的微分，得到 $\mathbb E_\mu|\nabla W_j|^2\le (n+1)M^2[1+(8\nu^4+384g^2)/\nu^2+120/\nu^6]$，对每个截面成立。
- 回到原误差式，仍需证明 $\mathrm{Var}_\mu(W_j)\le C(n+1)M^2$，并核对温差导数对终点 $W_j$ 的作用。已核对一维仓库的 [scaledPoincareProperty](https://github.com/walu7827/pinned-phi4-kinetic-bridge/blob/2bcd9573ad9d561f328a2455b5e086e1d9a25063/lean/PinnedPhi4/B1/GibbsWeakCaccioppoli.lean#L1300) 与其定义。该证明使用一维周期链的位置边缘律。若复用它，需将生成元的紧支撑光滑函数稠密性及相应 Bochner 估计落实到三维板的 Gibbs 律，并包含动量贡献。这里的位移偶矩与梯度界直接来自原 Gibbs 律，没有调用这个一维结论。

两份本地检出均通过 Lean 4.29.0 聚合构建及 244 个声明的公理审计。85 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `4b0668bdba5360bdda43a85e53753041aba77741077e474d31cc10290d717971`。公理输出逐字一致，SHA-256 为 `0c4a70e40f99636befaa70d1119606779c0c82dadf9e76c9f3650abccdcd0566`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 两份原 Gibbs 样本的截面储能比较

- 当前目标是 $\operatorname{Var}_\mu W_j\le C(\nu,g)(n+1)M^2$。本轮从两个独立样本的原势能出发，[纸面证明及常数](PLANE_STORAGE_VARIANCE.md)保留了实际截面、面积和全部键。
- 原关口是对所有其他格点求和仍不损失体积因子。对两个位移场的中点 $s$ 与半差 $r$，[ReplicaSlab.lean](../../lean/SlabHeat3D/ReplicaSlab.lean) 化简真实 Gibbs 权重，按原板键重数接入[有限符号求和](../../lean/SlabHeat3D/ReplicaSigns.lean)。
- [ReplicaIntegration.lean](../../lean/SlabHeat3D/ReplicaIntegration.lean)在定中点密度下证明所有坐标单项式可积，并由保持 Lebesgue 测度的逐坐标符号翻转证明奇次幂两点积分非负。[ReplicaWard.lean](../../lean/SlabHeat3D/ReplicaWard.lean) 在所有差值坐标同时平移的方向严格分部积分，键力在该方向消失。
- [ReplicaRow.lean](../../lean/SlabHeat3D/ReplicaRow.lean) 证明 $D_i=\nu^2r_i+\epsilon r_i^3$ 的正相关矩阵行和至多 $K$ 乘以定中点配分函数，其中 $K=(\nu^2+3/(2\nu^2))/2$。[ReplicaQuadratic.lean](../../lean/SlabHeat3D/ReplicaQuadratic.lean) 以该界控制带任意实系数的线性、三次位移之和。
- [ReplicaPlane.lean](../../lean/SlabHeat3D/ReplicaPlane.lean) 将此结果代入真实带号截面势能的两样本差。[ReplicaMidpoint.lean](../../lean/SlabHeat3D/ReplicaMidpoint.lean) 在两份原 Gibbs 律的乘积上证明中点各格点的偶矩界及截面系数平方和的线性体积界。两步均对所有截面、$0\le\epsilon\le1$ 成立。
- 还需用原乘积测度的线性换元及 Fubini 将上述两个实际积分接合，并计入独立动量的方差。完整储能方差的 Lean 定理、终点储能响应及增长时窗结论均未由上述定理单独给出。

两份本地检出均通过 Lean 4.29.0 聚合构建及 263 个声明的公理审计。93 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `6d8dfe35afb1548aef64d354c49903968e2afab33644296a449e9da165933e53`。公理输出逐字一致，SHA-256 为 `d2fa649031a66e63c0c4f6f1b4ba946fdf78c23770aca403f9e6d95dfebbc948`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 任意真实截面的储能方差与涨落误差

- 当前目标是论文[任意测量面储能命题](../../papers/three_dimensional_fourier/sections/response.tex)的平衡涨落侧，对每个实际截面和完整 Gibbs 准备证明指定时长的误差。
- 原关口是把上轮固定中点的带权积分变回两个独立的原样本，并计入动能。此前的逐路径守恒、梯度界与强凸性均未单独完成这一步。
- [GibbsProduct.lean](../../lean/SlabHeat3D/GibbsProduct.lean)证明真实三维 Gibbs 律分解为带原配分因子的位置律和各格点独立的标准高斯动量。[ReplicaTransport.lean](../../lean/SlabHeat3D/ReplicaTransport.lean)对两个位置样本实施线性变量变换与 Tonelli，保留雅可比、中点势能因子及差值权重。[PositionPairVariance.lean](../../lean/SlabHeat3D/PositionPairVariance.lean)将定中点估计与原乘积样本上的系数期望接合。
- 正确性核对覆盖原两浴轨道、两个自由端面、周期键重数、正负半权重、$\nu>0,\ g\ge0,\ 0\le\epsilon\le1$。[KineticStorageVariance.lean](../../lean/SlabHeat3D/KineticStorageVariance.lean)直接积分标准高斯的平方和四次幂，证明动量项方差为 $N/8$，其中 $N=(n+1)M^2$。位置和动量独立，方差相加无交叉项。
- [UniformPlaneStorage.lean](../../lean/SlabHeat3D/UniformPlaneStorage.lean)中的 physical_plane_storage_variance 对每个截面给出 $\mathrm{Var}_\mu W_j\le NC(\nu,g)$。常数的显式表达见[双样本证明式 (1)](PLANE_STORAGE_VARIANCE.md)。没有假设混合、Poincaré 不等式或跨截面独立性。
- 代回原命题，physical_uniform_plane_fluctuation 无条件给出 $|\sqrt{F_T(Y_j)}-\sqrt{V_T}|\le \sqrt{2C(\nu,g)(n+1)/T}$，$T>0$。它对 $T/(n+1)\to\infty$ 的涨落比较直接给出衰减。在 $T$ 与 $n$ 同阶时，此界本身不保证偏差趋零。响应一侧尚须将零温差导数作用于终点 $W_j(X_T)$，并与已验证的终点伴随源配对。穿越时间、固定板 DC 和⑥.7的累计漂移没有在此取极限。

回到论文的响应侧，下一条需要的等式可以只针对截面储能来证。令 $f_j=W_j-\mu W_j$，并令 $P_u$ 为原等温板的转移期望，则所需结论是
\[
 \left.\partial_d\,\mathbb E_d f_j(X_T)\right|_{d=0}
   =\int_0^T \langle \sigma,P_u f_j\rangle_\mu\,du .
\]
[终点伴随源](../../lean/SlabHeat3D/EndpointAdjoint.lean)已给出这个配对的范数界 $\sqrt{M^2T}\,\|f_j\|_{L^2(\mu)}$。结合新方差界及 $Q_T-Y_j=W_j(X_T)-W_j(X_0)$，这将控制截面响应误差。当前开放的是上式左侧与右侧的识别。

两份检出分别独立通过[物理命题核对](../../lean/PhysicalStatementChecks.lean)。核对文件直接展开净热的原期望和二时刻源积分，检查双侧导数存在及其确切数值，同时将储能常数放在尺寸、非线性强度、截面及时窗的所有量词之前。文件的 SHA-256 为 `bb06c4f6059c08778ae20b1ee37fdf6be1f4d95b97c60cb4c2e8c21e2a98f5ad`。在发布检出中另行运行 `lake env leanchecker --verbose SlabHeat3D.PhysicalHeatResponse` 和 `lake env leanchecker --verbose SlabHeat3D.UniformPlaneStorage`，两个模块均通过 Lean 4.29.0 内核从各自导入环境重查。

两份本地检出均通过 Lean 4.29.0 聚合构建及 276 个声明的公理审计。98 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `3166bda0422b3213dc0ae949dd15796cc2d1279ed1b1cd4833e77f851804c7b3`。公理输出逐字一致，SHA-256 为 `8ad6d3a2892e19b0157f14fb6168dd2237365e71f6ab3fd595ab2228effd3fda`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 终点储能的温差导数和截面响应

- 当前目标是在同一三维 Gibbs 准备与原热浴下证明有限时窗的截面响应误差。
- 原关口是将论文 response.tex 的终点储能温差导数识别为端面源的时间配对。
- 本次以截面储能作为真实传播观测量，核对短窗分布的带号变化，再沿原轨道的重启公式积分。
- 已有积分源配对与储能方差分别控制右边和归一化常数，尚须将两者用于左边的实际温差导数。
- 只处理原有限板、真实储能、有限时窗，并保持尺寸一致误差所需的全部量词。
- 本轮开工时，上述动力学识别尚未形式化。

[终点储能](../../lean/SlabHeat3D/TerminalStorageResponse.lean)现已在同一相互作用 Gibbs 初态与真实双热浴下满足
\[
  \partial_d \mathbb E W_j(X_T^d)|_{d=0}
    = \int_0^T\!\langle\sigma,P_u W_j\rangle_\mu\,du.
\]
[传播后的储能](../../lean/SlabHeat3D/PropagatedStorage.lean)由能量包络控制。[短窗漂移差](../../lean/SlabHeat3D/StorageWindow.lean)在 Gibbs 与浴噪声两重平均中一阶相消。[有限温差恒等式](../../lean/SlabHeat3D/FiniteStorageResponse.lean)先在 $|d|\le1$ 成立，随后对温差从两侧取极限。有限板、有限时窗的中间控制常数允许依赖几何和时长。最终估计的尺寸一致性来自平衡配对与储能方差。

由时间反演和原浴热均值可得 $\mathbb E_0 S_T=0$。[终点配对估计](../../lean/SlabHeat3D/TerminalPairBound.lean)因此只使用中心化储能，其上界为 $\sqrt{M^2T\,\operatorname{Var}_\mu W_j}$。对原截面与浴热的差求导并除以 $M^2T$，得到 $|J_T(Y_j)-V_T|\le\sqrt{C(\nu,g)(n+1)/T}$。与原涨落误差合并即得[论文截面储能命题](../../lean/SlabHeat3D/UniformPlaneResponse.lean)，覆盖所有 $\nu>0,g\ge0,0\le\epsilon\le1,j<n,T>0$。

在 $T=ns,\ s\ge1$ 时，由 $0\le V_{ns}\le1/2$ 可将平方根之差还原成[未开方二阶矩及响应的最大误差](../../lean/SlabHeat3D/TransitPlaneReadings.lean)，上界 $K(\nu,g)/\sqrt{s}$。误差在任意增长穿越次数的板序列上趋零。该结论没有假设或给出 $V_{ns}$ 本身收敛，对固定 $s$ 也不声称误差消失。下一处需识别的物理量是原浴热相关函数在穿越时间单位下的值。固定板直流、指定碰撞算子及⑥.7累计漂移均未由此证明。

### 原 Gibbs 生成元的端面耗散与穿越时间单位

- 当前目标是识别真实浴热读数的极限。
- 本步处理 microscopic.tex 中原相互作用 Gibbs 空间的端面源与耗散等式。
- 在光滑紧支撑测试上对原 Hamilton 项和两面二阶项分部积分，同时核对把时间换成穿越次数后原热源的系数。
- 使用已经验证的原生成元、Gibbs 密度、端面动量单位方差以及原带三角权有限记录公式。
- 先明确紧支撑测试范围。传播后函数与完整生成元定义域上的推广需要另外证明。
- 开始时尚未在 Lean 中把带号端面源及两面耗散以原时间尺度接入增长记录估计。

两份本地检出均通过 Lean 4.29.0 聚合构建及 304 个声明的公理审计。107 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `b8820cb29d6276a96cf713bc03f805a23468d7c9f959dff3774e250103427b4c`。公理输出逐字一致，SHA-256 为 `610ad427191cb6bd7b0368034dc9eccccff29118d6b781029c62570aa38e452f`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

本次截面结果还在两份检出分别执行了五项原物理命题核对。核对文件 SHA-256 为 `05d11ce111aecf06d6061f5f2b5ce4e4e704af3da7dd5c83ab0af4eb6d22e737`。发布检出的 Lean 内核另行重放终点导数、截面储能及增长记录三个模块，退出码为零。

取 $D=M^2$，$T=ns$，$B=\sqrt{n/D}\,\sigma$，$U_r f(x)=\mathbb E_x f(X_{nr})$。由[原转移期望的时间换元](../../lean/SlabHeat3D/TransitTriangle.lean)，穿越单位下的三角公式为
\[
 J_{ns}(Q)=V_{ns}=\tfrac12-\int_0^s(1-r/s)\langle B,U_r B\rangle_\mu\,dr .
\]
公式对每块有限板、每个 $s>0$ 都成立。缩放同时作用于时间和两次出现的热源。

[Gibbs 增长估计](../../lean/SlabHeat3D/GibbsTemperate.lean)将光滑函数及其各阶导数的多项式增长控制化为原相互作用 Boltzmann 权重下的绝对可积性。[原生成元的分部积分](../../lean/SlabHeat3D/GibbsGreen.lean)因此能直接使用未截断多项式。在 Gibbs 配对中 Hamilton 漂移的二次型为零，每个真实热浴只贡献该端面动量方向的一阶导数平方。具体地，$X_i=\sqrt n\,\partial_{p_i}$、$h_i=\eta_i p_i/(2\sqrt D)$ 时，
\[
 \langle f,-nL_0f\rangle_\mu=\sum_i\|X_i f\|_\mu^2,\qquad
 \langle B,f\rangle_\mu=\sum_i\langle h_i,X_i f\rangle_\mu,\qquad
 \sum_i\|h_i\|_\mu^2=\tfrac12 .
\]
[带号端面配对](../../lean/SlabHeat3D/TransitSource.lean)保留两面及其符号。对 $2\langle B,f\rangle_\mu h_i-X_i f$ 求平方、积分并求和，直接给出[原热源的耗散界](../../lean/SlabHeat3D/TransitSourceCost.lean)
\[
 2\langle B,f\rangle_\mu^2\le\langle f,-nL_0f\rangle_\mu.
\]
适用对象为各阶导数具有多项式增长的光滑测试，包含非紧支撑多项式。通过固定某一阶的可积上界完成每次分部积分，中间常数可以依赖有限板。最后的系数 \(2\) 对尺寸、温差导数的观测时长及模型参数一致。独立命题核对直接以原截面储能作为非紧支撑测试。

这里验证的是原微分表达式在上述测试上的耗散等式。论文中的传播耗散预算
$\int_0^s\sum_i\|X_i U_r f\|_\mu^2\,dr\le\|f\|_\mu^2/2$
还需要把真实转移期望与闭生成元及其耗散型接通。当前工作也未构造跨尺寸多项式校正 $p_n,z_n$，未证明 $V_{ns}$ 收敛至指定动理学电导。

两份本地检出均通过 Lean 4.29.0 聚合构建及 320 个声明的公理审计。112 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `0cc3bac2b65038a6b84c66d7f7594fdafda258fbe08a48b6b51e92e3af7ac067`。公理输出逐字一致，SHA-256 为 `8bddbf14b238b91812e16913373cd4312e15f320513c4b5329e299c0c300e0aa`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

两份检出分别用原物理量展开同一文件中的 7 个 Lean example，均通过。该文件 SHA-256 为 `f0239239a37aabebdb03f2b0a8fb7557a06100c8cd0ecb1536df70e39436d457`。公理审计在各自锁定的环境中分三组执行同一 Audit.lean 的全部声明，按源码顺序拼回，之前的 304 行输出保持逐字节一致。发布检出的五个新增模块另经 Lean 内核重放，退出码为零。

### 原带号热源在增长记录中的两项误差

- 目标为真实有限时浴热与候选静态电导之间的误差。
- 所需上界为准备误差随穿越次数按逆平方根下降、残差的代价按平方根增长，系数与尺寸无关。
- 对原端面源先直接使用任意前缀时长的终点配对界，再对前缀积分恢复三角权。
- 该路线调用已证明的 Gibbs 终点伴随源范数，另需真实微观转移作用于试探多项式的生成元积分恒等式。
- 保留每块板、真实热浴、带号源及试探函数的 Gibbs 二范数。不假设已经构造跨尺寸试探序列。
- 开始时仅有测试函数上的静态耗散等式，尚未接到准备项和残差项的时间尺度。

令 $D=M^2$、$B=\sqrt{n/D}\,\sigma$、$U_r=P_{nr}$，并记 $c_f(r)=\langle B,U_r f\rangle_\mu$。对于每个可测的 $f\in L^2(\mu)$，已在同一条真实平衡轨道上证明
\[
 \left|\int_0^a c_f(r)\,dr\right|\le\sqrt a\,\|f\|_2,\qquad
 \left|s^{-1}\int_0^s c_f(r)\,dr\right|\le s^{-1/2}\|f\|_2,
\]
\[
 \left|\int_0^s (1-r/s)c_f(r)\,dr\right|\le \tfrac23\sqrt s\,\|f\|_2 \quad(s>0).
\]
第一式把原端点伴随源估计用于物理时长 $na$。面积和层数恰好消掉。对所有前缀积分再积分得到最后一式，系数来自 $s^{-1}\int_0^s\sqrt r\,dr$。由此论文 (record) 所需两个**标量**代价可分别作用于试探 $p$ 和残差 $z$。这一推导没有使用传播后的梯度，也没有证明整个生成元定义域上的耗散估计。见[真实源的前缀积分](../../lean/SlabHeat3D/TransitPrefixes.lean)和[热记录的两项代价](../../lean/SlabHeat3D/TransitRecordCosts.lean)。

为接上生成元，取同一初态、同一热浴实现上的真实端点 $X_t$ 和仅加入浴增量的端点 $Y_t$。对于光滑且各阶导数至多多项式增长的 $p$ 以及 $|d|\le2$，已证明
\[
 [p(X_t)-p(Y_t)]/t\longrightarrow Dp(X_0)b(X_0)
 \quad\hbox{于 }L^2(\mu\otimes\mathbb P_{\rm bath}).
\]
[漂移证明](../../lean/SlabHeat3D/TransitTrialDrift.lean)复用已有逐轨道公式，以真实单位时窗两种端点共同的能量上界支配差商。上界只需对每块固定板平方可积。它也给出与该次实验任意平方可积观测量的加权极限。[浴增量联合律](../../lean/SlabHeat3D/BathKickLaw.lean)保留初态，给出 $(X_0,Y_t)$ 与 $(x,x+\sqrt t\,v_d(w))$ 的同分布，其中 $(x,w)$ 服从 Gibbs 与独立标准端口正态的乘积律。这个联合律允许初态权重。

[同一正态样本上的二阶展开](../../lean/SlabHeat3D/TrialKickTaylor.lean)进一步证明，对每个初态和每个固定端口向量，减去线性增量后，纯浴差商趋向 $D^2p(x)[v_d(w),v_d(w)]/2$。这是联合律右侧固定高斯样本的极限，不是原布朗路径上 $W_h/\sqrt h$ 的逐轨道极限。逐点 Taylor 展开本身也不交换积分和极限。

**尚未接合的原式。** 对 $z=B+nL_0p$，要从上述两项代价推出 $|V_{ns}-(1/2-\langle B,p\rangle)|$ 的完整估计，仍须把纯浴增量平均后的二阶导数识别为两端面对角项，并在实际重启过程积分得到 $c_p(t)-c_p(0)=n\int_0^t c_{L_0p}(r)\,dr$。还须从有限矩阵构造论文的跨尺寸试探并识别静态极限。本轮没有验证这些前提，没有改变 ⑥.7 累计漂移的状态。

两份本地检出均通过 Lean 4.29.0 聚合构建及 333 个声明的公理审计。117 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `fc3dd987a145ddd8a3a8e2135ab12fda81e40a9df305b4b83b2f75fe3a85c550`。公理输出逐字一致，SHA-256 为 `c51ac8243b38e7c8843d9ddc1724d98eb787fab54da5d9e56b7d455954bbffd1`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。
两份检出另行通过九项原物理命题核对，核对文件 SHA-256 为 `6d04b0f5b34c70908b3c833c08822fb743a9e0062d565a8a6778a0f4de6df3c3`。发布检出中 Lean 内核逐模块重查了前缀、两项代价、试探漂移、冻结浴联合律、方向 Taylor 展开和三角积分六个模块，退出码为零。

### 原微观浴增量的二阶平均

- 目标仍是把真实转移作用于有限板试探的带号配对接入热记录。
- 本轮攻关点是上轮保留的 Gibbs 与高斯乘积律下的极限交换和左右端面对角项。
- 用温和增长导数控制单位时窗上的 Taylor 余项，分别核算初态和浴向量的矩。
- 接回上轮真实联合律和真实漂移，检验原物理生成元的弱短时公式。
- 只使用固定板上的可积界，不将其误作跨尺寸的统一试探估计。
- 检验以两端面原温度系数、初态权重和实际微观转移为准。

**代回原式的结果。** 对真实微观路径 $X_h$、每个可测的 $a\in L^2(\mu)$、温和增长的光滑试探 $p$、$|d|\le2$，已证明
\[
 \lim_{h\downarrow0}\mathbb E\!\left[a(X_0)\frac{p(X_h)-p(X_0)}h\right]
       =\langle a,L_dp\rangle_\mu.
\]
[真实单步定理](../../lean/SlabHeat3D/WeightedGenerator.lean)保留未补偿的微观差商与整个生成元。纯浴中的线性项可积且平均为零。用 Taylor 余项的[多项式上界](../../lean/SlabHeat3D/KickWindowDomination.lean)及[真实 Gibbs 和高斯矩](../../lean/SlabHeat3D/KickProductMoments.lean)得到补偿差商的[共同平方可积上界和均方收敛](../../lean/SlabHeat3D/KickGaussianLimit.lean)。[端面协方差](../../lean/SlabHeat3D/KickFaceCovariance.lean)逐项去掉不同独立端口的交叉项，保留同端口的单位方差与实际振幅，所得两面系数恰为 $1+d/2$ 和 $1-d/2$。与任意初态权重的[真实浴配对](../../lean/SlabHeat3D/OneStepGenerator.lean)再接上已证的微观漂移。此处没有选用未知的逆或整域耗散假设。

**纸面接合与机器边界。** [有限板热记录推导](FINITE_SLAB_RECORD.md)把已证单步公式用于真实重启时的条件初态权重，再积分右导数。对任意上述 $p$ 它给出有限板热记录误差 $\|p\|_2/\sqrt{s}+(2/3)\sqrt{s}\|B+nL_0p\|_2$。纸面推导在固定板上不假设跨尺寸试探已经存在。本次 Lean 已验证到初时的真实生成元。将条件权重、任意时刻的源配对、单侧积分和三角权分部积分连起来仍须机器核对。论文的有限矩阵试探、残差衰减与静态极限识别也不在本批结论内。⑥.7 继续开放。

两份检出均通过十一项[物理命题核对](../../lean/PhysicalStatementChecks.lean)，包括把初态权重直接取为原带号端面源。文件 SHA-256 为 `2ec5f6169d6ea96fc50e3550e14cf805d7bbfddfd7a22a7daa0c7463e987e870`。两份检出也独立运行了[单端口温度核对](../../lean/FaceTemperatureChecks.lean)，固定 $d=2$、$n>0$，对每个横向位置，左、右端口动量平方的原浴二阶项分别为 $4$ 和 $0$。该核对文件 SHA-256 为 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

两份本地检出均通过 Lean 4.29.0 聚合构建及 346 个声明的公理审计。124 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `b38cd037171f214a8b4ed50830d78ec2e9fd1242a62d4a763c795234a4ef2e69`。公理输出逐字一致，SHA-256 为 `330d91608a7217f7650627ec9f1dd0ffaff00d0d1ccbc72b61d50ee01045e2eb`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

发布检出用 `leanchecker` 重查本批七个新模块，实际退出码为零。暂存差异核对时清除了两处行尾空格，随后两份检出均以最终源码重新构建并重跑两个物理核对文件。每份检出的 120 个项目 Lean 对象文件以及公理审计、两个物理核对输入，共 123 项 SHA-256 均与全面审计时逐项相同。两份指纹清单的 SHA-256 均为 `f0d1d5a93925d525caecde3e9cacc336208d1f8f053be4051c06177423673b31`。全面公理审计和内核重查对应这些完全相同的编译对象，没有重复执行这两项检查。

### 真实确定时刻重启与有限板热记录

- 上轮已在远端核实两次实质提交，原轨道的加权单步生成元已经过内核核查。
- 本轮目标是任意穿越时刻的真实源配对和原浴热记录的完整误差式。
- 固定重启时刻，将过去权重条件化在当时相点，以新鲜浴增量表示未来。
- 对真实一步差商使用已证的平方可积初态权重定理，再用连续性和单侧积分。
- 本轮不构造跨尺寸碰撞试探，也不调用整域半群梯度界。
- 核对时保留原电流、面积和层数因子，并将正式通过的部分与未接合部分分开。

**代回原热记录。** [确定时刻的加权重启](../../lean/SlabHeat3D/WeightedRestart.lean)将同一个过去权重表示成当前相点的平方可积函数；对每个固定时刻，所有未来热浴测试共用此函数。真实路径连续性和 Gibbs 定常性给出[配对的连续性](../../lean/SlabHeat3D/StationaryTrialPair.lean)。[全时积分公式](../../lean/SlabHeat3D/TrialDynkin.lean)将平衡生成元放回任意固定时刻的差商，从零积分至真实微观时间。

以 $B=\sqrt{n/M^2}\,\sigma$、$z=B+nL_0p$ 及 $g_p=1/2-\langle B,p\rangle_\mu$ 代回，[带符号恒等式及定量上界](../../lean/SlabHeat3D/FiniteSlabRecord.lean)给出 $|V_{ns}-g_p|\le\|p\|_2/\sqrt{s}+(2/3)\sqrt{s}\|z\|_2$。同一上界对原浴热线性响应成立。[截面时窗](../../lean/SlabHeat3D/TrialPlaneWindow.lean)将两种原截面读数同时控制在 $(K+\|p\|_2)/\sqrt{a}+(2/3)\sqrt{b}\|z\|_2$ 内，任取 $j<n$、$1\le a\le s\le b$，并保留截面储能估计的 $\varepsilon\le1$ 条件。详见[推导和适用范围](FINITE_SLAB_RECORD.md)。

**格点输入仍开放。** 对照论文附录与 S42、S56 的来源，下一步需在真实 Gibbs 多项式上验证 $K=-nL_0$ 与动量反演伴随的分次作用；有效二次矩阵稳定性、包含最高可达次数的弱配对估计及正宽度交叉极限仍待验证。当前结果对每块板、每个试探成立，不能单独给出一列小残差试探，也不识别静态配对的极限。⑥.7 未动。

两份检出独立通过十四项物理命题核对，包括任意时刻的原生成元配对、非线性浴热响应与热涨落的时间面积归一化，以及整个时窗的两种截面读数。该文件 SHA-256 为 `be541a2117d8d9f82e65afc03cf43130097820967cf86d5c7ef21941834bdfe7`。单端口温度核对也在两处执行，文件 SHA-256 为 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。两份检出中的 127 个项目 Lean 编译对象逐字节相同。

两份本地检出均通过 Lean 4.29.0 聚合构建及 362 个声明的公理审计。130 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `b1a19d35be62334311ef448dc87a0f76b33ed08d1d36b1270e1f8913fccb2fc6`。公理输出逐字一致，SHA-256 为 `4665983ed4a087f60d6f241488004ffbabe8af4f0305149cff36b413a1f1110b`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

发布检出另以 `leanchecker --verbose` 由内核重查本轮六个新增模块和改为公开三角核恒等式的 `TransitRecordCosts` 模块，七项均完成，退出码为零。

### 真实生成元的 Gibbs 伴随与试探多项式次数

- 上轮为实质进展。提交 a8e404b 已在三维远端核实，有限板原热记录已与试探残差接合。
- 本轮处理原试探构造中由真实多项式截断产生的最高次数，以及反向耦合的 Gibbs 配对。
- 先把已经验证的平衡路径反演代回真实微观导数，再以坐标多项式追踪四次势生成的次数。
- 目标接口是附录有效二次矩阵和 S56 式 (1036) 中的实际伴随与最高可达次数。
- 不假定全空间逆、有效二次矩阵稳定性或跨尺寸小残差；本轮无需另起数值模拟。
- 以真实生成元在 Gibbs 配对中的分次结论为验收，未控制的系数范数继续列为开放。

**代回原格点试探。** 在同一真实 Gibbs 空间上，\(P_d\) 的正交截断和其相邻分次都已构造。若 \(p\in P_{2k}\)，则最后可达截断严格固定完整 \(B-Kp\)。源 \(B\) 属于精确二次，且 \(\|B\|_2^2=n\)。对所有二次 \(q\) 以及精确四次 \(u\)，写 \(Sf=\sum_i q_i^3\partial_{p_i}f\)，其中 \(q_i\) 为位置坐标，上升配对为 \(+n\varepsilon\langle u,S q\rangle_\mu\)，返回为其负值。微分表达式、投影、原端面源的实际四次多项式与纸面符号均在[分次证明与原方程对照](GIBBS_POLYNOMIAL_GRADES.md)中逐项列出。数值试验没有参与这些恒等式的验证。

**边界。** 多项式芯上的 Gibbs 伴随、严格带宽及第一次带号配对已经得到。还须实现能量坐标张量、\(O_2,O_4\) 及 Gram 比较，继而控制第一次四阶传播返回、有效二次矩阵、增长次数误差和跨尺寸静态配对。这里尚未取得任一尺寸一致的逆估计，也没有对整个生成元定义域或⑥.7作出结论。

两份检出均编译通过 18 项直接物理命题核对及独立单端口温度核对。两份检查源码的 SHA-256 分别为 `b98158244c6ca2ab8f8c2bc7b4b1df5c98320b51b074bdc21817109a6d93e2ac` 和 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。其中四项新核对直接展开原边界热源、原正反向配对、最后可达截断及原生成元的四次势系数。138 个项目 Lean 编译对象经过实际文件逐字节比对。

**分别标注的纸面推导。** [能量坐标附注](GIBBS_POLYNOMIAL_GRADES.md)按 S20 的最高齐次项约定写出 \(R_2 C=-2\,\mathrm{Sym}\sum_i a_i^{\otimes3}\otimes C(\cdot,b_i)\)，给出 Hartree 对角自洽的有限板压缩构造及 \(\|R_2\|_{\rm HS\to HS}\le2\nu^{-3}\) 的无尺寸因子推导。下一步应检验这些实际张量依赖，并注意 S42 式 (557) 的乘 \(n\) 块使用准确的逆协方差。上述坐标构造和系数界尚未在 Lean 中复验，不计入本轮机器结论。

两份本地检出均通过 Lean 4.29.0 聚合构建及 414 个声明的公理审计。141 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `bbe104702fad89f5b149fae1a49ea09df0215a2084f3ab4ccb8c856aa5b7fb94`。公理输出逐字一致，SHA-256 为 `b190249753c92c4fc408bd64243ff67e5eee569caacf0ff3ef224697602c9f66`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

发布检出另以 `leanchecker --verbose` 重查本轮 11 个新增模块及公开已有精确漂移分解的 `QuarticHessian`。内核给出 12 项重查记录，实际退出码为零。

### 原开板的 Hartree 能量坐标和升阶系数

- 上轮为实质进展。远端 977c946 已验证实际 Gibbs 分次与二次、四次的正反向配对。
- 本轮关口是 S20 最高齐次项的能量坐标，以及附录指定的自洽刚度。
- 以原端面与横向弹簧构造有限板矩阵，用钉扎强制性求逆，随后验证升阶多项式的系数。
- 已有 Gibbs 投影只处理真实配对，尺寸一致的张量系数界必须在格点欧氏范数中另证。
- 不使用整密度比，不以 Hartree 刚度替换 S42 乘 n 的准确逆协方差。
- 发布前按原哈密顿量、实际次数、归一化和本轮验证边界逐项代回。

已将原开板刚度与原谐势能及其导数逐项对齐。对 \(3\varepsilon<\nu^4\)，从非负剖面空间构造唯一 Hartree 解，欧氏逆平方根范数至多 \(\nu^{-1}\)。在 \(H_*^{1/2}q,p\) 坐标中直接代回原非线性漂移，剩余立方力含准确的 \(3v_i q_i\) 补偿项。[源码和公式的逐项对应](HARTREE_TENSOR_RETURN.md)涵盖真实 Gibbs 的 \(O_2,O_4\)、\(\Pi_4 K O_2=-n\varepsilon O_4R_2\)、阶乘加权内积的显式张量伴随和维数无关的 \(48/\nu^6\) 系数平方界。

四阶生成元对每一张量位置作用 \(C^\top\)。对任意四次系数求真实谐漂移方向导数，恰好得到该系数生成元的多项式值。四阶传播取其连续线性算子的指数，验证半群律和每个时刻的能量导数。四个位置的两个端面耗散均保留。最终在附录指定的 \([0,n]\) 上得到 \(D_n\) 的配对恒等式以及 \(48n/\nu^6\) 的有限时间对角配对界。未假设积分的符号。不能用此界推断跨尺寸散射、真实 Gibbs Gram 一致性或有效逆稳定性。

下一步将这个真实四阶指数在三个位置向量和一个动量列上的相关性化为同一单粒子传播的乘积，保留变换配对中的交叉项，再估计其随体积和时间的变化。在新笔记末段已给出这一步的纸面置换计数（1 个重合同类、3 个交叉）以及如何用位置协方差的单个最大元控制整个配对。它没有计入本轮 Lean 结果，S4 (26) 的色散估计仍开放。真实 Gibbs 二次块继续使用精确协方差。S20 (173)、S42 原逆与边界源界、S56 (1036) 和静态识别仍待攻关；⑥.7保持开放。

两份本地检出均通过 Lean 4.29.0 聚合构建及 466 个声明的公理审计。155 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `f50604ff170a7d87e8522e701379d4c8f01ace7aac28d86de93a9c9f2214c62b`。公理输出逐字一致，SHA-256 为 `b5e19df7ad357459541c624bba23253181f33e106bf94bab93a20767bcc61e93`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

两个检出各通过 22 个物理命题复核例及独立的端面温差例。将这两个测试文件计入时共比对 157 项输入。以包源码清单映射到对象文件（包含聚合模块），两份检出的 151 项 .olean 文件 SHA-256 全部逐项一致，按模块路径和摘要计算的指纹为 d2da2d499347de858d60c33005d9d156ccb9fbc4894b31dd0928931bc5658125。未参与包构建的磁盘缓存副本不在此清单内。

发布检出以 leanchecker --verbose 独立重查本轮 14 个新增模块。核对全部模块名，实际退出码为零。

### 四阶返回的真实单位置传播与交叉配对

- 上轮为实质进展。已核实远端 6939c05 的有限板返回、实际指数及有限时间界。
- 本轮原关口为技术附录的四阶散射，当前有限返回配对估计随 n 增长。
- 将单粒子漂移传播写入四个位置的乘积，直接展开正负带号的返回配对。
- 保留同位置项、三项交叉与全部格点预算，估计只使用真实位置传播的最大矩阵元。
- 尝试边界为配对恒等式及其最大元界。S4 色散和带符号碰撞识别仍须分别验证。
- 结束时逐项代回原 D_n，区分已核验的缩小量和横纵比受限的未证上界。

[S4 原开板上的四阶返回与协方差](POSITION_COVARIANCE_RETURN.md)已从四个单粒子指数推得完整的 \(24(H^3Z+3H^2PQ)\) 求和，并通过平方和与有限 Cauchy–Schwarz 得到 \(48\nu^{-4}\|X\|_2\|Y\|_2\int_0^n m(t)\,dt\)。这里 \(m(t)\) 已识别为原 \((q,p)\) 坐标上 \(E^{qq}(t)H_*^{-1}\) 的最大绝对矩阵元。确定 \(m\) 不需要假设真实 Gibbs 密度比或有效逆。若在指定时间窗满足 S4 衰减，\(T\) 之后的真实配对界为 \(288K\nu^{-4}\|X\|_2\|Y\|_2(1+T)^{-1/6}\)，原积分的符号不固定。

每层 Hartree 剖面的横向平移不变性、原刚度在层测试上的复弱式、全部横向模式的法向自由端方程与两面摩擦、初始逆刚度列和相位均有 Lean 证明。精确的有限反演在每个格点恢复 \(M^2H_{ij}(t)\)。这把 (26) 中的传播对象从抽象输入降到了显式单层链。当下缺的是该链的跨尺寸色散估计，未把它声明为已形式化。在同一笔记中另给出用 \(e^{-\alpha\min(l,n-l)}\) 直接比较自由板和周期板的纸面论证，下一轮可从此形式化 (28) 的真实边界质量误差。六阶段目标未完成，⑥.7 保持开放。

两份本地检出均通过 Lean 4.29.0 聚合构建及 516 个声明的公理审计。170 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `29892440fe84aa51dad4196b5452809f0548f482bc15bb8476611270c95c22d3`。公理输出逐字一致，SHA-256 为 `ed1c1b6127467e9946b0dba3d02e95130079d08b6880f192bcd40f50dee52559`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

两个检出均通过 26 个物理命题例与独立端面温差复核。计入两个测试文件，共 172 项包与测试输入逐字一致。按源码对应清单核对两份检出的全部 166 个 Lean 对象（含聚合模块），逐项 SHA-256 相同。按模块路径及摘要计算的对象清单指纹为 7026f4a69c56eee8dae78589e7f823483d5150c2830ff7ca8d0c85d0fd307761。

发布检出另用 leanchecker --verbose 对本轮全部 15 个新增模块逐一重放，实际退出码为零；核对了每个模块的重放记录。

### 自由端与周期板的 Hartree 质量差

- 上轮属于实质进展，已核实远端 5c19583，原返回已由真实位置协方差控制。
- 本轮直接处理 S4 (28) 的逐层质量误差，其位置在 (26) 的有限反射传播以前。
- 接回跨端弹簧，构造同尺寸周期固定点，在端距离权重下对真实逆做比较。
- 需要保留横向周期与薄板重键。常数必须不依赖层数或端面积；不能在固定 epsilon 的估计中丢失小耦合一致性。
- 先证明点态 Green 比较，再消去自洽误差。若可行，将它直接代入内区截断及传播误差。
- 最后核对严格界、模型实现和未付的带边与振荡积分估计，继续保留 ⑥.7 开放。

[自由端质量、静态截断和传播误差的证明映射](HARTREE_BOUNDARY_LAYER.md)对应第四轮式 (28) 与式 (29) 之前的截断。周期参考仅用于确定同尺寸自洽常数。开板的带权正逆比较保留两根法向键、两端重数和原弹簧系数。镜面对称由原有限板自洽解的唯一性推出。

直接代回上一轮的原位置读数，真实阻尼传播与半径为法向键数五分之一向下取整的截短传播之差，在固定穿越时间窗内至多为尺寸一致的 \(A\varepsilon(1+t)^{-2}\)。证明同时计入初始逆刚度和随时间积累的刚度差。该差可从第四轮式 (26) 的待证色散部分中移出。尚须在截短的开板法向问题上控制两端反射、带边和三维振荡积分。真实 Gibbs 的 Gram 比较、碰撞识别、有效逆与端面源稳定性、增长试探函数的跨尺寸弱误差和静态极限均未因本步而闭合。⑥.7 仍开放。

两份本地检出均通过 Lean 4.29.0 聚合构建及 568 个声明的公理审计。182 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `1290627ade43258cb5d04745ccf9bfe8d50c31ea86bee2c2cb362ef0014bad73`。公理输出逐字一致，SHA-256 为 `7c54ddcedaee07005d736ad7188e344cb80ab9da95dca755dfa6a3d7dc896bb1`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

两个检出均通过 30 个物理命题例与另一个独立端面温差例。本轮四个新例检查单层、双层重键、截断保留的最后一层与零耦合传播。计入两个测试文件共 184 个输入逐字一致，全部 178 个源码对应的编译对象逐项 SHA-256 相同。按对象路径、零字节与各对象 SHA-256 顺序计算的综合指纹为 `4b48a29453537262baceafdacb0c727d6be1e1710bec86b7f6be0eb62ab16aea`。审计计入本轮全部 52 个新增公开定理。

发布检出用独立 `leanchecker --verbose` 重放本轮全部 12 个模块，逐一核对了模块名，实际退出码为零。

### 原阻尼位置协方差的 Laplace 预解式

- 上轮为实质进展，远端核对为 230dc45，(28) 和原读数的截断误差已有 Lean 证据。
- 本轮关口是第四轮 (29) 在实际截短开板上的精确预解式，以备 (26) 的反射传播估计。
- 对原轨迹的每个 Green 列做时间变换，保留有限上限的非零端项和初始逆刚度。
- 使用实际机械能、原两面摩擦和正钉扎；不得假设阻尼与刚度可交换。
- 直接尝试右半平面及横模链的方程。若仅验证实轴，须保留解析延拓等真实欠项。
- 收尾时逐项区分已验证的变换、带边与反射余项，以及尚未证明的色散与真实碰撞极限。

[三维原位置读数的完整变换与反射公式](REFLECTED_NORMAL_RESOLVENT.md)已在右半平面证明。实际 Green 初值给出二次矩阵多项式的右逆，两个面的摩擦保留在虚点系数 \(1-z\) 中。所有横模经真实位移相位与 \(M^2\) 归一化重建到原读数。单位弹簧截短板的反射 Green 分式保留每层质量，分母由非零角余子式和可逆性证明非零，再代回原质量的有限和 (30)，在规定的中心边得出中央 Wronskian。

代回原式后，(29) 以及 (30) 的有限和、中央分母、静态与动态 Green 识别、真实三维读数的变换均已形式化。剩余差额是靠近谱带的尺寸一致控制、(31) 反向延拓及其估计、移线与往返截断、(35) 三维色散，进而才有 (26)。未声称从右半平面的一点非零推出下界，亦未得出 Gibbs 碰撞、有效逆、静态极限或 ⑥.7。

两份本地检出均通过 Lean 4.29.0 聚合构建及 629 个声明的公理审计。198 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `4e6c2bd330d1fae22cef7ac66ba798d46dc55f1877c312d889ae948e5625ef4a`。公理输出逐字一致，SHA-256 为 `14a258a1c6a168a7ddfba5042ab58fed357c02649d543b75c889ff437d9bac09`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

两个检出各自通过 34 个物理命题例和独立端面温差例。新例覆盖单层双浴在单位频率的 Laplace 积分（3/4）、双层跨面 Green 元（1/15）、带边退化递推和单点势的振幅符号。计入两个测试文件的 200 个包输入逐字节相同。按源码清单核对全部 194 个对象（含聚合模块），SHA-256 逐项相同。对象路径加空字节加对象摘要的综合指纹为 `a59ce0a0c8011560da8f638f765763309efe3decabbc3db06a99bac4270e27d8`。本轮的 61 个新增公开定理均已纳入公理审计。

发布检出用独立 `leanchecker --verbose` 重放本轮 16 个新增模块及修改的横向投影模块，17 条重放记录逐名核对，实际退出码为零。

### 单面反射分母与往返余项

- 上轮为实质进展，远端 cf8b6ab 已给出 (29)、(30) 与中央 Wronskian。
- 本轮直接检验 (32) 的单面分母能否在谱带及附近条带上一致远离零。
- 先用物理支根的代数约束控制自由分母，再用原截短剖面的加权总质量支付振幅扰动。
- 沿用单位弹簧、真实端点摩擦和周期自洽质量；各常数在板尺寸与横模之前选定。
- 尝试同时支付带边递推及往返因子的幂次；不可把逐频非零代作统一下界。
- 收尾时核对这些界能控制的实际反射项，并单列剩余的积分反演与色散估计。

本轮新增的原式结论见[单面分母与有限次反射](UNIFORM_MIRROR_SCATTERING.md)。式 (30) 通过真实 Hartree 质量的一阶加权和支付单面扰动；式 (32) 的中央分母在两条竖线和零点分解为尺寸一致的单面振幅与受控往返因子。对原格点，任意固定穿越时窗上静态残差及动态残差的通常 Lebesgue 绝对积分均为指数小。正确性核查保留两个端面、静态项、横模总数、完整频线与常数选择次序。该结论直接消除了右线反演的截断误差前提；时域反演、割线跳跃和 (35) 仍未形式化，未更新⑥.7的状态。

| 原文步骤 | 本轮 Lean 入口 |
|---|---|
| (28) 推出原边界修正的一阶加权和及整板总量 | `physical_weighted_layer_mass`、`cutoff_total_mass` |
| (30) 的双侧小条带，包括带边 | `uniform_free_boundary_strip`、`small_layer_transfer`、`physical_face_scattering_strip` |
| (32) 的物理矩阵束和两端余子式 | `physical_wronskian_identity`、`physical_mirror_kernel` |
| 静态与两条竖线的矩阵元截断 | `physical_contour_bounds`、`uniform_mirror_green_error` |
| 时间窗、两格点与绝对频率积分 | `ballistic_mirror_error`、`physical_site_absolute_contour_integral` |

下一步在因果时间轴上先减去静态位置协方差，再用 Fourier 反演恢复实际读数。频率记号应保持 \(y=2\pi\xi\)，避免把对 \(dy\) 的界直接当作带 \(1/(2\pi)\) 的反演等式。

另以分数高斯消元从开链弹簧和端面摩擦独立核对 390 个静态或双侧实频格林矩阵元及 1,170 个截断残差。此项用零横模和零耦合，仅用于核对符号、端面与下标。

两份检出的 218 个包输入及物理检查文件逐字节一致。由源码逐一定位的 212 个模块对象也逐字节一致；按源码相对路径排序，以路径、NUL 字节和对应对象的二进制 SHA-256 串接计算，得到 `ae16255136b51130fdf104e9cf5348bf88cad07ca93e5e462134af0eed7708da`。两处均执行 38 个物理陈述算例及 1 个端面算例。独立内核检查对本轮 20 个变动模块逐个执行 `leanchecker --verbose` 并全部退出零，重放清单的 SHA-256 为 `830c1aa39957331afc8172d63d0855233a189aaaacd6d37ab2c736fdb3b47ba0`。

发布前去掉一个文件末尾的多余空行，两份检出重新聚合构建，并对该模块再次内核重放；全部 212 个模块对象的综合 SHA-256 与公理审计时相同。

两份本地检出均通过 Lean 4.29.0 聚合构建及 675 个声明的公理审计。216 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `860b190b0475149d13d6c6052bb5ff2fb4cb650ace229848bb5cde178c50ca6f`。公理输出逐字一致，SHA-256 为 `a28400bc759b61986dbd49841ea6e1154000148a665ef186130a8ccd18b3eeb2`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

### 右竖线反演与实际位置读数

- 上轮已在远端 85cae1d 验证格点截断的通常绝对积分界，属于实质进展。
- 当前关口是将该界代回原时间函数，保留静态项及频率归一化。
- 从真实截短位置列减去初值，在因果半轴指数加权，计算其 Fourier 变换。
- 使用现有 (29) 与有限往返余项；需付出可积性、逆变换约定和格点合成。
- 只移动到实际时间域的右侧竖线，割线或色散步骤按实际完成范围记录。
- 收尾核对零时刻、原静态矩阵和尺度常数，记录 (26) 的剩余前提。

[右线反演与谱带边界值](TIME_INVERSION_AND_BANDS.md)对应第四轮 (28)–(34)。下表列出恢复原式所用的主要声明。

| 原式中的步骤 | 文件和 Lean 结论 |
|---|---|
| 对减去初值的位置列作两次分部积分，保留初速度和零时刻 | [导数](../../lean/SlabHeat3D/BoundedLaplaceDerivatives.lean)、[因果反演](../../lean/SlabHeat3D/CausalFourierLaplace.lean)、[有限板](../../lean/SlabHeat3D/WaveCausalInversion.lean)的 `wave_position_line_inversion` |
| (29) 的原格点和时间归一化 | [横模合成](../../lean/SlabHeat3D/PhysicalPencilSynthesis.lean)和[原阻尼反演](../../lean/SlabHeat3D/NativeTimeResolvent.lean)的 `physical_cutoff_line_inversion` |
| (32) 的有限次反射代回 (29)，再用 (28) 恢复原板 | [截断](../../lean/SlabHeat3D/RightLineTruncation.lean)和[时间重建](../../lean/SlabHeat3D/HartreeTimeReconstruction.lean)的 `physical_hartree_time_reconstruction` |
| 各模闭谱带外解析，零频小圆消去同阶静态项 | [根的导数](../../lean/SlabHeat3D/BulkSlitRoot.lean)、[有限反射条带](../../lean/SlabHeat3D/FiniteMirrorHolomorphy.lean)、[小圆](../../lean/SlabHeat3D/StaticMirrorCircle.lean)的 `physical_hartree_reconstruction_with_static_circle` |
| (34) 所需的两岸方向及固定尺寸带边极限 | [两支根](../../lean/SlabHeat3D/BulkBandRims.lean)和[完整有限反射核](../../lean/SlabHeat3D/PhysicalBandLimits.lean)的 `physical_finite_band_limits` |

正确性核查涵盖零时刻、初速度、负号、频率因子 $1/(2π)$ 和格点相位的 $M^{-2}$ 归一化。固定尺寸的带边零极限针对尚未拆分相位的整项，不能据此取得跨尺寸振幅导数界。旧的有限板数值记录只用于核对约定，未重跑。

代回原式后，在给定 $B$ 和钉扎强度的充分小耦合范围内，未截短 Hartree 位置读数与右线有限次反射表达式之差在 $0≤t≤Bn$ 上至多为 $D e^{-cn}$，一致覆盖充分大的板厚、全部正横周期和全部格点对。这消除了时间反演与截断接合的前提。当前两个存在结论各自选择右线和解析条带，尚须证明可在同一条带内作此近似。随后须控制水平边和左线、完成 (34) 的跳跃积分、振幅导数与周期化，再证 (35) 和 (26)。真实非线性 Gibbs 极限与⑥.7累计漂移仍开放。

两份本地检出均通过 Lean 4.29.0 聚合构建及 722 个声明的公理审计。228 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `667b59c268e3dad01675d502da3b8088f1ea978fbb95b0cad71aa3397ce16eb4`。公理输出逐字一致，SHA-256 为 `5a88ffe6168c636c6c742613fd6b8b3c29e16955a1cb3cca1366474eb51139a7`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

本次新增 47 个受审声明。首次分片汇总因小圆定理的公理列表折行而退出 1。两份检出的原始分片逐字节相同，按声明边界重读后全部通过名称、顺序与公理白名单检查。上面的公理摘要按原顺序合并，并将列表内两处换行各还原为空格。两片原始 SHA-256 为 `7be1d83025b218e4914f8c86c9f83b9bfa1444006edecb85463e0d7d0c91beb6` 和 `bbc2942ac356c67c6431e8d4bb2936f84bfda8035cd33972a85ff23b5008aad2`。两次聚合构建均成功（3774 个构建任务）。两份检出均通过 42 个物理命题算例和 1 个端面温度算例。两份锁文件的 Git 依赖逐一核对。包含两个算例文件的 230 个输入及 224 个本包 .olean 文件在两处均逐字节一致。按源文件路径排序，对每项依次写入 UTF-8 路径、零字节和对应 .olean 的二进制 SHA-256 摘要，合并摘要为 `a9b5e41a1c7a82ef0ff859a41bbc31c24c4ff85e560c7e5e8d994098f29da155`。两个算例文件的 SHA-256 依次为 `73f2b87c8d6574d2218f263027f9b43ef83d539b5da9cea8fe167406090d34c2`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。发布检出另用 leanchecker 逐一重放 12 个模块，全部正常退出。

### 同一条带中的反演和左线控制

- 目标仍为原三维板至⑥.6的真实依赖。
- (34) 要求把实际反演线移过割线。两个独立存在的宽度未必兼容。
- 从端面下界内部任取更窄的正横坐标，重新选择根间隙、允许耦合及往返阶数。
- 对同一横坐标用零阶及任意阶的截断余项控制有限和本身，再作原格点合成。
- 先取得共同选参和左线衰减，水平边和割线积分按实际证明记录。
- 收尾须把误差代回未截短 Hartree 位置读数，检查常数与极限次序。

[共同选参定理](../../lean/SlabHeat3D/JointMirrorContour.lean)已经消除了上一节的宽度缺口。由 [单面下界](../../lean/SlabHeat3D/PhysicalContourBounds.lean)内部任选充分小的正横坐标，再确定根间隙、耦合与往返阶数，直至[未截短位置读数](../../lean/SlabHeat3D/HartreeTimeReconstruction.lean)。旧的存在性声明由任意窄线版本推出。[左线积分](../../lean/SlabHeat3D/FiniteMirrorLine.lean)对所有反射阶数一致，随时间指数衰减。

核查保留了原频率归一化、同阶小圆、原两端阻尼和全部横模。代回 (26) 后，[直接检查](../../lean/PhysicalStatementChecks.lean)已证明左线及截断误差乘以 $(1+t)^{7/6}$ 一致有界。该检查是 Lean 中全称量化的证明。仍须估计两竖线之差减去带号小圆所得的主项。推导及量词次序见[时间反演](TIME_INVERSION_AND_BANDS.md)。

### 移线矩形的水平边

- 目标为三维原板至⑥.6的真实依赖。
- (34) 的右线、左线和小圆已经共同选取，还须去掉矩形的两条水平边。
- 固定板和横模，在虚部绝对值趋于无穷时直接追踪小根和缩放后的传递递推。
- 以原端面系数恢复分母和往返项，再证明水平线段积分趋零。
- 该极限先于尺寸极限，无需添加跨尺寸的大频率门槛。
- 收尾须逐项核对原被积函数、区间方向和割线接合的剩余工作。

[水平边定理](../../lean/SlabHeat3D/HorizontalMirrorEdges.lean)直接控制了任意固定有限条带内原单模被积函数的水平线段积分。由 `high_bulk_root` 控制端面摩擦乘小根，`high_slab_transfer` 给出缩放传递的逐层极限，`scaled_face_pair` 和 `high_slab_faces` 消去反射系数中的负幂，`high_finite_mode` 得到完整有限和趋零。`physical_horizontal_edges` 还证明了充分高处的可积性，两端点可任意选取。[方向核对](../../lean/PhysicalStatementChecks.lean)分别验证两条水平边沿原方向的极限。

正确性上，这一步固定尺寸、横模和阶数后再送高度至无穷，保留原阻尼和原频率因子。它适用于上节已经选定的条带，不需要缩小耦合或调换极限。代回主线后，移线矩形的水平边消失，尚须将竖线差和零频小圆严格化为两岸积分、核对 (34)，再付出振幅导数、周期化和三维色散 (35)。式 (26)、真实非线性输运及⑥.7累计漂移均未由此闭合。本次所需判断是固定尺寸的精确复分析极限，沿用上节记录的有限板数值核对，未新增模拟。

两份本地检出均通过 Lean 4.29.0 聚合构建及 741 个声明的公理审计。231 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `c5db0a9940779c67127bb05c5e6e5f1a15408f55dcb495c95cf87a4beca0f892`。公理输出逐字一致，SHA-256 为 `6a434ca31c4f829ab441bf3f9bfccec1c8b8400810787831697443c9b6fc6368`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

本次新增 19 个受审声明。逐项审计分批执行。两份检出先对 733 项分别运行 `#print axioms`，当时清单的 SHA-256 为 `ff128a1a519083945e5801a74c4021589f3f297b0b18b58bedd0138d85cd6d96`。最后聚合入口只追加水平边模块的导入，先前 225 个模块的源码和对应 .olean 摘要全部保持一致。对新增的 8 项在最终入口下逐项执行同一命令。上面的输出摘要按清单顺序合并，将公理列表内折行还原为空格。另在两个最终包中对全部 741 项重新执行 [合并公理核查](../../lean/AuditUnion.lean)，使用 Lean 自带的依赖遍历，结果相同。该独立检查文件单独核对，SHA-256 为 `e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`，未计入下述输入数。两次聚合构建均成功（3777 个构建任务）。两份检出均通过 44 个物理命题算例和 1 个端面温度算例。两份锁文件的 Git 依赖逐一核对。包含两个算例文件的 233 个输入及 227 个本包 .olean 文件在两处均逐字节一致。按源文件路径排序，对每项依次写入 UTF-8 路径、零字节和对应 .olean 的二进制 SHA-256 摘要，合并摘要为 `7dc22b1c8a4f36dcff80dc19aa3e2889511fc089eaae6c186bf680451e040d8b`。两个算例文件的 SHA-256 依次为 `99309781b05464b1c3b4ff77d12d053b2967c9767fa72b26d2581434770f23e0`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。发布检出另用 leanchecker 逐一重放 10 个模块，全部正常退出。

### 有限反射项的移线和割线跳跃

- 上轮为实质进展，远端 64755d1 已统一条带并去掉水平边。目标仍为三维原板至⑥.6。
- 本轮关口是 (34) 的带号积分。须在每个真实横模上识别两条竖线之差和零频贡献。
- 在有限矩形上分别处理左右半条带，核对共边、两岸迹和零点项。
- 调用实际根的两岸极限、整项带边消失和水平边定理。仍须支付沿路径积分的极限与合成。
- 固定尺寸下先取得恒等式。跨尺寸色散要另证，沿用已有有限板核对，不重复模拟。
- 收尾代回原格点读数，按实际取得的积分和剩余边界报告。

[从割线到整圆](SLIT_TO_CIRCLE.md)给出了本轮代回式 (26) 的具体主项及证明依赖。上轮共同选择的两条竖线、同阶小圆和全部格点在这里保持不变。

| 原式中的步骤 | 对应声明 |
|---|---|
| 在两个半条带减去同一极点，连续延拓到各自整条边界 | [half_strip_extension](../../lean/SlabHeat3D/SlitTrace.lean)、[half_strip_integral](../../lean/SlabHeat3D/HalfStripIntegral.lean) |
| 同高度配对零频项，恢复右减左跳跃和静态项 | [vertical_pole_mass](../../lean/SlabHeat3D/VerticalPoleMass.lean)、[signed_slit_integral](../../lean/SlabHeat3D/SignedSlitIntegral.lean)、[inversion_by_banks](../../lean/SlabHeat3D/InversionByBanks.lean) |
| 各横模实际两岸值，重叠谱带的归一化格点合成，恢复未截短位置读数 | [physical_mode_bank_trace](../../lean/SlabHeat3D/PhysicalSlitTrace.lean)、[physical_site_bank_trace](../../lean/SlabHeat3D/SiteSlitBanks.lean)、[physical_hartree_slit_reconstruction](../../lean/SlabHeat3D/PhysicalSlitInversion.lean) |
| 正负频率换元、单模支撑和带边、两个半圆配对 | [fold_two_bands](../../lean/SlabHeat3D/BandFrequencyChange.lean)、[mode_slit_support](../../lean/SlabHeat3D/ModeSlitDensity.lean)、[physical_angular_pair](../../lean/SlabHeat3D/AngularBankPair.lean)、[physical_mode_circle_integral](../../lean/SlabHeat3D/PhysicalModeCircle.lean) |
| (34) 的原格点整圆式、往返长度和 (26) 权重下的误差 | [physical_hartree_circle_reconstruction](../../lean/SlabHeat3D/HartreeCircleReading.lean)、[physical_round_trip_angles](../../lean/SlabHeat3D/RoundTripAngles.lean)、[weighted_hartree_circle_error](../../lean/SlabHeat3D/WeightedCircleError.lean) |

正确性核查覆盖两种时间符号、同高度极点配对、掠射端点、原格点相位和两个归一化因子。[原式检查](../../lean/PhysicalStatementChecks.lean)对单位振幅直达项得到余弦除以频率平方，并在含实际往返和的表达式上验证全窗加权误差。有限板数值记录沿用前节，未重跑。这里的恒等式和误差均由 Lean 证明。

主线作用是消除了原 Hartree 位置读数到整圆表示所需的移线与换元前提。所得式子显式分离了两个位置之差及整板往返长度。残余系数仍含传递列，在同半板时尤其需要从远端延拓中剥出大相位。尚须给出相应尺寸一致的振幅导数界，完成横向周期化和 (35)，才能关闭 (26)。固定板上的连续性不保证这些导数界。真实非线性输运和⑥.7累计漂移仍开放。

两份本地检出均通过 Lean 4.29.0 聚合构建及 785 个声明的公理审计。246 个包输入逐字节比对，按上文方式计算的综合 SHA-256 为 `f6eaae7440d487d2bec316d5c941fe53d149527b9e7f5ffd32fd811bafdc1825`。公理输出逐字一致，SHA-256 为 `209eca768c32f61c82a6ae68e8cb5602ef8bc62e038d055b05503d09bb7b0f31`，只含 `propext`、`Classical.choice`、`Quot.sound`。发布检出中 13 个依赖的版本符合锁文件。本次未运行托管 CI。

本次新增 44 个受审声明。逐项审计沿用提交 `64755d1` 的前 741 项。先复核其输入、对象及逐项输出摘要，再核对原有 226 个模块的源码与 .olean 均未改变，聚合入口只追加导入。两个最终包均对新增 44 项逐条运行 `#print axioms`，新增部分的输出摘要为 `f106da6aed5357698158e08c4c7c03820dbaba99cbef48621db4d978d9dba42b`。上面的总输出摘要按清单顺序合并。两个最终包还各自重新运行 [合并公理核查](../../lean/AuditUnion.lean)，覆盖全部 785 项。该检查源码与上轮及独立检出一致，单独核对，未计入下述输入数。两次聚合构建均成功（3792 个构建任务）。两份检出均通过 47 个物理命题算例和 1 个端面温度算例。两份锁文件的 Git 依赖逐一核对。包含两个算例文件的 248 个输入及 242 个本包 .olean 文件在两处均逐字节一致。按源文件路径排序，对每项依次写入 UTF-8 路径、零字节和对应 .olean 的二进制 SHA-256 摘要，合并摘要为 `e70cd7fd3a7469be164fe5b326fd75ef6385d9d8e7db866416fccd41d2be9703`。两个算例文件的 SHA-256 依次为 `c3c7168cd98c71344847be8df9792e88617c0089f5e68b1973acaf76f4b35341`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。发布检出另用 leanchecker 逐一重放 15 个模块，全部正常退出。

### 传递列中的传播长度

- 上轮为实质进展，远端 dc73ef8 已给出整圆积分。目标仍为三维原板至⑥.6的真实依赖。
- (35) 要求振幅的固定阶导数有尺寸一致界。原始传递列仍含跨板振荡。
- 从单面系数及远端层递推提取两支相位，直接代回每对格点的 (34)。
- 复用原截短质量、中央无势区与端面散射下界，保留横模相位和全部往返。
- 先取得全位置分解及可证的一致控制，区分零阶界和各阶导数。
- 收尾核对带边、同半板、跨半板及对角位置，记录 (26) 剩余前提。

[逐式推导和声明入口](ANGULAR_PATHS.md)对应①、[008][arc008] 的传播输入及 [R4 第 5 节](../rounds/ROUND4_REFLECTED_PROPAGATION.md)。`physical_four_paths` 直接分解原有限核。`angular_path_sampling` 将三个连续角上的振幅限制到真实横模。`weighted_angular_paths` 把未截短读数的加权误差和全部复方向的各阶导数界放在同一组参数下。

**正确性。** 同半板也保留两支波经过对侧非零端层的修正。近端支付距起点的指数矩，远端支付剩余列长的指数矩。两者都由真实截短势的端层估计控制。没有在双根除以消失因子。物理系数包含频率权重，两个符号和四条路径逐项代回。板的背景质量与势在求角导数时固定。新增核对包括远端单层、重合长度、双根消去、原合成因子和同时改变三个角。

**主线作用。** 消除了整列随板厚振荡导致的导数损失。结论控制任意固定往返截断下的振幅，尚不提供主积分的时间衰减。若后续接口要求具体混合偏导范数，仍需适配。下一步从有限横截面的精确周期化入手，用已证复邻域控制远像，再处理近像所需的 (35)。本轮没有重复运行原有数值归一化检查。真实非线性输运、至⑥.6的其余依赖与⑥.7累计漂移仍开放。

两份本地检出在 Lean 4.29.0 下分别成功完成聚合构建（3805 个构建任务）、53 个物理算例和 1 个端面温度算例。两处分别核对锁定的 13 个 Git 依赖。255 个本包源码与审计清单、工具链文件、Lake 配置和清单共 259 个输入逐字一致。按路径排序，依次写入 UTF-8 路径、零字节、该文件的二进制 SHA-256 摘要，合并 SHA-256 为 `c7ab112869391e151de68867af7ec9feac1afaa4123cbfa60f860ee47aa5520c`。用同样的源码路径对对应 .olean 计算，255 个对象两处一致，摘要为 `0cd42ad43dcba9084a522f8bdf3ec1e6ac5f468d6d5e0c0a50b7c7611add56da`。另核对物理与端面算例源码，摘要依次为 `ccebdc5d67938461ea1cff954008161f08d6f12cbf5a36adb0a4e7f5556cccf6` 和 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项审计复用 `dc73ef8` 的 785 项。修改前重算上轮输入、对象和审计输出摘要，构建后核对旧有 241 个模块的源码与对象均未变化，聚合入口和清单仅追加。两处对新增 36 项运行 `#print axioms`，输出摘要均为 `b7df0f97e1a5d29003e8c6fa145c46de89767eb5c742a34a1b7ec1571873a7c4`。按清单顺序合并，821 项的摘要为 `0e508e753ac92feba7971673961fe233bffb565d7a7262fc85c3690426805407`。两处均另在最终包上重新遍历全部 821 项的公理依赖，只有 `propext`、`Classical.choice`、`Quot.sound`。[合并检查源码](../../lean/AuditUnion.lean)与上轮一致，摘要为 `e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。未运行托管 CI。

发布检出另用 leanchecker 逐个重放新增的 13 个模块，全部正常退出。

### 横向有限周期和与连续像

- 上轮有实质进展。远端 8fb08b2 已有原读数及四条路径的统一复邻域。目标仍是三维原模型至⑥.6。
- R4 (34) 之后，有限横截面与连续三维积分之间还差周期像和及远像控制。
- 利用周期解析函数的移线和横向特征正交，在两个方向依次截取近像。
- 保留两个频率符号、原格点相位、面积及积分归一化。尾项须对板厚、时间窗及实际质量一致。
- 优先直接估计截断误差，避免额外要求三维无限和逐项换序。若全纯移线受阻，核对实角 Fourier 展开。
- 收尾按代回原式的范围记录，区分周期像的误差和 (35) 的近像色散。

[逐式推导](TRANSVERSE_IMAGES.md)对应①、[008][arc008] 的传播输入与 [R4 第 5 节末](../rounds/ROUND4_REFLECTED_PROPAGATION.md)。`grid_image_series` 给出单轴精确绝对收敛的像和。`transverse_image_error` 和 `finite_continuous_images` 在两轴上直接截取有限个归一化积分。`physical_image_error` 给出整个原横向和的远像误差。`weighted_hartree_images` 代回原模型的 Hartree 位置协方差。

**正确性。** 采用标准非负位移代表并在两端各多保留一层像，包含跨周期的短位移。取样保留正同余类，连续积分带负横向指数。复位移只在横向进行，法向大长度不影响代价。原板自洽质量固定，两种时间符号和全部返回均保留。移线仅作用在已截断反射的光滑系数和时间相位上。新增算例检查两种相反频率、周期为一、偶数对径点、三个积分的归一化及原读数中的全部求和指标。本轮直接证明精确取样，未重算既有数值检查。

**主线作用。** 取固定窗和板厚对横周期之比的上界后，横向远像误差为至多常数乘 exp(−M)。把它与先前误差合并，未截短读数在 (26) 的权重下距固定项数的连续积分之和一致有界。下一关是实际质量参数下的 (35)，包括退化驻点。可先利用三个角的解析邻域把变化振幅展开为绝对可和的频率平移。尚未证明近像衰减、原非线性输运或⑥.7累计漂移。

两份本地检出均用 Lean 4.29.0 完成聚合构建（3823 个构建任务）、59 个物理算例和 1 个端面温度算例。圆周 Fourier 定理来自已锁定的 Mathlib。两处 13 个 Git 依赖均与清单相符。269 个包源码加审计清单、工具链文件、Lake 配置和清单共 273 个输入逐字一致。按路径排序，对每项写入 UTF-8 路径、零字节与内容的二进制 SHA-256 摘要，合并 SHA-256 为 `7a194089b3a62125f4c0097f371cf804d389990cc86db2827dfcca5a87059061`。用相同源码路径标记对应 .olean，269 个对象在两处均一致，摘要为 `ba4dabaf8da24bcf53f81db510b66afeea1609c96ba33d84f3bc7ecfb5058e34`。另核对两份算例源码，摘要依次为 `bfb71a3a4bf71aa62b22fc25768d68ea30d9d6c9c7df61f42dc8ab0f3c827953` 和 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用 `8fb08b2` 的前 821 项。重算旧包输入、对象及输出摘要，确认最终包原有 254 个模块的源码和对象均未变化，聚合入口和审计清单仅追加。两处对新增 40 项运行 `#print axioms`，逐项输出摘要均为 `169faf90823b67be3f1400a337e9a46a8cb285312ffb5dd14d47119d7ec90099`。按清单顺序合并，861 项输出摘要为 `d2f83a38c626ce3016bba5fd64fccb6bd813df974bd1fd75c514428bfff2af7f`。两处在最终包上另行遍历全部 861 项的依赖，仅出现 `propext`、`Classical.choice`、`Quot.sound`。[合并检查源码](../../lean/AuditUnion.lean)与上轮相同。本轮未运行托管 CI。

发布检出另用 leanchecker 分五组重放新增的 14 个模块，逐个核对模块名，五组均正常退出。

### 去掉连续色散估计中随板变化的振幅

- 上轮有实质进展，远端 962d3a5 已把原读数归到固定项数的连续三维积分。总目标仍为三维原模型至⑥.6。
- R4 (35) 还要处理实际背景质量和随尺寸变化的完整振幅。
- 在三个角上应用周期 Fourier 展开，证明尺寸一致的绝对和控制，保留全部整数频率平移。
- 将所得估计直接代回有限像和及 (26)，只在实际需要的质量邻域内处理常振幅色散。
- 优先复用已证复邻域和单轴恢复。只在积分换序或控制求和所需之处补证明。
- 收尾核对原定理的统一量词、剩余退化驻点和未付依赖，区分振幅消除与时间衰减。

[证明及原式对照](SCALAR_DISPERSION.md)对应①、[008][arc008] 的传播输入和 [R4 §6](../rounds/ROUND4_REFLECTED_PROPAGATION.md)。`bounded_amplitude_polynomials` 在原角域给出任意精度的有限逼近，系数绝对和有共同界。`scalar_kernel_transfer` 消去实际路径振幅。`scalar_outside_velocity` 直接证明盒外指数衰减。`hartree_scalar_peak` 对所有板厚给出未截短原读数与常振幅核的无条件比较。

**正确性。** 三个角同时取复值时仍需条带界，已从实际分母与两端递推重新接合。有限辅助网格仅提取多项式系数，不改物理横网格。积分顺序调整使用紧矩形可积性。反转时间符号时三个整数频率同时变号。质量窗口可在速度盒之后任意指定，再缩小耦合区间。小板由已证能量界补齐。新增算例核对常数的三重归一化、共轭、任意质量窗口、单轴大速度、无条件原格点比较和显式条件下的 (26)。本轮使用严格估计，未新增数值拟合。

**主线作用。** 已免除随板厚变化的振幅、混合偏导范数适配、盒外大速度、小时间和小板的色散前提。剩余输入在 `LocalScalarDispersion` 中逐项量化，`position_decay_of_local_scalar` 仍依赖该输入。下一步直接处理常振幅相位在有界速度下的退化驻点及质量参数一致性。未证明一般光滑振幅版本的 (35)，也未关闭原 (26)、真实非线性输运或⑥.7。

两份本地检出均用 Lean 4.29.0 完成聚合构建（3837 个构建任务）、65 个物理算例与 1 个端面温度算例。两处均核对 13 个锁定的 Git 依赖。283 个包源码加审计清单、工具链文件、Lake 配置和清单共 287 个输入逐字一致。按路径排序，对每项写入 UTF-8 路径、零字节和内容的二进制 SHA-256 摘要，合并 SHA-256 为 `d695b219c5d256dd14e24a0c4006ddb1b0ff96459afa552b6c8cf80768f12891`。用相同源码路径标记对应 .olean，283 个对象在两处一致，摘要为 `9a9e1fb4c12e2eaf6f7f48a96cbf7d132bd15997c8fa8b7e7b471bdee3417a2f`。另核对两个算例文件，摘要依次为 `2b81ad31ae72e677ef71143aa68861fb1e48699e2b000611ff66abf65ff7336f`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用 `962d3a5` 的前 861 项。重算旧包输入、对象及输出摘要，确认最终包原有 268 个模块的源码与对象均未变化，聚合入口和审计清单仅追加。两处对新增 50 项运行 `#print axioms`，输出摘要均为 `9fb0241d9517a64d13503da067ed579bd279f041996328bc6c93a7f95e6b29fe`。按清单顺序合并，911 项输出摘要为 `afd4454d4227072008a03399fbcc541f89a5485d5aa53f2ea2366ee844242fc0`。两处在最终包上另行遍历全部 911 项的依赖，仅出现 `propext`、`Classical.choice`、`Quot.sound`。[合并检查源码](../../lean/AuditUnion.lean)与上轮一致。未运行托管 CI。

发布检出另用 leanchecker 分五组重放新增的 14 个模块，逐个核对模块名，五组均正常退出。

### 有界速度盒内的退化驻点

- 当前目标为三维原模型至⑥.6 的 Lean 证明，保留⑥.7 开放。
- 本轮关口为式 (26) 所需的一致标量积分界，目标量为有界速度下的 \((1+t)^{7/6}|G_m|\)。
- 从积分的真实平方根相位计算各阶方向导数，定位最坏降秩并检查核平面的三次项。
- 使用上轮常振幅归约，仍须证明局部振荡积分界对质量及速度一致。
- 尝试限于可直接代回该相位的分类与估计，精确导数可区分退化类型，本轮无需拟合。
- 代回后，所有秩一中心均已有保持参数的局部逆、严格负平方项和剩余相位在邻域内对全方向一致的三阶导数估计。局部积分的时间衰减仍须证明。

**来源与正确性。** 见[第四轮第六节](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)与[逐式推导及模块索引](CORNER_SPLITTING.md)。上轮 `b4bd63d` 已发布常振幅归约，本轮使用同一积分及其完整质量。Lean 命名空间为 `SlabHeat3D.Dispersion`。从 `kernel_phase` 到 `small_rank_iff` 核对符号、实际导数和秩。由 `normal_equation` 验证平方后选取的根满足原带号方程。`corner_split` 证明局部逆和实际消元相位的三次导数。`uniform_corner_cubic` 与 `uniform_corner_strength` 对所有方向使用同一个参数邻域。新增六项命题核对包括混合正弦符号、质量平方 4 的实例，方向 (1,1) 的三阶导数为 \(-12/\sqrt{10}\)。

**对主线的作用。** 秩一中心的分裂和三次项稳定性已无需作为外部输入。下一步在这张图中处理无迹 Hessian 的中心移动、二元三次扰动的局部积分以及换元后的振幅。还需秩二有限阶和其他局部块。方向对的下界允许其中一项为零，不能直接相乘得到二维衰减。没有证明标量色散、原式 (26)、真实非线性输运或⑥.7。

**本地验证。** 两份 Lean 4.29.0 检出各完成 3850 项构建任务，71 个物理命题和 1 个端面温度算例均通过。各核对 13 个锁定的 Git 依赖。按上一节的路径与 SHA-256 规则，两处 298 项输入逐字相同，合并摘要为 `5ce51f67da7d5f87d884a7f3f0645d2012c2623279b1fbcb4be35faaaa07ae03`。294 个包对象相同，摘要为 `8cf933c5ce04e40fb4b8c38408b502ddc4759573e35d3e4a5993ee95e2499ea7`。物理命题和端面算例文件的 SHA-256 分别为 `69c73974e429e9d3721aa3f378b01fbaea2e8e380944b7b804802ca25f92cf26` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项审计复用已核对摘要的前 911 项。原有 282 个模块源码和对象均未改变，聚合入口和审计清单仅追加。两处重跑新增 54 项的 `#print axioms`，输出摘要均为 `eba9383b36a0ce1ee45eef197ecd3f1d210f55a57a3a2b21539ecfc18da4c6da`。合并逐项输出摘要为 `6cb027a2ec99cb97a3884c21dad77dd812f8169a93c14949db470d74ef25a4a8`。两处另在最终包上重新遍历全部 965 项传递依赖，均只见 `propext`、`Classical.choice`、`Quot.sound`。未运行托管 CI。

发布检出另用 leanchecker 分四组重放全部 11 个新增模块，逐一核对模块名，四组均正常退出。

### 剩余相位的移动中心与外环带

- 当前目标为三维原模型至⑥.6 的 Lean 证明，保留⑥.7 开放。
- 本轮关口为秩一分裂后的二维积分，目标衰减为时间的负三分之二次方。
- 对真实消元相位寻找无迹 Hessian 消失的移动中心，控制离开中心后行列式的尺度。
- 使用已验证的秩一分裂和精确三次导数，仍需把局部曲率接入振荡积分与振幅估计。
- 只处理可代回该二维积分的局部参数和尺度。导数与坐标可精确核验，本轮不重复数值模拟。
- 代回后，整个中心小方块及全部外环带的小梯度部分已按目标速率付清。补集包括外区大梯度部分和超出小方块的内区。

**来源与正确性。** 上轮 `1591f4c` 已验证实际消元相位的三次项。本轮对应[第四轮第六节](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)。[逐式证明及模块索引](PLANAR_SUBLEVEL.md)记录原坐标、移动中心、面积和积分的接合。Lean 命名空间为 `SlabHeat3D.Dispersion`。由 `angular_chart`、`angular_wave_factor` 核对联合局部逆与原积分时间符号。`actual_cubic_at` 恢复混合导数，`moving_center`、`centered_matrix`、`curvature_regions` 分别处理中心、以离心距离计的误差和两区曲率。梯度分离只在小块上使用，固定覆盖数和二进求和给出面积上界。主定理 `actual_corner_estimates` 对固定参考驻点先选中心函数、邻域和常数，随后允许质量、速度、时间、梯度平移和振幅变化。

**对主线的作用。** 取梯度平移为零、阈值参数为一，实际二维相位的局部积分与补集积分之差至多为振幅上界乘固定常数再乘 \(t^{-2/3}\)。`outer_weighted` 对满足指定点态权重的项给出绝对积分界。下一步要在大梯度区实际执行分部积分，处理光滑截断、导数和边界，检验余项能否使用该权重。还需内区退化控制、横向积分和换元 Jacobian 的振幅接合、秩二及其他局部块。没有推出完整式 (35)、标量色散、原式 (26) 或真实非线性输运，⑥.7 仍开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 3869 项构建任务，78 个物理命题和 1 个端面温度算例均通过。各核对 13 个锁定的 Git 依赖。按前述路径与 SHA-256 规则，314 项输入逐字相同，合并摘要为 `0eff2f536632f48636910ad36130c0b2775d1c862a1d56fcc8b80f90b840251d`。310 个包对象逐字相同，摘要为 `12754e3c540239e12687a595feee403c8a5a2c013566ec2be4ddcf4ed1f8d1f4`。物理命题和端面算例文件的 SHA-256 分别为 `cc42743e2fef9a9105f39c5d000683b54073ffa10491080fa46e5dc66040e538` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用已核对摘要的前 965 项。原有 293 个模块源码和对象均未变化，聚合入口和审计清单仅追加。两处对新增 61 项运行 `#print axioms`，输出摘要均为 `cf0dcd7a4e103b47e0b7bda7197007f3097b33f860af22c89df650d2f1a57fd1`。合并逐项输出摘要为 `bd743bd4ea6070b6bc72c087fe83f12100fe0cb4091ada1c1c1dd1a6083636c0`。两处在最终包上重新遍历全部 1026 项传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出另用 leanchecker 分三组重放 16 个新增模块，逐个核对模块名，三组均正常退出。未运行托管 CI。

### 外区大梯度积分

- 当前目标为三维原模型至⑥.6 的 Lean 证明，保留⑥.7 开放。
- 本轮关口为秩一分裂后外区的完整二维积分，目标为时间的负三分之二次方。
- 在实际相位梯度上正则化分部积分，按半径和梯度大小求和，核对截断代价。
- 使用上轮梯度分离和环带覆盖。内区退化、横向积分及原角度的振幅仍需接合。
- 直接估计振荡积分并保留导数与边界项，本轮不做数值拟合。
- 代回后，外区包括大梯度的全部贡献已按目标速率控制。参考参数以及中心曲率足够小的移动参数已有完整局部二维估计。剩余移动内区已精确缩放到固定方块。

**来源与正确性。** 上轮 `b778190` 已证明小梯度积分和局部梯度分离。本轮对应[第四轮第六节](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)。[逐式推导和模块索引](OUTER_INTEGRAL.md)记录与原文不同的一次正则化分部积分证明。命名空间为 `SlabHeat3D.Dispersion`。由 `compact_identity` 在整个平面消去两个紧支集通量的导数积分，`corrected_bound` 支付正则化和全部乘积导数。分环带只用于非负积分，面积与半径两次分层由 `reciprocal_layers` 和 `outer_summation` 核对。截断以平面最大范数确定尺度，函数本身取两个光滑一维截断的乘积，避免对最大范数求导。`outside_amplitude` 验证截断后的导数预算。

**对主线的作用。** `reference_planar_decay` 已证明参考参数下整个局部二维积分的目标速率。`fixed_box_reduction` 在同一个中心函数下区分两段。令 \(R=4|h|\)，若 \(R\le t^{-1/3}\)，移动参数下也有完整局部二维估计。若 \(R>t^{-1/3}\)，余项恰为 \(R^2\) 乘固定方块上的积分，时间变为 \(tR^3\)，线性相位完整保留。缩放后归一化 Hessian 在方块上逐项一致接近指定矩阵，迹的绝对值至少为四分之一。仍需实际缩放相位的高阶控制、秩一方向消元与三阶或四阶振荡积分。还需原三角度积分的 Jacobian、横向衰减与实际振幅、其余驻点及全局接合。没有关闭式 (26)、真实非线性输运或⑥.7。

**本地验证。** 两份 Lean 4.29.0 检出各完成 3884 项构建任务，85 个物理命题和 1 个端面温度算例均通过。各核对 13 个锁定的 Git 依赖。按前述路径与 SHA-256 规则，329 项输入逐字相同，合并摘要为 `6fecf33c2e3aa1d63767b7e0c6df9a2a712d59b39c5b557df20ad8d6f7cb2971`。325 个包对象逐字相同，摘要为 `1789da3bddfa066ba2dbc3348f6e5153c9ffcf72df1dbf9ad063af9bd8bc9552`。物理命题和端面算例文件的 SHA-256 分别为 `af0236146e52d1b007e99cf0641360dd7650b45d2417f1ef6e265a71c93e2d1d` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用已核对摘要的前 1026 项。原有 309 个模块源码和对象均未变化，聚合入口和审计清单仅追加。两处对新增 51 项运行 `#print axioms`，输出摘要均为 `bd912263fc0bf501a6c89fdbbcaf67339d7d319c44b01ac7052948b1ec977b11`。合并逐项输出摘要为 `856d89f11d1592dda089d3b9dd2b059f11ea29f25f4603b4bf2465c30f1dfcc6`。两处在最终包上重新遍历全部 1077 项传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出另用 leanchecker 分三组重放 15 个新增模块，逐个核对模块名，三组均正常退出。未运行托管 CI。

### 固定方块上的三次项与消元四次项

- 当前目标为原三维确定性模型至⑥.6 的 Lean 证明，保留⑥.7 开放。
- 本轮处理第四轮第六节中剩余的固定方块积分。须在移动参数下一致得到时间负三分之二次方的衰减。
- 计算真实缩放相位的三阶与四阶导数，检验三次项小时法向消元产生的四次项。
- 用上轮统一的二阶比较选取非退化方向。还需振荡积分与振幅控制。
- 本轮直接验证导数和消元公式。有限采样无法排除随参数移动的退化点。
- 代回后，在同一个剩余积分的固定有限覆盖上，每块都能选定法向和导数阶数，沿整段图得到统一下界。积分衰减仍需证明。

**来源与正确性。** 对应[第四轮第六节秩一内区](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)。[推导与逐模块映射](FIXED_BOX_TYPE.md)使用两个坐标顺序覆盖所有点，保留原相位线性项。命名空间为 `SlabHeat3D.Dispersion`。`fixed_box_jets` 对移动位置和有界方向同时比较实际三阶与四阶导数。`normal_level_exists` 构造局部图，`level_jet` 核对法向消元使四阶导数增加的带号项。若三阶小，混合三阶产生定量的四阶下界。`fixed_box_type` 的覆盖独立于参考参数。方向和阶数可以随块与参数改变，在每块上与位置和法向导数水平无关。`stationary_patch` 在法向驻点图上直接作用于未扣线性项的相位。

**对主线的作用。** 物理命题核查将 `fixed_box_reduction` 选出的同一个中心代入 `fixed_box_type`。当移动内区存在时，所余积分确实具有上述有限覆盖及统一导数下界。尚未证明图在所需区间上的统一延拓、无驻点部分控制、法向积分和振幅导数估计，也未用一维振荡界完成方块积分。下一步要解决实际积分的这些输入。式 (26)、后续真实非线性输运和⑥.7 均未关闭。

**本地验证。** 两份 Lean 4.29.0 检出各完成 3898 项构建任务，91 个物理命题和 1 个端面温度算例均通过。各核对 13 个锁定的 Git 依赖。按前述路径与 SHA-256 规则，343 项输入逐字相同，合并摘要为 `b2907cad789e0d585634af51a523e2adc28fe752f960f334a192a424eb301d7e`。339 个包对象逐字相同，摘要为 `eec9c6ad12d047eeb5f4af1395da71dc4afa0bf45384ebcfda2b8ac386ac16c7`。物理命题和端面算例文件的 SHA-256 分别为 `aa5f04e70bfec2e2cb6554156d378912924c76f8ae159d8dd1cdaa868257549d` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用已核对摘要的前 1077 项。原有 324 个模块源码和对象均未变化，聚合入口和审计清单仅追加。两处对新增 42 项运行 `#print axioms`，输出摘要均为 `3b450c6f40a3f1e4f2da1780e2294cedbe01026670a9e6c781b06cff99e5dcf5`。合并逐项输出摘要为 `e0105eaef8613ac0cf20ee029e42a267c75f1dbd5bf54f98c11143509e6b011d`。两处在最终包上重新遍历全部 1119 项传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出另用 leanchecker 分三组重放 14 个新增模块，逐个核对模块名，三组均正常退出。未运行托管 CI。

### 从法向与图上导数到振荡积分

- 当前目标为原三维确定性模型至⑥.6 的 Lean 证明，保留⑥.7 开放。
- 本轮处理第四轮第六节固定方块上的振荡积分，需要法向二阶和图上三阶或四阶产生一致时间衰减。
- 从一阶分部积分出发，按导数阶数划分区间并求和，保留复振幅与端点。
- 将上轮固定覆盖上的真实导数下界代入。二维积分的法向换元、范围及实际振幅还需接合。
- 直接证明振荡估计。数值采样无法代替全时间、全参数一致界。
- 代回后，实际缩放相位在驻点带上达到原时间负三分之二次方的速率，只需原局部振幅一阶导数。还需构造全方块的分解，并统一控制带宽、梯度和截断。

**来源与正确性。** 对应[第四轮第六节内区积分](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)。[逐式证明、常数和模块索引](STRIP_DECAY.md)均在 `SlabHeat3D.Dispersion` 下。`weighted_oscillation` 证明任意二阶以上的区间估计，包含复振幅端点。`split_oscillation` 在纯平方已分离且振幅具有相应混合导数时验证原文的较强衰减。实际接合另用 `stationary_comparison`。它在原法向线上保留真实临界值和二阶系数，以两侧外端点为积分起点控制二次近似的误差。`common_quadratic` 将随位置变化的有限二次积分换成同一个积分，同时保留两端尾项。`graph_curvature` 与 `curvature_weight_bound` 核对沿图振幅的导数，`stationary_strip_decay` 完成二维迭代积分。

**对主线的作用。** `fixed_oscillation_cover` 和 `original_strip_bound` 在上轮同一中心、相位、缩放振幅和面积因子上给出驻点带的目标时间幂。振幅代价只需一阶。对法向导数远离零的矩形，`weighted_away_decay` 也已给出完整积分界。还须把原方块积分分成这些可控部分。现有局部图没有给出分解所需的统一长度，带宽趋零或梯度下界趋零都会影响常数。下一步要处理图延拓和方块边缘，建立有限分解、换元与截断预算。其余三角度振幅、横向积分、秩二和全局接合仍待证明。式 (26)、真实非线性输运和⑥.7 均未关闭。

**本地验证。** 两份 Lean 4.29.0 检出各完成 3928 项构建任务，99 个物理命题和 1 个端面温度算例均通过。各核对 13 个锁定的 Git 依赖。按前述路径与 SHA-256 规则，373 项输入逐字相同，合并摘要为 `77dbfe9960c12a69281c8fcfe267d0c7bb7e5704b30f86caa17b6160b63ecb8a`。369 个包对象逐字相同，摘要为 `d11e99d388a19d7d32daa1a71350109b3f6ee83787cd5cdccd9d24fd282571ed`。物理命题和端面算例文件的 SHA-256 分别为 `5f976edf517bb6e98dabb61e0b523ef70f74ee0a455498839f17180fe1aca818` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用已核对摘要的前 1119 项。原有 338 个模块源码和对象均未变化，聚合入口和审计清单仅追加。两处对新增 74 项运行 `#print axioms`，输出摘要均为 `a8ee02374789f73fd94b9c2a8b849bd60dbf975779099fb01e84384e8c8bda00`。合并逐项输出摘要为 `ba5233cacd2e2f42c4f93578ef9c5cc6980bd46f098af6f85f9b3d126fdf2602`。两处在最终包上重新遍历全部 1193 项传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出另用 leanchecker 分五组重放 30 个新增模块，逐个核对模块名，五组均正常退出。未运行托管 CI。

### 固定方块的整体接合

- 当前目标为三维原模型至⑥.6 的 Lean 证明，保留⑥.7 开放。
- 本轮处理第四轮第六节秩一局部二维积分，所需界为常数乘振幅预算及原时间负三分之二次方。
- 从法向梯度大小选择矩形或构造整段驻点图，核对整平面积、边缘和有限截断。
- 调用上轮两区估计，必须统一带宽和梯度下界，并把积分代回原相位。
- 直接证明一致估计，不以有限采样替代覆盖。
- 代回后，在共同参数和支集邻域内，完整二维积分对每个正时间可积且有一致衰减。原固定方块也取得所需界。

**来源与正确性。** 对应[第四轮第六节式 (35) 秩一部分](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)。[证明和模块索引](PLANAR_DECAY.md)列出具体常数、支集和量词。命名空间为 `SlabHeat3D.Dispersion`。在统一半宽上，`SquarePatch.strip_graph` 用法向唯一性接合光滑根。`frame_integral` 和 `square_decay` 保留整个支撑。有限覆盖逐块加入未覆盖部分，`profile_identity` 将其余贡献精确放回原坐标。`large_planar` 支付拉回导数和面积，`uniform_planar_decay` 合并所有时间。`whole_box_decay` 再得原截断下的整方块界。没有用更强的内球中间速率作为前提。

**主线价值。** 移动质量、速度和时间可以同时变化，消元后的二维因子已达到 $KA t^{-2/3}$。下一步须在真实角度换元中保留 Jacobian 和截断，先积横向平方，证明所得复振幅及两坐标导数受 $Ct^{-1/2}$ 控制并满足联合支集条件。秩二等其余情形、全局接合、式 (35) 与 (26)、非线性输运仍未完成。⑥.7 累计漂移保留开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 3941 项构建任务，101 个物理命题和 1 个端面温度算例均通过，各核对 13 个锁定的 Git 依赖。按前述路径与 SHA-256 规则，386 项输入逐字相同，合并摘要为 `eab01b2b39538f87510732c1bfabaf6f628605310073cf3b521d53505adf977b`。382 个包对象逐字相同，摘要为 `0d15c92593141654e869ea82b3f23bff6a4e8fe0201ba1e616a90a4218cb119c`。物理命题和端面算例文件的 SHA-256 分别为 `255ab098f542018178c34a18c3f2297a4baefedc840599bd5b038455a911cfeb` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用已核对摘要的前 1193 项。原有 368 个模块源码和对象均未变化，聚合入口和审计清单仅追加。两处对新增 38 项运行 `#print axioms`，输出摘要均为 `28be51976e0a8911f42ee26157b6dc864b062cd2541081e92724addda1df5505`。合并逐项输出摘要为 `0f7a4379c0539fe4801690299edd6fa3758c4278a9cc4803eef39bf652d8b617`。两处在最终包上重新遍历全部 1231 项传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出另用 leanchecker 分两组重放 13 个新增模块，逐个核对模块名，两组均正常退出。未运行托管 CI。

### 秩一块的横向积分与原角度

- 当前目标为三维原模型至⑥.6 的 Lean 证明，⑥.7 保留开放。
- 本轮处理第四轮第六节式 (35) 的秩一三角度局部积分，需要对移动质量、速度一致的 $t^{-7/6}$ 衰减。
- 从实际局部逆出发，核对变量替换、支撑、行列式和横向平方积分。
- 已有二维衰减，还须保证横向积分后振幅的支撑和一阶导数，或以等价次序控制全部贡献。
- 直接验证局部积分，数值采样不能验收统一常数和精确换元。
- 代回后，原标量核中全部秩一驻点邻域已按原归一化支付，余项在这些驻点附近恒为零。其余角度仍需一致估计。

**来源与正确性。** 对应[第四轮第六节式 (35)](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)。[推导、量词与模块索引](RANK_ONE_ANGLES.md)列出完整换元和积分次序。命名空间为 `SlabHeat3D.Dispersion`。`AngleWindow.integral` 在固定控制参数的三维切片上使用真实行列式。`split_identity` 将横向平方分部一次，再交换积分，对横向导数逐片用二维定理。所需混合导数来自实际紧支集联合振幅。这样避开了在积分号下求导，未另证先积横向后的逐点导数命题。`rank_one_angle_decay` 返回原角度的局部积分界，常数允许依赖固定联合振幅。

**主线价值。** `scalar_without_corners` 从原整数频率核中分离整个紧质量区间内的秩一驻点，并将 LocalScalarDispersion 等价归约到剩余核。此前已移走板厚相关振幅，此处只需固定光滑截断。物理命题文件验证剩余估计足以推出原未截短板的位置传播界。下一步是秩二消元及剩余一元相位的有限阶。满秩、非驻点、盒面周期接合和整体一致界也待验证。式 (35)、(26)、后续非线性输运与⑥.7 仍开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 3955 项构建任务，104 个物理命题和 1 个端面温度算例均通过，各核对 13 个锁定的 Git 依赖。按前述路径与 SHA-256 规则，400 项输入逐字相同，合并摘要为 `08f0d4fc6ff4908c277e0f47e73fda0792ca14f9c2f6ae894c9e1d70e6029368`。396 个包对象逐字相同，摘要为 `69d3feac8dadd2210674336b0ff64b058fd69d5d86777690cafebe995a0eb79e`。物理命题和端面算例文件的 SHA-256 分别为 `fca2287ea6cb6477a3016678ad6e4c1981b6ee212db87d1a032820abf2f3aeeb` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用已核对摘要的前 1231 项。原有 381 个模块源码和对象均未变化，聚合入口和审计清单仅追加。两处对新增 47 项运行 `#print axioms`，输出摘要均为 `4da5428e7363d12f9cc0de98ae129d49bd1d9e16bcc6e3d0c64c8b05d10f27aa`。合并逐项输出摘要为 `6cf9ede7fcbf44a7160889f6c9d918e07134bb23e7530491ec6c95866413a770`。两处在最终包上重新遍历全部 1278 项传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出另用 leanchecker 分两组重放 14 个新增模块，逐个核对模块名，两组均正常退出。未运行托管 CI。

### 秩二消元的有限阶

- 当前目标是三维原模型至⑥.6 的 Lean 证明，保留⑥.7 开放。
- 本轮处理第四轮式 (35)–(36)，需要在消去两维后排除一元相位前六阶导数同时为零。
- 沿正则曲线对原梯度和能量方程逐阶求导，分别处理非零余弦及零余弦。
- 直接检验原梯度的五阶消失能否与非零切向量相容。应用到分裂坐标时还需核对曲线正则性和梯度变换。
- 用有限次精确代数与微分，覆盖重复比值和零速度。采样无法排除孤立的高阶抵消。
- 代回后，剩余核支撑中每个驻点都有实际两方向临界图和统一的局部一元振荡界。仍需把图外的两维积分接回。

**来源与正确性。** 对应[第四轮第六节式 (35)–(36)](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)。[逐式证明与模块索引](RIDGE_ORDER.md)记录精确消元和特殊中心。命名空间为 `SlabHeat3D.Dispersion`。沿曲线对原梯度求导至五阶，再从圆约束和能量恒等式还原角度切向量。`gradient_rigidity` 排除了秩一之外的正则曲线具有上述五阶消失的可能。非零余弦情形使用含重复根的三次多项式，两个零余弦时保留五阶方程。无需预设局部商代数的重数等式。

**主线价值。** `critical_graph` 由实际驻点映射的联合局部逆构造曲线。`ridge_order` 用其非零切向量证明二至六阶中有一阶非零。`OffCorners.stationary_estimate` 对原剩余支撑中的每个驻点选定同一局部盒内可用的阶数，得到含一阶振幅代价的 $t^{-1/6}$ 界。两维横向配方、局部逆、实际振幅和两个平方积分仍开放。全局还须处理非驻点、周期盒面和有限覆盖。式 (35)、(26)、后续非线性输运与⑥.7 尚未完成。

**本地验证。** 两份 Lean 4.29.0 检出各完成 3969 项构建任务，107 个物理命题和 1 个端面温度算例均通过，各核对 13 个锁定的 Git 依赖。特殊中心算例初次核对时，两个相同角度已在一次改写中同时化简，第二次改写找不到目标。删去重复步骤后两处均重新通过。按前述路径与 SHA-256 规则，414 项输入逐字相同，合并摘要为 `1e3d7b42d47ed63152001805976a0273ce7acec4b74ff145d178177b7ccfe291`。410 个包对象逐字相同，摘要为 `d2696be365ed60e22d55721bcff85b083b8022167cc5cc3a71b82a044b64a3fc`。物理命题和端面算例文件的 SHA-256 分别为 `7b8a95da883f49c97db0eb6971b10208207cb3862e4886a69a282fd912ac8e03` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用已核对摘要的前 1278 项。原有 395 个模块源码和对象均未变化，聚合入口和审计清单仅追加。两处对新增 54 项运行 `#print axioms`，输出摘要均为 `9d474cffe619aefc623d6652a7b5a7c1505445836f39ea387ef53138527ef854`。合并逐项输出摘要为 `4ba03e145a3cb10cfdc9609bab9360a05761c63e7fc8d3593f89ac4369fa3de5`。两处在最终包上重新遍历全部 1332 项传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出另用 leanchecker 分两组重放 14 个新增模块，逐个核对模块名，两组均正常退出。未运行托管 CI。

### 正则平面上的两个平方

- 目标是三维原模型至⑥.6 的形式化，⑥.7 仍开放。
- 原关口是第四轮式 (35) 中临界图邻域的三角度积分。
- 用原频率平方差和解析余项完成配方，构造保留参数的双向换元。
- 调用临界图和一元估计，还须控制行列式、截断和横向积分。
- 检查两种符号及混合导数。局部恒等式用精确证明，数值拟合无法保证邻域可逆性。
- 代回后，原相位在全部驻点附近均得到完整三角度积分界。余下非驻点、周期盒面与全局覆盖。

**来源与正确性。** [第四轮第六节式 (35)](../rounds/ROUND4_REFLECTED_PROPAGATION.md#6-质量随尺寸变化时的色散常数)中的带参数分裂及振幅积分见[证明与模块对照](STATIONARY_DECAY.md)。声明位于 SlabHeat3D.Dispersion。graph_quadratic 从平方差得到精确二次式，ridge_chart 构造与临界图共用线坐标的双侧局部逆。TransferWindow.integral 保留实际三维行列式和截断，ridge_parts 在两次分部后留下振幅的混合偏导。连同其线导数共用到三阶。核对覆盖特殊抵消点和周期盒面交点的完整提升邻域。

**主线价值。** regular_plane_decay 给出秩二和满秩处所需的共同指数。stationary_angle_decay 接入已有秩一结果，对每个原驻点先固定联合邻域，再对每个支撑于其中的联合三阶连续可微振幅选常数，最后对所有移动控制参数和正时间成立。满秩处更强的指数未单独证明。还需处理非驻点，利用整数频率拼回周期盒面，再以有限覆盖和原归一化验证有界速度标量核。式 (35)、式 (26) 的无条件接合及后续至⑥.6 的依赖仍待完成。⑥.7 累计漂移保持开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 3983 项构建任务，通过 110 个物理命题和 1 个端面温度算例，核对 13 个锁定 Git 依赖。按前述路径与 SHA-256 规则，428 项输入逐字相同，合并摘要为 `4f8e91d256667e942cae8de58f24afd8aad9de753fa4dd066d7181af59d32b05`。424 个包对象逐字相同，摘要为 `817edf67ac2dc3e3c5ad270623a4d621c63823124b37b7910ba6d1f64fc4732d`。物理命题和端面算例文件的 SHA-256 分别为 `9c50bd64d1d1d958d68a74b3d7a5511490ae88bac5b5685bd80aa122123b9be6` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用已核对摘要的前 1332 项。原有 409 个模块源码和对象均未变化，聚合入口和审计清单仅追加。两处对新增 50 项运行 `#print axioms`，输出摘要均为 `264f8144c21f2d28b65fa37ccf4731f3353753a81e3d6f28656ab1427e9e406a`。合并逐项输出摘要为 `acab23cf30db1cc2c8b78fa668095c9d134cdbceb288141fbcfd48c42a568ed1`。两处在最终包上重新遍历全部 1382 项传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出用 leanchecker 分两组重放 14 个新增模块，逐个核对模块名，两组均正常退出。未运行托管 CI。

### 非驻点、紧支撑覆盖和原周期核

- 目标是三维原模型至⑥.6 的 Lean 证明，⑥.7 保持开放。
- 原关口是第四轮式 (35) 及其在 (26) 中的实际调用。
- 在原角度空间沿非零方向分部两次，再对联合紧支撑取有限覆盖。
- 调用全部驻点的局部定理，还需处理周期盒面、整数频率和归一化。
- 使用精确积分恒等式。有限时间采样无法保证全频率估计。
- 代回后，原开板式 (26) 和四阶返回界成立。第三轮式 (21) 右侧也达到目标阶，图到右侧的估计仍待证明。

**来源与正确性。** 上轮已在远端 423c908 核实全部驻点的局部积分。此次[证明、公式与文件对照](SLAB_DISPERSION.md)接回[第四轮](../rounds/ROUND4_REFLECTED_PROPAGATION.md)式 (35)、(26) 和[第三轮](../rounds/ROUND3_RECEIVER_PAIR.md)式 (21)–(22) 的右侧。SlabHeat3D.Dispersion 中的 local_angle_decay 在非驻点用实际方向导数分部两次。compact_decay_cut 在移动参数和提升角度的联合紧集取一次有限覆盖。lift_average 用整数周期逐坐标拼接。scalar_decay 和 strip_amplitude_decay 恢复原归一化、全部整数频率和两个时间符号。对反射振幅族使用已经证明的条带界。只给统一光滑界的一般振幅族仍缺独立的一致常数证明。

**主线价值。** SlabHeat3D 中的 slab_position_decay 和 slab_covariance_decay 已在未截短的实际两端阻尼 Hartree 开板上完成式 (26)。对固定正 pinning、单位摩擦、固定穿越倍数和板厚对横向尺寸之比的固定上界，阈值和常数在尺寸、原格点和时间之前选定。slab_return_tail、slab_return_bound 已去掉四阶返回上界中随板厚增长的因子。slab_triangle_decay 对式 (21) 右侧恢复完整体积、面积、耦合和三角时域，得到有界动力学厚度下的 $O(n^{-1/6})$。以上均为精确证明，未使用数值拟合。

**未接入。** 下一步可从第三轮式 (19)–(20) 的端面能量积分和格点收缩入手。需对发送与接收端保留共同频率、延迟、带号矩阵和负时差的转置。再接三角窗的概率测度、时间变换和原图，才能由已证的正上界推出式 (27)。真实非线性替换、其他配对、带符号碰撞识别与后续至⑥.6 的实际依赖仍待完成。⑥.7 累计漂移保持开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 3998 项构建任务，通过 114 个物理命题和 1 个端面温度算例，各核对 13 个锁定 Git 依赖。按前述路径与 SHA-256 规则，443 项输入逐字相同，合并摘要为 `e48a2ba1b8e4487c6351268b64ae9d94f24c9b0e15a53eccf959d47ee0cbd7e3`。439 个包对象逐字相同，摘要为 `7cfddef70372590fe0d7ec2b1cd3e36f92a766decc373c3e51917b359a1a9ae8`。物理命题和端面算例文件的 SHA-256 分别为 `5f955a8d1da4b5e93318adea3a674a687021d3a60579615710a9939f0ca087bb` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用已核对摘要的前 1382 项。原有 423 个模块源码和对象均未变化，聚合入口和审计清单仅追加。两处对新增 56 项运行 `#print axioms`，输出摘要均为 `bfff6f2a9c2f2e9a27886e176db650cc557310f9a3702856bafac723cb489b93`。合并逐项输出摘要为 `aa02f96671f55222c88a5b9c6334f5dfa06a23d2aa6bae7cb06f4f788c462f40`。两处在最终包上重新遍历全部 1438 项传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出用 leanchecker 分两组重放 15 个新增模块，逐个核对模块名，两组均正常退出。未运行托管 CI。

### 共同频率的两对端面外腿

- 目标是三维原模型至⑥.6 的 Lean 证明，⑥.7 保持开放。
- 第三轮式 (21) 的右侧已有目标阶，仍须从原带号图推出该界。
- 沿状态与对偶传播积分端面耗散，直接处理两个不同时延和共同频率。
- 接回式 (18)–(20) 的实际格点收缩，还要支付窗权、时间变换和原图识别。
- 用有限板精确不等式核对所有尺寸因子。数值采样不足以判定延迟和频率一致性。
- 时差坐标中的带号量已得到式 (21) 的上界和 $O(n^{-1/6})$，包括记录时长的中窗平均。原有序时间域的等式仍待证明。

**来源与正确性。** [证明和模块对照](SIGNED_CROSS.md)连接首轮 (6)–(7)、第三轮 (18)–(21) 和第四轮 (27)。SlabHeat3D 中的 physical_port_bounds 已在真实两端阻尼 Hartree 板上证明独立延迟和共同频率的复双线性界。native_lag_cov 核对负时差的转置，slab_cross_integral 保留四个格点指标，给出频率收缩等式及双半轴绝对积分界。每对发送点先合并接收端的和，因而取模后仍只付一份板体积。将有界三角窗直接乘进时间密度即可保留这个界。window_integral、segment_bound、row_bound、triangle_integral 和 middle_cross_bound 逐层验证可积性。此步未用有限体积指数率或式 (17) 的频率混合。

**主线价值。** middle_cross_decay 对时差坐标中完整的带号收缩和记录时长平均给出目标阶。有限板上界允许 $g\ge0$，代入色散得到衰减时取 $g=1$，两端摩擦均为一。先固定 $\nu>0$、穿越倍数、宽厚比例和动力学厚度上界，再选阈值与常数。物理核对取两端原符号、$z\delta n$ 到 $zBn$ 的中窗、$L=Bn$ 和首轮配对系数，包含面积归一化。

**未接入。** 下一步把 (6) 两条传播链逐项代回带号收缩，并证明从两个有序单形及记录内时间到时差坐标的分片保测换元、边界及重排。高斯配对来源、任意可测时差子域推广和第四轮 (27) 对原图的完整断言仍待证明。第三轮 (17)、原文精确耗散积分及筛选接收投影须另核。真实非线性差和至⑥.6 的后续依赖仍开放，⑥.7 累计漂移不在本次闭合范围内。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4019 项构建任务，通过 117 个物理命题和 1 个端面温度算例，各核对 13 个锁定 Git 依赖。按前述路径与 SHA-256 规则，464 项输入逐字相同，合并摘要为 `ee5180022020911cb3311cc8c51c442f38c7b81b21f8bdde5fad77cbd0415ffa`。460 个包对象逐字相同，摘要为 `e662cadab4ec70763b8889059b326058f10b60fada246c71a2261803227e2e74`。物理命题和端面算例文件的 SHA-256 分别为 `6ffe722bc36885611896515e9a351d469e9a8d514a278fd6aa5a19f12e96f261` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用已核对摘要的前 1438 项。原有 438 个模块源码和对象均未变化，聚合入口和审计清单仅追加。两处对新增 80 项运行 `#print axioms`，输出摘要均为 `67c65130b86f1fa694c5defb76b0174634debd4135fac10d1c71985240fd9778`。合并逐项输出摘要为 `55bf307dc24b44f44426e0fea9bc449f0253d55db64d2a6b959cfab129d047b3`。两处在最终包上重新遍历全部 1518 项传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出用 leanchecker 分三组重放 21 个新增模块，逐个核对模块名，三组均正常退出。未运行托管 CI。

### 原有序时间域和交叉图

- 总目标为原三维板至⑥.6 的形式化，⑥.7 累计漂移保持开放。
- 原关口是首轮式 (7) 的实际带号积分。要证明它等于已受控的时差积分。
- 展开两端符号和，逐坐标平移或反射，核对有序域、窗权和积分次序。
- 调用 middle_cross_decay，阈值与常数先于尺寸和弱耦合。仍须核对高斯配对在原展开中的来源。
- 这里需要精确等式，有限轨道抽样不能判定保测或重数。
- 已把两级界代回首轮式 (7) 的原实数积分，并证明对所有可测时差截取一致消失。

**来源与正确性。** [原有序域证明与文件对照](ORDERED_CROSS.md)对应首轮 (6)–(7)、第三轮 (21)–(22) 和第四轮 (27)。SlabHeat3D 的 orderedGraph 按原实坐标定义，含两条独立有序单形、共用的端口对、负时差转置和一份面积分母。pair_at_times 核对完整格点和，clock_preserving 以逐坐标平移、反射和交换证明五维推前测度不变，clock_domain 与 clock_pullback 核对开域及窗权。term_integrable、record_integrable 和 original_middle_bound 分别验证内部时间、记录内时间和外层平均的可积性。original_middle_eq 将原中窗逐值接回已证的时差积分。

**主线价值。** restricted_middle_bound 保留第三轮 (21) 的闭截取，即使截取半径小于最长记录也成立。restricted_moments 给出 (22)。取两端原符号、单位摩擦和单位键系数，ordered_decay 在首轮 (7) 的完整积分上证明第四轮 (27) 的两级界。第一常数在动力学厚度上界之前选定。ordered_vanishes 由正有限厚度极限本身推出弱耦合条件最终成立，并对每个误差给出所有可测截取共用的尾段。这里取模前已对格点求和。没有给各格点项分别取模后的同阶估计。

**下一处接合。** 从首轮 (5) 平方中两条 (6) 的乘积出发，核对同浴高斯四个中心平方的联合矩、两个交叉泡的重数和原协方差，同时保留其他配对。原链的初始动量二阶变分、真实期望与谐参考的差、深层返回仍需证明。独立的第三轮 (17) 以及筛选通道识别仍开放。单图消失没有关闭完整穿越极限、后续至⑥.6 的依赖或⑥.7 累计漂移。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4034 项构建任务，通过 121 个物理命题和 1 个端面温度算例，各核对 13 个锁定 Git 依赖。新增核对最初未展开局部协方差记号，极限算例的板厚也有类型推断错误。显式调用 native_lag_cov 和自然数转实数后，两处完整重跑均无诊断。按前述路径与 SHA-256 规则，479 项输入逐字相同，合并摘要为 `8301fe07b746a6b11ccd59b99c3f2b36ee1dccc2bda41e598d26c62cd4cf9cbc`。475 个包对象逐字相同，摘要为 `644db5aa56b7beab5062238b27d33a7c53e40f75aedcb06247ff0e9277d5a53e`。物理命题和端面算例文件的 SHA-256 分别为 `c59bf9489b9237f5c8c54bc6d13dc044ef277a9e6049ad15f349eab16fd5c9c2` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项输出复用已核对摘要的前 1518 项。原有 459 个模块源码和对象均未变化，聚合入口和审计清单仅追加。两处对新增 57 项运行 `#print axioms`，输出摘要均为 `fb990f0f75cfcfa4ba15cfb5894b4e1f9636c6e67bd3fd25b0e3b4b50def7f1e`。合并逐项输出摘要为 `3737edc92fb0dd9146189da3d7db564c30a6c0c06aca7d3511f2424f4420a763`。两处在最终包上重新遍历全部 1575 项传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出用 leanchecker 分两组重放最终的 15 个新增模块，逐个核对模块名，两组均正常退出。未运行托管 CI。

### 四个中心平方和交叉配对来源

- 目标仍为三维原板至⑥.6 的 Lean 证明，保留⑥.7 开放。
- 首轮式 (7) 已有一致消失率，需核对它在式 (5) 的真实展开中如何出现。
- 推导四个中心平方的高斯联合矩，逐项识别交叉重数与剩余项。
- 代回共同端口的两条 (6)，核对协方差次序、三角域和系数。原变分与同浴路径识别按实际证明记录。
- 使用精确矩等式，近似采样不能验证配对重数。
- 已证明共同高斯律下完整项与保留五项之差逐时等于 (7)，中窗差在原缩放下消失。两点函数已分解为初态和共同端口贡献，指定布朗驱动的实现仍待接合。

**来源与正确性。** [共同高斯律、四点矩与代回](GAUSSIAN_CROSS.md)对应首轮 (5)–(7)。GaussianReadings.four_squares 从线性读数的高斯律和零均值推导联合矩。邻域两端的指数权提供积分号下两次求导的支配，不需要逆协方差或互异时刻。lag_form_lower 以最早时刻消去交叉项，证明原有限板任意有限时空协方差矩阵半正定。lag_projective 利用锁定依赖中多元正态对子集的限制定理，按 BrownianMotion.Gaussian.ProjectiveLimit 中的有限维延拓方法，在所有实时间与格点上构造 lagFieldLaw。field_four 将四个中心平方接到同一概率律，中心值已核对自洽剖面。field_bath_covariance 进一步证明初态和两个端口面的精确协方差分解。

**主线价值。** field_graph_difference 逐时抽出两条原 (6) 相乘时的交叉项。三个双泡各带 4，三个环各带 16。乘入两链系数和一份面积分母后恰为已证衰减的 orderedGraph。field_middle_difference 与 field_cross_vanishes 将此识别延伸到原中窗。删去的是早晚交叉双泡，其他两种双泡和三个环仍在 remainingGraph 内。此步直接使用精确矩和积分，未用拟合。

**下一处接合。** 当前共同律定义在坐标柱集上，时间积分在固定时刻取期望之后进行。下一步在 BathNoise 已有的 bathLaw、bathPath 上实现同浴 Hartree 传播，核对布朗卷积的联合律及与平衡初态的独立性，并支付路径积分交换。原初始动量变分、真实与谐参考的差、其余配对与深层返回仍待处理。至⑥.6 的剩余依赖和⑥.7 累计漂移保持开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4052 项构建任务，通过 125 个物理命题和 1 个端面温度算例，各核对 13 个锁定 Git 依赖。按前述路径与 SHA-256 规则，497 项输入逐字相同，合并摘要为 `187963d311392bc59cdd883dab39d20915d5826da7ec7e8f33177d1ea6905361`。493 个包对象逐字相同，摘要为 `1c88020fbff301f89412b832b742c9fe6308898b54c95a79952b3a09e9b74f2e`。物理命题和端面算例文件的 SHA-256 分别为 `ca5a2a9410bebd0471f0d84d92e8453d18e358281019d35c2671d8aa457c8b2f` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

原有 474 个模块源码和对象均未变化，聚合入口和审计清单仅追加。逐项输出复用已核对摘要的前 1575 项。两处对新增 75 项运行 `#print axioms`，输出摘要均为 `5e61829781351d60f95304fac54c68be6cb53ff25cb2cd6d7ca8eecde4e6b3d9`。合并逐项输出摘要为 `1df3198111ac21c04ed024b94f062a03217279a7730f13df87570d1e17946071`。两处在最终包上重新遍历全部 1650 项传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出用 leanchecker 分两组重放全部 18 个新增模块，逐个核对模块名，两组均正常退出。未运行托管 CI。

### 指定布朗端口的卷积

- 目标仍为三维原板至⑥.6，保留⑥.7 开放。
- 首轮 (5)–(7) 需要把共同高斯律接回指定端口。须精确得到两响应在共同时间区间上的内积及联合高斯性。
- 直接对已有连续 bathPath 构造确定性核的路径积分，核对共同时间与不同端口。
- 使用上轮 field_bath_covariance 的初态和浴分解。还须验证初态独立、轨道方程和期望交换。
- 先在固定板做精确等式，无尺寸一致误差或拟合假设。
- 代回后，指定端口与独立高斯初态的显式位置场已在全部非负时间上实现共同律。先逐样本积分两条原链也得到同一中窗差。

**来源与正确性。** [指定布朗端口的连续位置场](BROWNIAN_FIELD.md)对应首轮 (5)–(7)。positionResponse 从原 qp 的终点零值和 pp 导数得到反向响应。path_port_ae 逐事件验证样本积分与均方积分等价。weighted_port_pair 从布朗协方差的最小时间公式推出两响应的共同时间积分。driven_gaussian 通过闭线性空间与独立端口给出所有有限线性组合的高斯律，允许零方差及重复时刻。drive_finite_law 和 forward_law 把独立能量初态和端口响应之和接到上轮 lagFieldLaw 的全部非负时间坐标。没有重置任一端口的历史。

**主线价值。** drive_abs_four 用四个单点四次矩控制绝对值，drive_term_integrable 在每块固定板、每个固定记录时长上处理完整路径与两个原单形的乘积积分。drive_graph_eq 将逐样本积分后的期望代回原六项。drive_middle_difference 和 drive_cross_vanishes 因此只消去交叉双泡，保留另外五项。跨尺寸衰减沿用带号求和后的原界。外层记录与中窗仍对期望积分。这里检验的是联合律和积分交换的精确等式，未另做采样拟合。

**下一处接合。** 将显式位置和动量接到指定端口样本下的完整 Hartree 积分方程，核对高斯能量坐标推到物理相空间后的平衡初态。还要证明原非线性变分、期望差、其余配对和深层返回。至⑥.6 的其余依赖及⑥.7 累计漂移保持开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4070 项构建任务，通过 129 个物理命题和 1 个端面温度算例，各核对 13 个锁定 Git 依赖。初版联合可测性证明在直接处理具体位置场时超出 Lean 的默认计算步数。改为先对任意联合可测位置读数证明同一乘积可测，再代入实际场，原限额下通过。按前述路径与 SHA-256 规则，515 项输入逐字相同，合并摘要为 `4f7120b1808e40f401d157e80657a115516135c993cabca5505724b6eb88359f`。511 个包对象逐字相同，摘要为 `986b235a80197328ac406848dba36cb75995ed79666a010676f212d428bd97b1`。物理命题和端面算例文件的 SHA-256 分别为 `ac7b6a5eeaaf70007689a92cb7620916a35e5f78ac3e774c1934fa97a5510899` 与 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

原有 492 个模块源码和对象均未变化，聚合入口和审计清单仅追加。逐项输出复用已核对摘要的前 1650 项。两处对新增 72 项运行 `#print axioms`，输出摘要均为 `21a22e00342c34bc446859bcc2b878eb46af8247f95af5366fbd79c6d28ec778`。合并逐项输出摘要为 `bd65979b5b871302dee4c903fe10717721c3892a971a30fb64049932010f1554`。两处在最终包上重新遍历全部 1722 项声明的传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出用 leanchecker 分两组重放全部 18 个新增模块，逐个核对模块名，两组均正常退出。未运行托管 CI。

### 同浴 Hartree 相空间轨道

- 目标仍为三维原板至⑥.6，保留⑥.7 开放。
- 首轮 (5)–(7) 需要把显式高斯位置读数识别为指定初态、指定两面布朗输入下的真实谐参考轨道。
- 从连续加性输入的积分方程构造相空间解，核对位置投影及初态分布。
- 复用能量坐标、原端口记录和上轮 driveField。还须支付非线性变分和差项。
- 在每块有限板上核对精确等式。采样不能判定联合分布或轨道唯一性。
- 代回后，(7) 中的高斯项已在指定参考方程的物理样本上成立。真实链与参考解的轨道差和初态权重均已显式给出。

**来源与正确性。** [同浴轨道、回返和初态权重](REFERENCE_RECORD.md)对应首轮 (5)–(7) 及其前面的 Hartree 准备。reference_record 与 reference_unique 对任意连续端口样本验证完整方程和唯一性。reference_density 核对相空间归一化，reference_projection_ae 在一个共同满测集上识别所有位置读数。reference_graph_integral 和 reference_cross_vanishes 将原带号时间积分与中窗结论接到该物理解。这里未另证完整相空间过程平稳。

**主线价值。** native_return 同时给出 qp 和 pp 两条传播列对真实三次力的卷积。prep_transfer 和 prep_normalized 保留真实准备的全部权重及其可积性等价。二者区分了动力学误差和初态误差，均未给出穿越尺度上的小量。交叉双泡之外的五项仍保留。

**下一处接合。** 对固定端口历史的真实初始动量求导，接回 (5) 的 J、Z 和分部所需的矩，再检验 (6) 两次插入及其余项。首轮的真实期望差、其他配对与更深返回，后续至⑥.6 的其余依赖和⑥.7 累计漂移仍开放。

**本地验证。** 两份 Lean 4.29.0 检出分别完成 4084 项构建任务，核对 13 个锁定 Git 依赖，通过 134 个物理命题及 1 个端面温度算例。新增的五个命题分别展开物理积分方程、参考密度、所有时刻的共同投影、真实回返两条传播列和换测度。试编译时新模块曾与已有 LinearRecord 同名，导致临时导入冲突。新模块已改名 ForcedPropagator，恢复临时目录中原依赖后重编。原有 510 个模块的源码和对象均与上轮相同，聚合入口和审计清单仅追加。

按前述路径与 SHA-256 规则，529 项输入逐字相同，摘要为 `b74608978a8462836228230ff650a25eafb7271c2ab55ffa4eff31af814dedf7`。525 个包对象逐字相同，摘要为 `8e23344a7a4ca1806966855b603b273fabc473150a0d6e6c6dfcbc08c590ecba`。两份物理命题文件摘要均为 `54fede33f5b1403aa9a3f1a97a4148add5718fdb1cb66aadbe1f2e9316b72df3`，端面算例均为 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

逐项审计复用已核对摘要的前 1722 项。两处对新增 71 项运行 `#print axioms`，输出摘要均为 `3e5f3e1071d540f330df9485757e492844f36f22710d03a73fd40cd6a053f623`，合并逐项摘要为 `5e1a88355b05de5f10942d26e1a7aafdac6bc9d27e39da98a0e3241e823e26a8`。两处在最终包上重新遍历 1793 项声明的传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出用 leanchecker 分两组重放全部 14 个新增模块，逐个核对模块名，两组均正常退出。未运行托管 CI。

### 原轨道的初始动量变分

- 目标是从原三维板至⑥.6，保留⑥.7 开放。
- 首轮 (5) 要求真实端面动量的一、二阶导数，并需要真实律下可积的分部控制。
- 固定同一浴历史，先在整个有限时间窗对初态曲线求导，识别两条变分方程。
- 复用原轨道唯一性、线性积分方程与四次漂移导数。温差变分的输入不同，不能直接代入。
- 先做逐样本精确证明。有限窗局部常数可依赖轨道和尺寸，仍须核对取期望和穿越尺度。有限差分无法证明这些等式。
- 代回后，首轮 (5) 已在真实准备下成立，保留 J² 和 pZ 两项，并在 (1) 中得到可积的完整三角窗。

**来源与正确性。** [初始动量的两次变分与原净热响应](MOMENTUM_RESPONSE.md)给出首轮 (1)、(5) 到 Lean 的逐项对应。证明在一致范数下对原初态求导。线性方程对所有连续输入可解，结合唯一性识别局部逆。二阶方程含原三次力的二阶导数。按乘积实际需要的指数使用已有有限窗能量尾界，逐项证明联合可测与可积，允许在几乎每条固定浴历史下做两次动量分部。没有对布朗时间求导，也没有用谐初态替换真实准备。

**主线价值。** transition_variation_identity 将真实转移期望除以一次面积接到两端带号变分和。heat_variation_window 将该式代入原净热温差导数，给出三角窗可积性。固定窗常数可以随尺寸与时间增长，不足以说明穿越尺度上的误差趋零。

**下一处接合。** 在同一真实一阶变分中分离 Hartree 传播和剩余力，按 (6) 的两次有序插入核对三条传播列和系数，保留完整余项。还要处理 pZ、非高斯差、其余配对和更深返回。至⑥.6 的其余依赖和⑥.7 累计漂移仍开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4101 项构建任务，核对 13 个锁定 Git 依赖，分别通过 140 个物理命题和 1 个端面温度算例。新增六个核对覆盖整段轨道的初态光滑性、两次变分方程、单坐标普通导数、两项各自可积、含端口符号与面积的 (5) 以及原净热导数。试编译 WindowGrowth 时，局部记号出现在节变量类型中，Lean 退出码为零但给出占位警告，逐项检查发现 sorryAx。把该处类型显式写成 PreparedSample n M 后重编。最终两个构建的新增模块都无此警告，公理审计也排除了该依赖。

按前述路径与 SHA-256 规则，546 项输入逐字相同，摘要为 `a30571b6bca51871585ebb421166cf33088a2f1283c1512d1cfbc4c5758bd6b5`。542 个包对象逐字相同，摘要为 `3c70fbf001824f78820c72bee78c79e0aaf092f04d5d16da3adc6fafdf1c265d`。物理命题和端面算例的文件摘要分别为 `54135366859301dfceff40e23b93fa77962414a3ea9bce4f2f1c508bc007891e` 和 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

原有 524 个模块的源码和对象未变，聚合入口和审计清单仅追加。逐项输出复用已核对摘要的前 1793 项。两处对新增 80 项运行 `#print axioms`，输出摘要均为 `4d60b8b8bb8d34ab28c9b48b059845ff8392626838e168771df5206141256e00`，合并逐项摘要为 `672fe61c1f4bacd7c1a1f1b312354362e4c95227b3ba034cd6a3bb5c7921c582`。两处重新遍历最终包全部 1873 项声明的传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出用 leanchecker 分两组重放全部 17 个新增模块，逐个核对模块名，两组均正常退出。未运行托管 CI。

### 从真实变分到两次有序插入

- 目标为原三维板至⑥.6，保留⑥.7 开放。
- 首轮 (6) 要求原 J 中两次有序插入精确对应三条传播列，平方后还要保留全部交叉、深层返回与 pZ。
- 从同一初始动量切向方程分离 Hartree 漂移，逐样本迭代并在原两条时间单形上核对平方项。
- 调用上轮变分、原传播列和参考图积分，实际期望与参考期望仍需比较。
- 固定板和有限窗先求精确等式及可积性。穿越尺度还要求带号误差趋零，有限窗常数不能支付该要求。采样不能代替系数与余项恒等式。
- 代回原式后，真实中窗与保留全部其他项的中窗之差恰为式 (7) 中窗积分的负值。指定穿越尺度上这个差趋零，原式的其余带号合计仍待识别。

**正确性。** [从真实切向方程到净热中窗](ORDERED_INSERTION.md)逐式列出证明与来源。momentum_iteration 的三层余项仍用真实切向解。ordered_insertion 和 square_graph 在开放单形上保留两个独立时间次序、同一条样本轨道和同一对端口。actual_graph_integral 支付固定时长的期望交换。graph_preparation_split 保留两条实际轨道的差和完整初态权重差，两项分别可积。other_path_integral 支付含交叉、深层与 $pZ$ 的组合可积。heat_middle_cross 和 heat_cross_vanishes 在原净热导数、单份面积和原窗权下分别给出精确负号与消失。

**对主线的作用。** 现在可以从真实热读数中删去这一项，代价沿规定序列趋零。初态权重上界和路径指数矩依赖固定板，不能由此删去非高斯差。保留的五项与其他返回未作逐项小量假设。此图不重复加到首轮 (2)。尚未得到 (12) 的完整匹配、阶段①或至⑥.6 的全链。⑥.7 累计漂移保持开放。

**下一处接合。** 回到阶段①的真实源估计。[R12 (102)](../rounds/ROUND12_TRUE_QUADRATIC.md)需要按时间加权的 $L^2$ 界，[R24 (212)](../rounds/ROUND24_DRESSED.md)直接用它处理随时间变化的真实测试和固定层频率权。先从现有原浴热等距式与反演推带权界，核对 $M$、时间伸缩和 $n$ 倍端点。固定终点的无权估计本身只支付常数权。具体可先用平稳重启把 $Q+S$ 和 $S-Q$ 的终点二阶矩移到每个子区间，再分别极化不交增量，检验阶梯权下能否由二者的平均直接得到 (102)。此处仅记录待证路线。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4115 项构建任务，核对 13 个锁定 Git 依赖，通过 146 个物理命题和 1 个端面温度算例。新增六项分别展开力的符号、含真实切向解的三层余项、两次插入及开放时间域、真实平方图的期望、完整相关与原净热中窗的负号。

按前述路径与 SHA-256 规则，两处 560 项输入逐字相同，摘要为 `2d66a96f5478e5f7b9a497f1fe058237742eb385270194605461dd53a543da2d`。556 个包对象逐字相同，摘要为 `f88d895da3ee77bb22fbfda3b851c433ac4e3088c84dee3fdb7946b77e0f74d1`。物理命题和端面算例的文件摘要分别为 `7c56e3dee00344b331bb9c8464b1c87f4201c44692411d4a95c6a5a03c4ed1fb` 和 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

原有 541 个模块的源码和对象未变，聚合入口和审计清单仅追加。前 1873 项逐项输出复用已核对摘要的上轮记录。两处对新增 52 项运行 `#print axioms`，输出摘要均为 `09d4f361b37eee53eada4d5306b47cfa2dc9e2c7243105946103817762342625`，合并逐项摘要为 `1c9cfef903b45a29e4553972445d321d27bf35efe4c1783d6f443c4d40cc2261`。两处重新遍历最终包所列 1925 项声明的传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出分两组用 leanchecker 重放 14 个新增模块，逐个核对模块名，两组均正常退出。未运行托管 CI。

### 真实源的时间权与穿越时间测试

- 原目标仍为三维确定性板至⑥.6。上一轮已把 (7) 接回原热响应，远端与验证提交 e47adab 一致。
- 阶段①需要 R12 (102) 的精确常数 $M$，使固定层测试按体积归一和穿越时钟换元后不随板尺寸发散。
- 先在每个子区间上同时处理 $S+Q$ 和 $S-Q$，由二阶矩极化求阶梯权的界，再移到真实转移源。
- 调用原热记录、反演和等温重启。固定终点常数权尚未支付一般时间权及 R24 (212) 的测试适配。
- 直接在原律上证明，不用数值拟合代替跨尺寸常数。时间测试的有界性与最终匹配误差消失分别验收。
- 代回 R24 得固定输入换权的 $L^2$ 误差界和随时间变化测试的第一条 (212)。归一化后常数只依赖窗长。第二条生成元等式及 (211) 的极限仍开放。

**正确性。** [证明与来源](WEIGHTED_SOURCE.md)按原浴热、真实转移期望、反演双线性配对、穿越时钟四步列出。平稳重启给每一对端点的平方距离。两个符号分别极化，分开处理阶梯权，随后用 $S$ 的连续标量配对和任意 $L^2$ 权对偶得到 R12 (102)。两种符号间没有独立假设。实权和复权均得论文常数 $M$。有限窗能量支配只用于可测性、可积性和连续性，最后的常数中没有这项费用。

**对主线的作用。** 对已知归一 Gibbs 范数有界的固定层输入，光滑紧支撑时间权逼近频率权时，可直接用时间 $L^2$ 误差。对变化的输入，clock_test_bound 以连续代表及每段的积分速度表达 $H^1$，给出 $|\mathcal F(Z)|^2\le 2\int\|Z\|_*^2+2B^2\int\|Z'\|_*^2$。没有把测试系数范数当成真实 Gibbs 范数，仍须支付各阶之间的适配，特别是增长阶费用。该界没有给出固定层消失。

**下一处接合。** 用真实轨道的反演把 $[f,P_t\sigma]$ 接到 [physical_micro_pair_dynkin](../../lean/SlabHeat3D/TrialDynkin.lean) 的 $\sigma$ 与 $f$ 配对，处理含时间系数的实际多项式，再证明 R24 (212) 第二式。按 [R101 第五节](../rounds/ROUND101_SLOW_DRIFT.md)，两端之差整体乘 $n$。保留阶段①至⑥.6 的其余依赖和⑥.7 累计漂移开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4133 项构建任务，核对 13 个锁定 Git 依赖，通过 153 个物理命题和 1 个端面温度算例。新增七项分别核对子区间两种符号的平方距离、原路径加权源、真实浴期望下的实权范数、复权平方界、含动量反演和时钟的尺寸因子、固定输入换权误差及展开到真实转移读数的 (212) 第一式。

按前述路径与 SHA-256 规则，两处 578 项输入逐字相同，摘要为 `4287f947513b119251f058d8e6f1dc16070addbb00db90276d415b5f5636bfb3`。574 个包对象逐字相同，摘要为 `924ec6bace083b915fab391ff1f5d76dc94b057e4cce8ba0aef887726afcf3a0`。物理命题和端面算例的文件摘要分别为 `65a1230565edf806cf3d55186b1c905044492fae5f459cff9290e0efda6f325a` 和 `1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`。

原有 555 个模块的源码和对象未变，聚合入口和审计清单仅追加。前 1925 项逐项输出复用已核对摘要的上轮记录。两处对新增 54 项运行 `#print axioms`，输出摘要均为 `b524ae23577efc3a13850bd927feeb70a7a739cb14bff7de0ad2363f73b48b87`，合并逐项摘要为 `691d3fe1525f7c97d6cec32c64a2dd29be1e440a44ee49b1ef7c201763ef657a`。两处重新遍历最终包所列 1979 项声明的传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出分两组用 leanchecker 重放 18 个新增模块，逐个核对模块名，两组均正常退出。未运行托管 CI。

### 真实生成元的时间分部和端点费用

- 继续三维原板至⑥.6。上轮已同步 ba28f1d，付清 R12 (102) 和 R24 (212) 第一式。
- 阶段①还需 (212) 第二式。用它处理 (213) 时两侧除以 $n$，归一体积下的端点费用应随 $n$ 消失。
- 将真实动量反演配对转到初始源加权的正向 Dynkin 公式，在穿越时钟上对随时间变化的测试分部。
- 调用固定板的物理轨道反演、真实生成元及 Gibbs 矩。须核对复系数、端点和时钟，以及哪些范数可一致控制。
- 先直接处理有限板上的真实测试。权重、反演和精确系数由恒等式检验，数值拟合无法判定这些等式。
- 代回 (212) 得两端之差整体乘 $n$。再除以 $n$，对固定 $B>0$、测试与一阶导数归一时间能量一致有界的可微族，$\mathcal F(LZ)$ 的平方为 $O((n+1)^{-1})$。分阶替换误差由差及其时间导数的两份能量直接控制。

**正确性。** [推导与适用范围](GENERATOR_PARTS.md)从真实端点反演、固定测试 Dynkin 和内点乘法法则出发，零时刻单独处理。源的平方积分恰为端面面积，来自零时刻变分和不同端面标签的分离。有限复系数组合逐项计算真实生成元及代表。第二式要求输入、时间导数、生成元输出连续至端点，内部可微。第一式和替换差仍可用逐段原函数加平方可积导数。尚未将第二式延拓到任意弱时间导数。展开有限和后直接重复书写分部等式的尝试在 Lean 归约超时，现由 finite_trial_data 提供 clock_parts_expanded 的五项前提，另有直接的 finite_trial_bound。没有增设生成元定义域公理。

**主线作用。** (213) 第一式中真实 $L$ 的读数已消失，无须二阶时间导数。对实际 $O_j$ 还要核对真实范数，证明 [R20 (176)](../rounds/ROUND20_TRUE_ENDPOINT.md) 并对升阶和时间导数付费。(213) 的三腿平均、(221) 的精确端点及增长阶尾仍开放。没有推出 (211) 或穿越极限。

**下一处接合。** 复用[已有真实分阶](GIBBS_POLYNOMIAL_GRADES.md)的 gibbsNextGrade 和实正交投影。将二次源接入低次子空间，利用源的反演偶性，把高阶正交转成 (221) 所需的复端点配对精确为零。再沿同一分解处理 (176) 的矩阵元、升降阶和一致范数。保留⑥.7 累计漂移开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4147 项构建任务，逐项核对 13 个锁定 Git 依赖，通过 160 个物理命题和 1 个端面温度算例。新增七项展开首尾反演、真实源配对、源平方积分、传播平方界、分部公式、生成元平方界和有限复组合的真实生成元。

按前述路径与 SHA-256 规则，两处 592 项输入逐字相同，摘要为 `b16e594bf96e615d50abe6ad3994fd69d8a6113412f8952fbcee973fb88dcd49`。588 个包对象逐字相同，摘要为 `19a035a90de911b3a3ec6bca465c7fdb450cc5115ec9190bdf904fc51b0b080f`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `4761ed1ffd3da91de2c28c3c67fc7a0293beda27111ec33050e10cc2a7494d6d`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 573 个模块的源码和对象未变，聚合入口与审计清单仅追加。前 1979 项逐项输出复用核对过摘要的上轮记录。两处分别对新增 41 项运行 `#print axioms`，输出摘要为 `3a3d8d29e6b7b26441ebf419e1a4ba1304d1800649a7515aa2cd29fd01386700`，合并逐项摘要为 `28213828f316825d8115feeb871b216c6c46f7fb2178560fee6e5a9c3a47188c`。两处重新遍历最终包所列 2020 项声明的传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出分两组用 leanchecker 重放全部 14 个新增模块，逐个核对模块名，两组均退出 0。本轮没有运行托管 CI。

### 真实分阶的精确端点与有限层配对

- 继续三维原板至⑥.6。上轮有实质进展，分部和两个端点费用已在 a9b86fe 同步。
- (221) 需要乘 $n$ 后仍精确为零的边界。上轮对除以 $n$ 后的平方给出 $O(1/(n+1))$，不足以消去原边界。
- 将真实二次源放进低次子空间，对每个偶高阶取真实正交，接到随时间变化的复测试和有限层求和。
- 复用 Gibbs 投影、反演和 (212)。须支付实际生成元的分阶拆分与相邻抵消，不能把未证的系数估计当作已知。
- 先在任意有限层数处理恒等式，保留最外层和向下返回。数值拟合无法证明精确零或判定遗漏的返回项。
- 代回 (221) 后，时间端点和层间升阶已精确消去。首层下降、各层对角与后继下降、带 $-n\epsilon$ 的末层均保留。三角解由真实升阶坐标和给定同阶演化构造，未使用无限层求和。

**正确性。** [证明与来源](GRADED_TOWER.md)在真实 Gibbs 空间证明整个生成元向量的三块分解。下降用反演伴随排除更低块。最高升阶与低次投影无关，原乘积每个标签给一次带号三次替换。低次源的末端正交对所有复系数成立，起点由显式解的零初值消去。包含零耦合、单层截断和零长度时间窗。曾在试写时把系数函数放进带局部记号的 Lean 节变量，导致类型未解，已改用显式参数。最终源码和审计以两份构建为准。

**主线作用。** (221) 的物理空间恒等式已对任意有限截断成立，选取的是真实各阶完整实基，复系数逐层演化。基通过选择取得。论文的同阶矩阵和初始驱动还需从能量张量接到这些坐标。精确分解仍不提供 (176) 的尺寸一致误差或 (215)、(220) 的小量。没有由有限恒等式推出 (227)。

**下一处接合。** 复用 [energyChart、能量位置读取和二升四的符号](../../lean/SlabHeat3D/EnergyPolynomialRealization.lean)，对任意相关偶阶的实际对称系数构造到真实分阶的多项式映射，核对逐腿动量读取、三条位置腿、对称化和阶乘度量。用它识别 (214) 的升阶驱动，保留 (176) 同阶误差、真实 Gram 控制及末层预算。⑥.7 继续开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4166 项构建任务，逐项核对 13 个锁定 Git 依赖，通过 169 个物理命题和 1 个端面温度算例。新增九项核对真实末端配对、完整三块分解、下降和相邻符号、逐腿公式及其投影、曲线端点、三角后继和展开归一化的有限层等式。

按前述路径与 SHA-256 规则，两处 611 项输入逐字相同，摘要为 `f02dc7e56f62a18f0111a63d6fbf2808eb164561fd22e8295d8bea4673b001b9`。607 个包对象逐字相同，摘要为 `b7782d2661aa321e1b79570f0ea113a42c193aed0c0750536885c3aa74238c96`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `7a386ae646117e424a7178c7ff848ee10d59a4b595ce74182f77ea4bb62f757b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 587 个模块的源码和对象未变，聚合入口与审计清单仅追加。前 2020 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 64 项运行 `#print axioms`，输出摘要为 `0dcd8cf8bc61f20064c05bd5fbf9486d5d23c56692709b0ec978506d5096d115`，合并逐项摘要为 `798b8715cc6b9b6f9110f1e974ca32e2f1c7767bdfeec5aca9652a313d797485`。两处重新遍历最终包所列 2084 项声明的传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出用 leanchecker 分两组重放全部 19 个新增模块，核对模块名，两组均退出 0。本轮没有运行托管 CI。

### 任意阶能量张量的真实升阶

- 继续三维原板至⑥.6。上轮已有实质进展，741a469 中有限层恒等式消除了两端和内部升阶。
- 要把 (214) 的相邻驱动接入该恒等式，需在同一 Gibbs 律下验证 $\Pi_{j+2}L O_j K=\epsilon O_{j+2}\mathsf R_j K$，并控制归一系数大小。
- 将能量坐标逐腿展开，按标签替换动量为三条位置，核对对称化、符号及阶乘权。
- 复用真实投影、最高阶与低次修正无关的证明以及位置读取。系数平方和与真实 Gram 的比较仍须另外支付。
- 直接核对有限维恒等式和尺寸一致性。拟合不能验证所有阶的计数与体积因子。
- 代回 (214)、(221)，可直接使用复能量系数三角解，真实相邻驱动及末层精确为相应的 $n\epsilon O_{j+2}\mathsf R_j$ 项。(176) 扣除升阶后的真实平方误差只剩两个正交分量。系数升阶和同点下降主项均有尺寸一致界。

**正确性。** [证明与来源](ENERGY_SLOT_TOWER.md)按全部有序槽实现置换平均、位置逆读取、动量列、真实低次修正和复基坐标。多项式取值不乘阶乘，系数内积乘 $j!/V$。在已有 Hartree 条件 $3\epsilon<\nu^4$ 下，升阶平方常数为 $j^2(j+1)(j+2)/\nu^6$，含 $j=2$ 的 $48/\nu^6$。一般接合只需位置左逆。真实下降的配对误差保留本阶与高两阶 Gram 偏差，精确配对和残差正交式当前以实系数验证。复系数三角系统和升阶界已单独验证。

**主线作用。** 已把能量数组上的升阶映到实际生成元，直接在系数空间演化并接入原时钟，消除了另配真实基演化的需要。给定同阶漂移和首层驱动即可得到完整有限恒等式。论文指定的传播矩阵和输入还需构造。系数界不能替代真实范数界，配对误差不能自行升级为强范数误差。没有闭合 (176)、(215)、(220)、增长阶尾或穿越极限。

**下一处接合。** 证明能量系数可覆盖实际分阶，并在真实 Gram 下把下降配对转成范数估计。接入真实静态累积量与低次投影，攻克 (173) 的尺寸一致上下界和 (175) 的同阶比较。保留具体传播、末层预算及⑥.7 的边界。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4191 项构建任务，逐项核对 13 个锁定 Git 依赖，通过 181 个物理命题和 1 个端面温度算例。新增十二项核对动量槽计数、位置替换符号、真实低次正交、投影升阶、阶乘伴随、复系数界及二升四常数、同点两腿界、两阶度量差、残差分解、基坐标接合与原时钟下的有限恒等式。

按前述路径与 SHA-256 规则，两处 636 项输入逐字相同，摘要为 `9cf57052328d93785d8c075d9d37ae848d546733f7fa1030239262e4bc09be66`。632 个包对象逐字相同，摘要为 `78daa720efbd21792accca88bc628896c03487a5a791736a7e1071ac566d06ed`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `b82caf3ea68e67a494d4b9a06c54527a9370d28b9a53e2fc99fd2c4276271986`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 606 个模块的源码和对象未变，聚合入口与审计清单仅追加。前 2084 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 94 项运行 `#print axioms`，输出摘要为 `4357470ad2da20df58676b27934b0802659c56266317d3b9d65940737961c525`，合并逐项摘要为 `44db051b1a7bce4db844afcb235d4e2c78570d6ba21563a436eae83e8d1abeb9`。两处重新遍历最终包所列 2178 项声明的传递依赖，只见 `propext`、`Classical.choice`、`Quot.sound`。发布检出用 leanchecker 分两组重放全部 25 个新增模块，核对模块名，两组均退出 0。本轮没有运行托管 CI。

### 真实分阶的覆盖和下降强范数

- 继续三维原板至⑥.6。上轮 db3e398 有实质进展，已把真实下降误差写成两个相邻 Gram 偏差的配对。
- (176) 需要真实下降的强范数至多为同点两腿的 $O_j(\epsilon)$ 和全系数的 $O_j(\epsilon^2)$ 之和。已有配对恒等式未证明测试覆盖或尺寸一致的度量比较。
- 从原相坐标和能量逆读取构造全部分阶的对称系数代表，用真实下降差本身测试，追踪两个相邻阶的常数。
- 沿用原 Gibbs 投影、阶乘度量、升阶算子和同点读取，查找可直接证明真实度量比较的静态输入。
- 有限板上的代数覆盖和尺寸一致性分开核实。有限尺寸拟合不能判定是否漏掉正交补或得到一致下界。
- 代回 (176)，下降平方已有显式上界，保留低阶比较、高阶配对和真实同阶误差。纯动量输入的下降平方无条件为零。

**正确性。** [详细推导及源码](SLOT_GRAM_RETURN.md)从相坐标构造整阶对称代表。正密度与连续性排除几乎处处的歧义，逆坐标微分逐腿恢复唯一性。对全部 $j\ge2$，纯动量左数组与任意对称右数组的真实 Gram 等于 $j!/V$ 乘有序系数配对。动量分部在 $j\ge3$ 时把一条动量腿精确降到前一阶，二阶起点直接计算。对 $j\ge4$，纯动量输入与所有升阶测试正交，故原生成元的下降投影严格为零。上述论证直接使用 Gibbs 律。

**主线作用。** 整阶覆盖排除了仅在选定测试子空间上控制误差的缺口。对一般实系数，下降大小只需低阶单侧范数比较和高阶在升阶像上的误差，后者取 $C\epsilon$ 即得到同点两腿与二阶全系数两项。若两阶均有一阶双线性界，还得到真实下降与负阶乘伴随的二阶强误差。已把一般界代回 (176) 左边，保留同阶项。固定板正定没有给出一致下界，不能将一般静态假设记为已证。

**下一处接合。** 在 (173) 中按动量标签分组，把混合配对及其尺寸一致范数归到真实位置块。位置块需接入 [R15 §3](../rounds/ROUND15_SIXTH_WINDOW.md) 的生成式、跨槽估计和低次投影。[R17 (147)](../rounds/ROUND17_RIGHT_SOURCE.md) 明列的三组异阶配对还需扩展到实际所用的固定阶。(174)–(175) 还需一阶项与同阶生成元比较。保留复系数接合、指定传播、增长阶尾和后续极限。⑥.7 累计漂移继续开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4211 项构建任务，核对 13 个锁定 Git 依赖，通过 192 个物理命题和 1 个端面温度算例。新增 11 项检查覆盖最高项、唯一性、正定、动量降阶与配对、纯动量等距与下降消失、一般下降强界、二阶伴随误差和原残差。主检出对新增 20 个模块分两批做了内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 656 项输入逐字相同，摘要为 `7f67389a450c4969c91572577acc78461fcb215f006af449ea422f16cf7176b5`。652 个包对象逐字相同，摘要为 `2cf265f5ab83056ea1820b254a43735779d28343669d75461ce3f2386c68c05b`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `b55b81b377df391c8e0d1a10f340c53bdcb788cd815909f7ce20fc5a2ef28d54`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 631 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2178 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 53 项运行 `#print axioms`，输出摘要为 `3f918a5b0c4a3816694e2e21a6e17d40b03744d0fbbf636ceda1f182a2a2ffc4`，合并逐项摘要为 `89155150d902d516c3ca3822390959ecd7ce291289a35983ac0624a6ecf2c43c`。两处均重新联合审计全部 2231 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### 按动量腿数归约真实 Gram 算子

- 继续原三维板至⑥.6。上轮 870fd79 已实质推进，证明了整阶覆盖、唯一性和动量腿递推。
- R20 (173) 要求真实对称系数配对误差至多为 $C_j\epsilon$ 乘双方阶乘范数，常数须与板尺寸无关，才能用于 (176)。
- 将逐列误差乘回体积、除去阶乘，按动量腿数对平方和精确计数，并处理二阶到线性协方差的起点。
- 利用真实动量分部，尝试让整阶常数只取各纯位置阶的上界。纯位置块本身仍需估计。
- 检验不同动量腿数的交叉、重复标签重数和零腿边界。有限尺寸拟合无法替代全体对称输入上的算子界。
- 代回 (176)，已经消掉独立的混合静态前提。只需原位置律下对所有低次修正的下界和一个试探的上界，同阶生成元误差保留。

**正确性。** [证明及来源](POSITION_GRAM_REDUCTION.md)给出两条双向等价定理。一次至给定最高次同时验收时，(173) 的投影 Gram 界和 (174) 的指定展开各自等价于纯位置试探界，误差常数原样保留。逐列除去阶乘后的真实误差满足动量切片递推，逐腿加权计数消去重复选腿。两腿算子保留全部未选标签，在对称数组上有 $\binom j2$ 个等价读取，Hartree 度量界为 $\binom j2/\nu^4$。纯位置投影只依赖位置，原位置边缘律下低次正交方程有唯一解，达到指定最高项的最小平方误差。实极化涵盖非对角配对。

**主线作用。** 只控制下降时，纯位置零修正目标的 $C\epsilon$ 误差已足够。给定 (174) 的纯位置二阶余量时，另一路径把一阶算子及明确常数代回 (176) 整体平方残差。这里没有证明位置律本身满足预测的一阶系数和余量，没有证明 (173) 的生成式差或 (175) 的同阶比较。未使用一维转移或有限尺寸拟合。

**下一处接合。** 对真实位置律构造能给出尺寸一致代价的试探和下界。从线性二点矩及二阶中心化方差核对 Hartree 消去，再处理高阶所需的跨槽估计与低次投影。保留同阶比较、复系数接合、指定传播和增长阶尾。⑥.7 不变。

[一次位置界草稿](POSITION_GRAM_REDUCTION.md)用绝对值固定后的两点符号和控制三次乘三次，再用真实分部消去一阶项，给出候选常数 $42/[\nu^8(1-3\epsilon/\nu^4)]$。这段新增纸面推导尚未逐步形式化，单独列为下一项核查。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4240 项构建任务，核对 13 个锁定 Git 依赖，通过 206 个物理命题和 1 个端面温度算例。新增 14 项检查覆盖动量重数、交叉消失、四腿的六个无序对、位置代表与最小化、两条等价式、同点算子界和 (176) 的代回。主检出分两批对新增 29 个模块完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 685 项输入逐字相同，摘要为 `96fd2511e5fd4bb878cf86f5fb7f7e2ff92c5c781891edb732d85df0f68f5b26`。681 个包对象逐字相同，摘要为 `a6794e354fb5f1b75e127f31a156457c1e2e4be0c54b17cd41c14adbeaa1a69a`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `452545c633bfa068057cfb97560ec9b3139a0baa1e143a593212c46f43c02b95`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 651 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2231 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 100 项运行 `#print axioms`，输出摘要为 `0723f325643c7b681f5071a82eb7191a437c6cf84634e879a60429cad002f7d1`，合并逐项摘要为 `356f5aab42dda1ca06412924ea38dc2f59966ef8b13d6445872394e4726d3339`。两处均重新联合审计全部 2331 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### 真实一次位置块的二阶消去

- 继续原三维板至⑥.6。上轮 f032d08 已把整阶误差等价归到纯位置试探并给出一次候选推导。
- 本轮处理 (174) 一次输入的实际二点矩。目标是在能量坐标下把误差控制到与板尺寸无关的二阶。
- 按固定绝对值的符号和比较奇次矩，用原势分部、行列和及自洽对角吸收一阶项。
- 复用原边图、单点偶矩、Hartree 根及试探界，核对真实密度、端点、阶乘和体积分母。更高次块仍需另证。
- 直接检验候选常数及吸收分母。固定尺寸数值拟合无法验证全板一致性，本轮以原模型恒等式核查。
- 代回 (174) 和 (176) 后，在覆盖显式一次误差的预算下，位置试探从二次开始。任意总次数中至多一个位置标签的输入已直接得到两条 Gram 界。

**正确性。** [证明与来源](LINEAR_POSITION_GRAM.md)给出实际边势的符号平均、逐项 Green 比较、三次余项和真实分部。对 \(3\epsilon<\nu^4\)，能量坐标一次误差至多 \(24\epsilon^2/[\nu^4(\nu^4-3\epsilon)]\)。分开控制相反符号的贡献将原草稿系数 42 改为 24。原自洽分母保留，额外半区间仅给出简化常数。证明包含自由边、重边、自环和零耦合，未调用全体积换测度。

**主线价值。** 一次位置前提已消去，任意个动量标签不放大此误差。一般二次及更高位置试探、生成式与投影之差、同阶算子、完整下降接合、复系数、增长阶尾与穿越极限仍须继续。当时拟继续的二次候选已撤回，现按 [R21 第二节](GROWING_CUMULANTS.md) 推进。⑥.7 累计漂移仍开放。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4254 项构建任务，核对 13 个锁定 Git 依赖，均通过 218 个物理命题检查与 1 个端面温度算例。新增 12 项检查覆盖符号、原板核、三次项、精确消去、自洽误差、体积归一化和高阶支撑。主检出分两批对新增 14 个模块完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 699 项输入逐字相同，摘要为 `921fd64f608a9b68754190d855e4c4ed3f5f776c3bb731a18314ca9b31f17dae`。695 个包对象逐字相同，摘要为 `06c010d1d0739620fd421363557c54fd5a0232c800201e52395ad98b7a86f75d`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `8ff9eae70734ef4754b4f2e9373dc861e94972470bea665f697e9758ae299a8b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 680 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2331 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 50 项运行 `#print axioms`，输出摘要为 `e6c6d09ff4497e32dffd6052c1dca080b68ac0ed48b867b7ea64c2c1753e5f54`，合并逐项摘要为 `ef5d453467e4de40d9ce2345418ff77254f0f9aedc03f70b7b211427ed94d58b`。两处均重新联合审计全部 2381 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### 二次位置块中的加权二点矩

- 继续三维原板至⑥.6，上一轮 046d886 的一次误差已有尺寸一致二阶界。
- 本轮直接处理 R20 (174) 二次方差中的带权二点矩，目标为每行误差按该行模方求和，避免体积损失。
- 在第三个格点插入平方权，保留分部产生的两个源，再接入二次候选中的真实四点项。
- 调用裸 Green 核、一次界和真实分部。双副本末项、矩阵收缩和位置试探归一化各自需要证据。
- 先检验系数 3、15 和中项的一阶余量。有限尺寸模拟不能代替这几条一致不等式，先用解析证明。
- 用户指出这条逐次路线偏离 R21 第二节。已停下，未将本轮二次草稿接入包或计作主线进度。046d886 保留为历史特例。

### 按原文恢复随次数增长的累积量证明

- 用户要求长期按纸面推导形式化。见 [项目指令](AGENTS.md)。目标仍为原板至⑥.6。
- 本轮按 R21 第二节第 2 步和 R7 (58) 处理任意数量的带标签因子，保留重复格点。
- 用原文矩分拆公式核对分拆数、系数、两组独立替换及逐项误差累积。
- 需要接入插值 Gibbs 子集矩和两组协方差，随后做直径求和、跨槽矩阵和低阶整块逆。
- 核对次数费用能否进入原预算。直接验证有限分拆恒等式，数值特例不能保证随阶一致。
- 代回原式后，①中 R7 (58) 的微分式已在实际路径成立，R21 第二节第 2 步的直径界只需第 1 步的两个真实输入。其余行未变，详见页首总图。

**正确性。** 两组独立只用于替换矩。原板的两组协方差仍须估计。插入点与已有点可重合，闭区间两端只用单侧导数。见[增长阶证明逐步对应](GROWING_CUMULANTS.md)。

**对主线的作用。** 已消去逐阶另证独立消去和插值微分的需要。下一项回到 R7 最大偶矩格点分部和辅助梯度流，以便在 R21 第 1 步给出真实输入。仍须做第 2 步的绝对求和与第 3、4 步的整块估计。未据此取得 R20 (173)–(176) 的统一预算。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4273 项构建任务，核对 13 个锁定 Git 依赖，均通过 226 个物理命题检查与 1 个端面算例。新增检查包括同点双插入确实增加两个标签、实际路径两端、两次微分及条件直径界。主检出分两批完成新增 19 个模块的内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 718 项输入逐字相同，摘要为 `42b108deb05b43882ab21c41cfec17e5bf097dfbb22e2f692fffc0bb05ed7210`。714 个包对象逐字相同，摘要为 `bb6f3b24e8b109aee9e2e054b593e506f7d92d4ec304affde774aebc89849e5d`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `18ac2b4570e8043ce006b12039c3ee2d9b6d5d65fcb690797244e5990bdc8e11`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 694 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2381 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 44 项执行 `#print axioms`，输出摘要为 `10dc4e95c0705f1d7a50e177e9668e7a8254abcae60c92c842e67ed2186d8c00`，合并逐项摘要为 `5afc5bbe2a6ec13e9b7429d1925ee786d52742d1276b24e3be006308817771d4`。两处均重新联合审计全部 2425 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R21 第二节第 1 步的插值矩

- 目标为三维原板至⑥.6。本轮只推进①，承接 7f4e6be 已验证的分拆和插值导数。
- 按 R7 第二节在最大偶矩格点分部，沿整个插值证明与尺寸无关的递推。
- 用单点矩控制 R21 第二节第 1 步的子集乘积，保留随标签数的费用。
- 复用原板分部和键项比较，补齐插值对角项、归一化及动量矩。辅助梯度流协方差仍须单独证明。
- 核对原文对任意阶、重复格点和端点的范围。逐次数值检查不能给出所需一致性。
- 代回第 2 步后，①的直径界已得到显式 $(A r^7)^r$ 费用，保留 R7 梯度协方差不等式和 R4 加权行和两项输入。其余行未变，见页首总图。

**正确性。** [逐步证明与适用范围](GROWING_CUMULANTS.md)列出原式和声明。实数 $p\ge1$ 的可积性与 $C_\nu\sqrt p$ 界同时成立。导数只对命中给定格点的标签求和，两组标签可位于相同格点。单点、乘积和偏导界均无需假设空间协方差衰减。

**对主线的作用。** R21 第 1 步中的矩前提已消去。[static_rank_cluster](../../lean/SlabHeat3D/StaticRankCluster.lean)的两个空间输入仍待证明。下一步按 R7 辅助梯度流推进其导数方程、正比较与平稳协方差积分，并按 R4 证明 (28) 时的 Neumann 展开补齐板图距离行和。尚未取得无条件的直径界、插入点求和或增长阶 Gram 预算。

**本地验证。** 首次聚合构建发现与 ActualFourBound 的名称冲突。新定义改为 `siteMomentCost` 后重新验证。两份 Lean 4.29.0 检出各完成 4289 项构建任务，核对 13 个锁定 Git 依赖，均通过 235 个物理命题检查和 1 个端面算例。新增检查涵盖最大格点递推、实数矩、两次插入、乘积及偏导、保留两项空间输入的直径界。主检出对最终 16 个新增模块分两批完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 734 项输入逐字相同，摘要为 `b405c63f0e5f09685e4c4d9354a65777b04150f4d1250032e5f2a3e126db3d81`。730 个包对象逐字相同，摘要为 `630f054bec4eae0b6edccf10f2e26854c7405307e5aa44810680e850be1a7d45`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `985096971e9da2b1be930a6f1ed7b7f63fb6ce26786c50f99573dd44ba44bdb2`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 713 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2425 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 47 项执行 `#print axioms`，输出摘要为 `4d22a51fda64aa0d126df2b558540a804f7ace636be4378e039faf23103036d9`，合并逐项摘要为 `e7872b418a80166c049c7a299ce9dd65042d4fbf4e90c4fe416bc07bcf5fa9a7`。两处均重新联合审计全部 2472 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R4 证明 (28) 时的加权逆刚度行和

- 目标为三维原板至⑥.6。本轮只推进①，承接 395a18b 的任意阶条件直径界。
- 按 R4 第二节，对非负对角增量证明图距离指数加权行和与板尺寸无关。
- 展开对角与邻接矩阵的 Neumann 级数，逐步保留行和收缩及至多跨一条键的支撑。
- 将实际距离、正指数率和统一常数代回 R21 第二节。R7 辅助梯度流协方差仍须独立证明。
- 核对自由端、周期重边及自环，保留一般钉扎和耦合参数。有限尺寸试算无法保证加权行和一致。
- 代回结果见[增长阶估计](GROWING_CUMULANTS.md)。原有的加权行和前提已经消去，R7 (58) 的新增位置也已绝对求和。只有①变化。

**正确性范围。** [自由板行和](../../lean/SlabHeat3D/SlabWeightedGreen.lean)对非负对角增量成立。这里没有据此认定 R4 (28) 整式完成。[插值估计](../../lean/SlabHeat3D/PinnedVariations.lean)沿自洽路径，对任意原标签数 $m\ge2$、插值微分次数 $p=0,1,2$、总数 $r=m+p$，在 R7 梯度协方差不等式成立的点得到 $\epsilon^p(A' r^{13})^r$。端点按单侧导数处理。

**对主线的作用。** R21 第二节第 2 步的格点费用已与体积脱钩，包含重复位置。下一步按 R7 第二节证明静态辅助流的导数比较、平稳收缩和协方差积分，处理去截断。还须计入分量选择，按 R15 消去纯槽项、按 R17 核对谐端、按 R20 控制整块投影，才能检验 R21 的增长阶预算。Lean 尚未证明穿越极限。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4304 项构建任务，核对 13 个锁定 Git 依赖，均通过 245 个物理命题检查和 1 个端面算例。新增检查覆盖原板最短路、一步质量、有限展开、统一加权行和、格点和及保留梯度协方差前提的插值估计。主检出对 15 个新增模块分两批完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 749 项输入逐字相同，摘要为 `2fc73ca5f9508c74da2f0d5749ffef5f51baf7a75a7da032791316d67263f967`。745 个包对象逐字相同，摘要为 `3bf3ec31688fd5606147bffb63b94f487fc0158e3acfa0728af43ce128bc36cd`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `8aaa8c7e365bacf0dd31a295438c4b09edc4eda0577e6ccfe5534abcbc9573c5`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 729 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2472 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 57 项执行 `#print axioms`，输出摘要为 `6b8e822f50896b87e6af2ae4c17b3eacec2317b2c2d9c726491a0c6a37fed88f`，合并逐项摘要为 `0b61a819f3a94e53e0ba694abecbb74aaa19e09d52df1718113124452a4947c3`。两处均重新联合审计全部 2529 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R7 第二节辅助梯度流的正比较

- 目标为三维原板至⑥.6。上轮 9fb0d7a 已消去自由板加权行和前提，本轮继续①。
- 关口为 R7 证明 (58) 中的梯度协方差界，供 R21 第二节第 1 步使用。
- 按原文证明位置变分与裸热核的逐元比较，并追踪时间积分如何给出裸刚度逆。
- 代入插值势的真实非负对角项。还须构造辅助流，证明平稳性、收缩及协方差积分。
- 保留自由端和所有尺寸。逐元符号、时间积分和去截断均需证明，有限数值试验不能替代。
- 代回原式后，逐元变分、时间核积分以及在平稳前提下的长时混合均无需再假设。本轮只有①变化。

**正确性范围。** [轨道](../../lean/SlabHeat3D/GradientPath.lean)对任意连续全相空间驱动存在且对初值光滑。[逐元比较](../../lean/SlabHeat3D/GradientComparison.lean)和[同噪声收缩](../../lean/SlabHeat3D/GradientCoupling.lean)均无平稳前提。轨道截断已逐路径撤去。若插值律平稳，固定板上的相关趋于均值之积，且有限时间梯度配对的积分有原文所需的上界。详见[R7 (58) 逐步对照](GROWING_CUMULANTS.md)。

**对主线的作用。** [剩余两项前提](../../lean/SlabHeat3D/GradientCovariance.lean)直接用于 R21 第二节任意增长阶，代入检查包含两次插入和端点。下一步在原文全相空间 $\sqrt 2$ 倍布朗驱动下实例化这些轨道，证明 $\mu_h$ 平稳并积分相关函数的导数。须核对生成元、分部、初值微分和噪声平均的交换。该辅助扩散只证明静态估计，不能据此认定③或⑥.1。跨槽分拆、整块逆和穿越极限仍未闭合。

**本地验证。** 草稿中局部记号与参数重名，且将平稳假设写在节变量中时出现 Lean 展开异常。消除歧义并把该假设显式列在两个定理中后，重新检查最终源码。两份 Lean 4.29.0 检出各完成 4323 项构建任务，核对 13 个锁定 Git 依赖，均通过 252 个物理命题检查和 1 个端面算例。新增检查覆盖裸热核积分、真实漂移线性化、轨道与初值光滑性、四块导数、同步收缩、条件混合和代回任意阶插值。主检出对 19 个新增模块分两批完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 768 项输入逐字相同，摘要为 `c4027c63e47d031ee183e3d1608a0c00741ebefbc55c06196968f3bc13b8451d`。764 个包对象逐字相同，摘要为 `f58b686edcbb4cb8584a3f7c4b3f15661e1d49fe799140b21edc523462658aee`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `a11b665bb0e5d2c4d24c10306e747c5e5a4f5d522fc951f83b935e7b5e6c7e68`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 744 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2529 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 71 项执行 `#print axioms`，输出摘要为 `0bbddd4cb244cefb756873ba395352ccf831a2535bf7f4772fe572c7fb20a8c7`，合并逐项摘要为 `bb560a648e02e35975d332256b2b5e0de20f359b88512079a9ddf3901f7b0d2b`。两处均重新联合审计全部 2600 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R7 第二节的全相空间布朗驱动和相关函数

- 目标为三维原板至⑥.6。上轮 6cca97f 已证明辅助流变分比较和条件混合，本轮只推进①。
- 关口为 R7 证明 (58) 所需的平稳性和有限时间相关恒等式。
- 按原文取全相空间独立布朗驱动，核对扩散系数、重启、生成元与插值 Gibbs 分部。
- 对相关函数求导时，必须使用同一插值律和实际轨道的初值微分。取第二个测试为常数时应得到平稳性。
- 辅助流时间先在固定板上处理。数值试算不能验证平稳恒等式和积分换序。
- 代回原式后，平稳性不再单列为假设。原文生成元的漂移项和布朗增量归一化已验证。还须证明拉普拉斯项的弱极限。本轮只有①变化。

**正确性范围。** [重启](../../lean/SlabHeat3D/GradientRestart.lean)对每个确定时刻成立，初值和未来时长在同一满测集上可任取。有限窗的[路径矩](../../lean/SlabHeat3D/GradientPathMoments.lean)和[相关函数连续性](../../lean/SlabHeat3D/GradientCorrelation.lean)均不借用平稳性。[漂移差商的期望极限](../../lean/SlabHeat3D/GradientDriftAverage.lean)作用于真实后续轨道复合测试。[高斯换元](../../lean/SlabHeat3D/GradientGaussianStep.lean)保留所有位置和动量坐标以及因子 $\sqrt{2u}$。这些估计先固定板，不把有限窗支配常数带进空间界。

**对主线的作用。** 见 [R7 (58) 的逐式对照](GROWING_CUMULANTS.md)。给定[高斯平移差商的弱极限](../../lean/SlabHeat3D/GradientHeatLimit.lean)，[对时间积分](../../lean/SlabHeat3D/GradientDerivative.lean)和[取常数测试](../../lean/SlabHeat3D/GradientInvariance.lean)分别给出原先两项前提。代回检查保留 R21 任意标签数、重复位置、两次插入及插值端点。下一步按原文生成元分部，对 $F_t=f\circ Y_t$ 证明该弱极限，核对密度导数、边界和积分换序。尚不能无条件引用 (58)。跨槽分拆及整块矩阵估计仍待完成。辅助扩散的结论不移用于物理稳态。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4342 项构建任务，核对 13 个锁定 Git 依赖，均通过 260 个物理命题检查和 1 个端面算例。新增检查包含重启、路径矩、带权转移、漂移项极限、高斯尺度，以及给定弱极限后的相关恒等式、平稳性和任意阶插值。主检出对 19 个新增模块分两批完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 787 项输入逐字相同，摘要为 `0651120c07c59c3f49cf25baf837e81fb6871e9381cb1db7eced5879d3435355`。783 个包对象逐字相同，摘要为 `a9b7ea9fc4b5ab647affcbc1c8ac1568cb44d55675af0c050021bdc728502c70`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `47773b6076f6bd8521819c7e7e99184304c78402fa5d1725ed62bb50c00275eb`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 763 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2600 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 64 项执行 `#print axioms`，输出摘要为 `bdcced5caea2406f2437fb808ba06a917dbe0a365d730e4f0fc7936861441396`，合并逐项摘要为 `f3f513432c53b96384490e2e91748e2a7a827bdab8b61b3bdeb56638ad8d36f5`。两处均重新联合审计全部 2664 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R7 第二节辅助生成元的拉普拉斯项

- 目标为三维原板至⑥.6。上轮 451d6dc 及远端一致，已消去漂移差商，本轮继续①。
- 原关口为 R7 证明 (58) 时对相关函数求导。须在固定板上证明高斯平移差商趋于 $-D(t)-B(t)$。
- 对实际复合测试与带权插值密度作分部，保留全相空间高斯归一化。
- 此极限直接代回 R21 第二节第 1、2 步。仍须核对积分换序、边界、协方差收缩及增长阶下游。
- 本步常数可依赖固定板和有限时间。数值近似无法验证该极限，按原文在取空间界之前消去这些常数。
- 代回后，R21 第二节第 1、2 步所用的协方差与绝对和已无额外分析假设。第 3 步已验证单个跨槽块的两向求和。本轮只有①变化。

**正确性范围。** [高斯平移的弱极限](../../lean/SlabHeat3D/StaticGradientBound.lean)使用实际复合测试和插值 Gibbs 密度。先固定板，证明分部所需的三个乘积可积，在平移幅度上求导后移走一次微分，再用单位高斯协方差收缩。漂移项精确相消。[半群初值微分](../../lean/SlabHeat3D/StaticSemigroup.lean)和[半轴恒等式](../../lean/SlabHeat3D/StaticCovarianceIdentity.lean)包含积分交换及绝对可积性。这里没有把静态辅助流的平稳性用于③。

**对主线的作用。** [逐式对照](GROWING_CUMULANTS.md)和[物理命题检查](../../lean/PhysicalStatementChecks.lean)保留 R21 所用局部测试范围、任意标签数、重复坐标、两次插入及插值端点。位置和动量选择只改变次数上界的底数。[单个混合块](../../lean/SlabHeat3D/MixedCumulantRows.lean)使用原坐标，允许两侧同时增长。下一步按 R15 第三节形式化 $\mathcal A$ 的有限系数和两槽纯项消去。尚未证明全体分拆之和、能量变换与阶乘归一后的整块估计，也未完成低阶块逆或穿越极限。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4362 项构建任务，核对 13 个锁定 Git 依赖，均通过 269 个物理命题检查和 1 个端面算例。新增检查覆盖高斯极限、平稳性、半群微分、半轴积分、空间衰减、任意阶插值和单个混合块。主检出对 19 个新增模块分两批完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 806 项输入逐字相同，摘要为 `98f8259f5134e25ca11070a46c6e0dc29db43c9dbcceedba39a68fb3db45ea96`。802 个包对象逐字相同，摘要为 `e6ec9a51ea7abb5aea58dd1e4257e7dba9d5a0d29f5f83ad31cb2756830543f4`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `35cad7bb98f15a479e32d7efa508334bcb5531bc55c3a8f9545c57d78f265dc8`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。新增引用的 Mathlib 洛必达法则模块也核对了两处源码、锁定版本中的原文件和两处对象。源码摘要为 `734f490ee98f2ff584c14dd17b34f1af79fdf073a37f333e1c460f7ec32d8667`，对象摘要为 `6446033484876a9e3e6aa370d8017e8348bfe6de8c0824741c0ef24f4375086f`。

原有 782 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2664 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 61 项执行 `#print axioms`，输出摘要为 `ae213fcf829106d79bac47ba3da75b9cfc2c0bc462deeb298f4995778a0394af`，合并逐项摘要为 `de7679459bf16fee52d5b99082250da7a8e9b22149f7da6047e62113537a4df9`。两处均重新联合审计全部 2725 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R15 第三节的两槽生成式

- 目标为三维原板至⑥.6。上轮 0f5c01d 已与远端核对，完成 R21 所用单个混合块的行列和。本轮继续①。
- 原关口为 R21 第二节第 3 步。须证明归一化生成式的两槽系数恰为全跨槽分拆之和。
- 依 R15 第三节按不同出现位置取有限系数，用已有联合累积量消去两个纯槽对数。
- 需要代回真实插值 Gibbs 期望，保留同格点的不同标签。后续还要合并分拆、变换坐标并按阶乘归一。
- 此恒等式对所有有限标签数逐式验证。没有次数或板尺寸截断，也不依赖生成级数的解析收敛。
- 代回后，R21 第 3 步的未微分项已从单块推进到全部分拆及任意两阶之间的原坐标算子界。本轮只有①变化。

**正确性范围。** [R15 的归一化与两槽展开](GROWING_CUMULANTS.md)在真实插值律上成立，逐个出现位置计数，允许重复格点。令两阶之和为 $r$，绝对行列和均至多 $r^r(2A'(4)r^{13})^r$。当两阶均不超过 $J$ 时，[未微分算子](../../lean/SlabHeat3D/RawGramOperator.lean)的范数至多 $\exp(C(J+1)^2)$。常数独立于板尺寸、次数和插值点。

**对主线的作用。** 已消去纯槽并付清未微分项的分拆费用。单块的一、二次变分已知，下一步在乘积中同时处理同块与异块插入。能量坐标、阶乘归一、各阶直和、Taylor 余项和一次低阶块逆仍待完成。R21 的小量范围和增长阶代入保持原样。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4376 项构建任务，核对 13 个锁定 Git 依赖，均通过 275 个物理命题检查和 1 个端面算例。新增检查覆盖归一化、中心化、真实两槽公式、跨槽条件、原坐标绝对行列和与算子界。主检出对 14 个新增模块分两批完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 820 项输入摘要均为 `a3773803550e29fdae22e85dcff87e70fe0bad853ebdad60cf52ad753b55321b`，816 个包对象摘要均为 `ec68c246970098f41536b1aced172d32d35108d8a16c6522cce26722102979c0`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `ed505ed001cd7ed171e2508989f29b211991b60f90387aa1aee4a5fe7f744def`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 801 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2725 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 42 项执行 `#print axioms`，输出摘要为 `a3d6d29589823908694b18997d6e6493f1846cc7fd65ce906cf75c9bfbbc8e6a`，合并逐项摘要为 `08acf3bffe153bd80bce171e09aefd7be8db2f24b187bacc7fd5d67097d3d443`。两处均重新联合审计全部 2767 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R21 第二节第 3 步的两次变分

- 目标仍为原三维确定性板至⑥.6。上轮 0e148e1 已与远端核对，①的未微分项有实质进展。
- 原关口为每对次数的真实 Gram 矩阵沿插值的一、二次微分。须分别抽出耦合的一、二次幂，保持常数独立于尺寸和次数。
- 对 R15 第三节的全跨槽分拆和用乘积法则，代入单块变分的绝对行列和。
- 结果供 R21 的一阶比较与 Taylor 余项使用，还要换到能量坐标、按阶乘归一并合并不同次数。
- 在整个闭插值区间保留同块和异块贡献，不除以可能为零的耦合。这里需要逐式证明。
- 代回后，①中 R21 第 3 步的原坐标估计已覆盖整个分拆和的一、二次导数和真实端 Taylor 余项。其余阶段未变。

**正确性范围。** [逐式对照](GROWING_CUMULANTS.md)保留每个块的重复坐标、二次标记的两种顺序、同块两次插入及两个单侧端点。对所有 $k,l\le J$，第 $p=1,2$ 次导数的绝对行列和至多 $\epsilon^p\exp(C(J+1)^2)$。整行使用共同插值点，Taylor 余项没有额外体积因子。两端已代回原 Gibbs 与自洽谐参考律。含耦合幂的形式包括零耦合，实际除法仅在正耦合时使用。

**对主线的作用。** R20 (173) 所需的一阶偏差和 (174) 所需的二阶余项在原坐标、每对次数上已验证。导数已按负号和全部标记块写成谐端插入和。下一步按原文转到能量坐标、阶乘归一和各阶直和，并计算谐端配对。尚未识别 (174) 的 $-3$，未取得低阶块逆或增长阶穿越极限。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4389 项构建任务，核对 13 个锁定 Git 依赖，均通过 284 个物理命题检查和 1 个端面算例。新增检查覆盖二次标记、两向求和、谐端负号、导数与真实两端的算子界，以及正耦合下除去耦合幂的形式。主检出对 13 个新增模块分两批完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 833 项输入摘要均为 `0d1adc70b59cdfa40f81b81d21b084936d620056bd2d84cf394a2ba0117d70b4`，829 个包对象摘要均为 `6619cb85074e933808bc114064b44f2535f1447d5c0004bf2312038a5d05d765`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `eccd44da77251ba8262d3e04132340ed03dd35a1f8d61ddbcfdd703620d4dd03`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 815 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2767 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 36 项执行 `#print axioms`，输出摘要为 `08862c9453385ec9ce90cfcff6c8a1997a266cdc7ed5d80a9ad5c477197c0858`，合并逐项摘要为 `a85e29ccf0c26deaa97e4c92711eb617e6470e32941b4e5f7e2825b169d1bca6`。两处均重新联合审计全部 2803 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R21 第二节第 3 步的能量坐标变换

- 目标仍为原三维确定性板至⑥.6。上轮 4efedf6 已与远端核对，①的原坐标两次变分和余项有实质进展。
- 原关口是把 R20 (173)–(174) 所用的真实两槽矩阵换到能量坐标，保持任意最高次数的预算。
- 按 R15 的归一化系数和 R21 的张量积变换，核对真实多项式的换基及矩阵作用的两侧方向。
- 需付每条腿的能量根代价和阶乘归一，接回上轮真实端、谐端及插入项。谐端配对和低阶块逆仍待完成。
- 对所有允许的板和次数统一估计，保持耦合幂及原坐标中的重复标签。
- 代回后，①中 R21 第 3 步的原坐标逐块估计已成为能量坐标下从零阶至 $J$ 阶的整块算子界。其余阶段未变。

**正确性范围。** [逐式对照](GROWING_CUMULANTS.md)保留标签重数、两侧换基方向、各自的平方根阶乘及体积归一。真实两槽积分就是所估计的矩阵。正耦合下的三项预算共用只依赖 $\nu,g$ 的常数，复数组也适用。带耦合幂的端点差和余项包括零耦合，除法形式及单独抽出的插入系数界仅在正耦合下使用。

**对主线的作用。** 已支付 R21 第二节第 3 步的换基和直和费用。第 4 步需要在对称张量上证明谐端单位阵，随后才能按原小量条件对所有低阶一次求逆。整块上界本身不提供可逆性。R20 (174) 的 $-3$ 尚待谐端配对和选腿计数，增长阶序列及穿越极限未闭合。

**本地验证。** 两份 Lean 4.29.0 检出各完成 4406 项构建任务，核对 13 个锁定 Git 依赖，均通过 294 个物理命题检查和 1 个端面算例。新增检查覆盖真实系数换基、两侧张量积、阶乘与体积、整块积分、谐端微分和复数组的三项统一界。主检出对 17 个新增模块分两批完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 850 项输入摘要均为 `1d4c247c37b32ca6a83cb2adb9b994e8dc02d80789324489b996fc61d0f2c5b4`，846 个包对象摘要均为 `b650ba4eed9cb16d006bd435249ef7ae3bbccc7bdaa0a8004be0d4b89a6f28b9`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `9eb926fac036f8b19ea915582cf75152c82fbc224d9f3501290f95506f6d5f6f`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 828 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2803 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 52 项执行 `#print axioms`，输出摘要为 `fe3ab2376937b066444c422d01d540f9cabee2bd64d92dc8c1b49ab52a18becf`，合并逐项摘要为 `8f0d6a408b49be4e0f8bd06780f31fcd5c1df0e3a638ccd0175058d795719490`。两处均重新联合审计全部 2855 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R21 第二节第 4 步的谐端与对称空间

- 目标仍为原三维确定性板至⑥.6。上轮 2ad00a4 已与远端核对，①的整块扰动界有实质进展。
- 本轮原关口为 R21 第二节第 4 步开头的谐端单位阵，须在真实能量坐标的对称张量直和上成立。
- 按 R15 两槽生成式及 R20 (173) 的谐端配对，保留重复标签的全部跨槽选择和两侧阶乘。
- 将单位阵与已证扰动界接合，用于同一个低阶主块的可逆性。仍需识别实际投影及 (174) 的插入系数。
- 不在含排列冗余的全部数组上假定单位阵，不把某个固定阶的验证外推到增长阶。
- 代回后，本轮只有①变化。R21 第 4 步已从谐端单位阵推进到一次低阶投影的系数和真实 Gibbs 正交式，②至⑤及⑥.1至⑥.7均未变。

**正确性范围。** [逐式证明](GROWING_CUMULANTS.md)保留了复对称张量、重复标签、两侧阶乘以及原最高次数的小量条件。对任意 $L<j\le J$，用同一个低阶主块逆解出全部系数，平方和范数至多输入的 $2\epsilon e^{D(j+1)^2}$ 倍。残差与每个低阶 Appell 测试的真实积分为零。未对含排列冗余的全数组断言可逆。

**对主线的作用。** 取 $L=j-1$ 已支付 R20 (173) 所用的一次投影系数估计。下一步在原能量坐标核对 Appell 最高项和低阶张成，接回 $O_j$、函数范数及正交 Gram。尚未识别 (174) 的四点插入和 $-3$，未完成 (175)–(176)、增长阶代入和穿越极限。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4419 项任务），13 个锁定 Git 依赖逐项核对，通过 298 个物理命题检查和 1 个端面算例。本轮新增检查直接核对同阶阶乘、复对称直和单位阵、原小量条件下的双侧逆与范数、全部低阶测试的真实积分和唯一系数界。主检出对 13 个新增模块分两批完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 863 项输入摘要均为 `eaa6e2fac2a565dd7b858822c89e1567f9fe8f1766999ba69527f1b0b2d219a1`，859 个包对象摘要均为 `a97c7bd15aabcf745f5a5eb884c47de7748b338c40ba6f297aab1a04ee58dbb1`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `b2401df017ce79ec965e191a17fd4c06c23f504ed570fdc722ccc4d6b1e30878`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 845 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2855 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 42 项执行 `#print axioms`，输出摘要为 `6accc85fbef2f75ac758590e4dcc90e66eb3c615d495ce571645763e4fcb72dc`，合并逐项摘要为 `58a9cfed96a29a2ff446b92cfb54bed2ed5036ebbaf5556b4447bc9a434cea74`。两处均重新联合审计全部 2897 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R20 (173) 的最高项与全部低阶多项式

- 目标仍为原三维确定性板至⑥.6。上轮 3bb5a58 与远端相同，已实质推进①的低阶投影。
- 本轮原关口为 R20 (173) 中用全部低阶多项式定义的正交分阶。
- 按 R15 生成式核对最高项与低阶张成，代入 R21 第二节第 4 步的整块投影。
- 须在真实 Gibbs 律中接回原多项式，保留复系数、两侧阶乘与板体积。正交 Gram 和 (174) 插入仍需估计。
- 统一处理任意次数，区分低阶测试正交、全部低阶正交和范数预算。
- 代回后，①中 R20 (173) 的两式和近单位阵估计已在 R21 的统一范围内成立，(174) 的投影误差也已控制。②至⑤和⑥.1至⑥.7未变。

**正确性范围。** [逐式证明](GROWING_CUMULANTS.md)使用真实 Gibbs 密度、全部低阶复多项式、指定最高项、左槽共轭、原板体积及两侧阶乘。正次数给出逐点唯一解，常数阶直接核对。对同一最高次数和原小量条件，三项估计共用仅依赖模型参数的指数常数。未假设无限多项式稠密。

**对主线的作用。** R21 第二节第 4 步已接回 (173) 原式。真实正交 Gram 减去单位阵及第 3 步谐端一阶插入后，余项已在二阶预算内。还须按 (174) 化简这一插入和，证明四点系数与选腿因子给出 $-3$。动量反演、镜像相容性及 (175)–(176) 的生成元分部尚待接合。最高次数可变，尚未完成代入规定增长序列后的穿越极限。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4433 项任务），逐一核对 13 个锁定 Git 依赖，通过 303 个物理命题检查和 1 个端面算例。新增检查覆盖原相空间的全部低阶张成、常数阶、指定最高项与复正交唯一性、体积归一误差及同一线性算子的内积和两项误差。首次检查有三个声明报占位警告，已把小量条件直接写进各自参数，两处重跑均无输出且退出码为零。主检出对 14 个新增模块完成两批内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 877 项输入摘要均为 `5a9bbc622db526976c1f786a461c746c145df3e82dc7a5845a61778aac187213`，873 个包对象摘要均为 `77271c7740226f39cfb3edfc98a9d83181bb7f164be6d7cebe2b0067eec8e654`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `316ce1dfd2b5bb27b0b4f11593ec4ef1d85cbd4eaddb7c05ede1fcf706fac468`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 858 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2897 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 42 项执行 `#print axioms`，输出摘要为 `ca965741e8b60c17e42a1b0d8a3f73cefde95361ed76c0996bb0c61377bb0a07`，合并逐项摘要为 `fc6990f70959675770246c39e703fc4a5c6eb7ff87959202bde166dceecade2c`。两处均重新联合审计全部 2939 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R20 (174) 的谐端单次插入

- 目标仍为原三维确定性板至⑥.6。上轮 3c6795a 与远端相同，已实质推进①的 (173) 和二阶投影误差。
- 本轮原关口为 R20 (174) 的一阶算子，须按 R17 (147) 识别一次四次插入所留下的连通块。
- 用谐端配对和 R15 生成式消去非连通项，核对自洽方差、四点系数及其余阶消失。
- 将结果代回真实谐端插入和。仍须核对两槽等阶时的选腿、归一与能量坐标。
- 保留任意标签数和重复坐标，不按最高次数逐次验证。
- 代回后，本轮只有①变化。R20 (174) 的指定系数与真实正交 Gram 余项已验证。②至⑤及⑥.1至⑥.7均未变。

**正确性范围。** [逐式核对](GROWING_CUMULANTS.md)从原自洽方差和 R7 (58) 的一次微分得到四点块系数 $-6$。删除该块后用补集的谐端 Gram 强制两槽各取两腿。保留重复坐标的重数，合并两侧阶乘后得到 $-3$。同点位置行的张量积限制给出两腿算子界。带耦合的完整余项包括零耦合，单独消去耦合的系数等式只用于正耦合。

**对主线的作用。** R21 第二节第 4 步中的 (173)–(174) 已对任意最高次数和原小量范围完成验证。下一步按 R20 第二节将真实分部式代入正交分阶，核对逐腿梯度、低阶投影和反演相容性，推进 (175)–(176)。尚未由此得到增长阶的动力学尾界或穿越极限。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4450 项任务），逐一核对 13 个锁定 Git 依赖，通过 311 个物理命题检查和 1 个端面算例。新增检查覆盖原位置的解码行、任意非空连通块的一次插入、选腿因子、其余位置不变、两腿矩阵及范数、正耦合系数和含零耦合的 (174) 原式。主检出对 17 个新增模块完成两批内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 894 项输入摘要均为 `69915cf2b598ba4e023f362ed5ee92b028e290ff4e1f360b6b765a33c036ae88`，890 个包对象摘要均为 `bb6b7dc880328395a0d0d5e623e15450a1ac9e9d69f78df94dd1d5383ffba876`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `315c803f6f7a861250e27a22f28fd6fba88baad29d094a1f5e9448f8bb4b27fe`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 872 个模块源码和对象未变，聚合入口与审计清单仅追加。前 2939 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 61 项执行 `#print axioms`，输出摘要为 `9d6043bd785d578b74c170e396513142fe5b8cc36b69288dccfb10d2a629dfef`，合并逐项摘要为 `1605bd4d1b775c83942f9db04e959f6cb83709ab049943e68f84d048cfab4204`。两处均重新联合审计全部 3000 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R20 (175) 前的真实生成元分部与能量梯度

- 目标仍为原三维确定性板至⑥.6。上轮 ce37d84 与远端相同，已实质推进①的 (174)。
- 本轮原关口为 R20 第二节 (175) 前的真实生成元分部及逐腿梯度。
- 核对实际力、混合导数抵消、两端阻尼及能量换基方向，接合原正交多项式。
- 代回 (175) 时还需控制梯度的低阶投影及其交叉项，再使用 (174)。
- 保留原 Gibbs 律与原生成元、左右槽及任意次数，不用谐参考律替代真实分部。
- 代回后只有①变化。R20 (175) 前的真实正交梯度配对已分成低一阶的主配对和两项低阶余量的配对。②至⑤和⑥.1至⑥.7均未变。

**正确性范围。** [逐式核对](GROWING_CUMULANTS.md)保留真实四次力与两个端面，左槽共轭，右槽作用 $C^T$。任意 $1\le j\le J$ 的梯度差有原体积归一的平方和界，常数块求导为零。$j\ge2$ 时再投影一次，两个混合配对在乘矩阵前均消去。两侧低阶余量各有一个 $\epsilon$，保留 $\epsilon=0$。

**对主线的作用。** 现在可把 (174) 直接用于微分腿以外的 $j-1$ 腿。下一步对 $C_{ri}$ 加权的整块和控制算子余项，核对两条指定腿都排除微分腿，证明 (175) 第一行。第二行的左乘逆矩阵、反演和镜像、(176) 与增长阶动力学仍待接合。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4461 项任务），核对全部 13 个锁定 Git 依赖，通过 317 个物理命题检查和 1 个端面算例。新增检查直接读取原生成元、矩阵下标、解码方向、分阶平方和、原体积归一和消去交叉项后的等式。主检出对新增 11 个模块完成两批内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 905 项输入摘要均为 `7a81deb8b0f7c2b0ca99898fe729ba83aed3de094612c1e0b4d7a5e43f4f4ab8`，901 个包对象摘要均为 `bad9007d3c57113b98bf2b894b6affc1b33f833c0d6bc2efb6422ec61ffebd16`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `74e5b55e5fdcf14d31052f5fd333fd1550bd572b8e34cfacd84e7c64c69015d8`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 889 个模块源码和对象未变，聚合入口与审计清单仅追加。前 3000 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 26 项执行 `#print axioms`，输出摘要为 `42d9a210b6c188ebe74b4a672b4bc3217cc70ce322f1607f985c7bf2a768cdd5`，合并逐项摘要为 `46774ceff1b555b236fcd711c5f37b473ee91e935b2330e706b5ddfe8a1bfa2e`。两处均重新联合审计全部 3026 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R20 (175) 第一行的整块漂移配对

- 目标仍为原三维板至⑥.6。上轮 0b55084 已验证正交梯度分解，属于实质推进，已核对远端。
- 本轮原关口为①的 R20 (175) 第一行。须在原最高阶小量范围内得到相对于两侧张量范数的二阶算子误差。
- 将梯度内积乘回完整 $C_{ri}$，控制双低阶余项，对未微分的腿代入 (174)。
- 使用真实分部、正交分解、两侧向量界和能量矩阵界。还要核对选腿、阶乘与系数映射。
- 按 R21 第二节统一处理次数，避免对坐标作逐项绝对值估计而引入体积因子。
- 代回后只有①变化。R20 (175) 第一行已在原增长阶范围通过 Lean。②至⑤和⑥.1至⑥.7均未变。

**正确性范围。** [逐式核对](GROWING_CUMULANTS.md)给出同一组 $O_j,M_j,\mathsf L_{jj}$。真实生成元在第 $j$ 阶的投影由所有同阶测试唯一确定，两个积分均可积。微分腿在全部 $j$ 个标签上求和，两腿插入只取余下标签。保留复系数、原阶乘和体积归一，算子余项对 $1\le j\le J$ 一致，包含零耦合。

**对主线的作用。** (175) 第一行的左侧仍带 $M_j$。下一步用同一个 (174) 和 (173) 的逆界，左乘 $M_j^{-1}$，消去未选腿上的一阶项并控制乘积误差，得到第二行。随后还需核对位置读取的符号、反演与镜像、升降阶和 (176)。尚未完成增长阶动力学或①的穿越极限。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4479 项任务），核对全部 13 个锁定 Git 依赖，通过 323 个物理命题检查和 1 个端面算例。新增检查直接核对漂移与转置、排除微分腿的求和、双槽估计、真实投影的唯一性、阶乘和系数范数界。主检出对新增 18 个模块完成两批内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 923 项输入摘要均为 `d186a25e9d3b40051672c3f36c6f08ea5e8575b83835d495df10abda0759facc`，919 个包对象摘要均为 `f35d522e1b61145b1c0a4a9e347f4e99b12b51cfdc9ecf4fc6e4868b00adc92f`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `27279d3429dde50076795112e96e4255bef2a856b075e74b025e043fc3ba9241`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 900 个模块源码和对象未变，聚合入口与审计清单仅追加。前 3026 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 46 项执行 `#print axioms`，输出摘要为 `1e0772c80ac6753ce7f8057a56262f9370e7c439655a4570b3e38b4920839c8d`，合并逐项摘要为 `2ace3c5ec02b7ce4fd30fda972d62f9885a4cf124090abb57f894a4e54913597`。两处均重新联合审计全部 3072 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R20 (175) 第二行的真实对角系数

- 目标仍为原三维板至⑥.6。上轮 6aa34d9 与远端相同，实质推进①的 (175) 第一行。
- 本轮原关口为同式第二行。需要左乘同一真实 Gram 的逆，余项至多为原最高次数预算乘耦合平方。
- 将 (174) 用于谐系数生成元的输出，核对未选腿消去、已选腿正号及逆作用在误差上的代价。
- 使用真实对角投影、完整矩阵界和两腿算子界，再接原位置与动量读取的符号。
- 保留复对称系数、原归一和统一次数，不用固定阶特例。
- 代回原式后，①中 (175) 两行齐备，(176) 已覆盖对角项。其余各行未变。

**正确性。** 在原小量范围内，对每个正阶至最高次数同时成立。对同一个真实正交投影，左乘 Gram 逆后未选腿消去。已选腿的正系数与读取时的负号分别验证。零时刻两腿量保留同一格点和全部剩余腿的归一平方和，真实范数换算保留阶乘。详见[逐式推导](GROWING_CUMULANTS.md)。

**对主线的作用。** (176) 左边在第 $j$ 阶的误差现在由原右边控制。下一步依 R20 第二节把反演和奇偶性接回同一正交分解，识别精确升阶并由真实伴随控制下降项。完整 (176)、增长阶动力学尾与穿越极限仍开放。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4495 项任务），核对全部 13 个锁定 Git 依赖，通过 329 个物理命题检查和 1 个端面算例。新增检查覆盖同一 Gram 逆、(175) 两行、读取方向与混合项符号、零时刻最大值的求和次序和真实对角投影的 Gibbs 范数界。主检出对新增 16 个模块分两批完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 939 项输入摘要均为 `b851e3091789a97a924f105323f92cde4fe030ad6d0e430c7aeae1288448135d`，935 个包对象摘要均为 `47ef7b976d93232ab3c92c2032cf13af8311d13139c3474b09f0c7ff72bb1375`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `c072199898c9afc88f2335bb4c49acdf781cac9994768858f5ca3fe88c3df73b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 918 个模块源码和对象未变，聚合入口与审计清单仅追加。前 3072 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 50 项执行 `#print axioms`，输出摘要为 `253df64571219eb3ccab340558255f18a721b51dec6b3bf0e9e2d99e68883fea`，合并逐项摘要为 `3b6402f76a17d5b008f690486f027908977928558811cef87a7b824f643c9f16`。两处均重新联合审计全部 3122 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R20 第二节的真实反演与三个正交阶

- 目标仍为原三维板至⑥.6。上轮 0da7cac 与远端一致，推进①的 (175) 第二行与 (176) 对角项。
- 本轮在①中处理 (176) 所用的真实反演和正交分解。
- 核对现有生成元分部、奇偶性、分阶坐标与 R20 原文，直接代入真实 Gibbs 配对。
- 下降项依赖两侧反演和升阶伴随，必须保留阶乘、度量与原归一。
- 限于原证明的任意阶恒等式及其接合，后续仍须在 R21 的统一预算内控制误差。
- 代回原式后，①中 R20 (176) 已从对角项推进到完整不等式。②至⑤及⑥各项未变。

**正确性。** [逐式对照](GROWING_CUMULANTS.md)记录了 R20 第二节与 R21 第二节第 4 步的接合。对原正长度板，在原参数及最高次数小量范围内，所有正阶输入均得到完整真实 Gibbs 范数界。真实下降系数保留两个 Gram 因子、两侧动量反演和阶乘比。最低两阶的下降项为零。即使输入在最高阶，也只用有限正交投影构造上阶函数，无需在更高两阶添加小量假设。未发现该步纸面缺口。

**对主线的作用。** 单次生成元误差现在只需原式右边的零时刻读取和完整系数范数。仍须核对 R20 第一节的空间镜像。下一段按 (177) 和 (183) 追踪额外时间，分别处理标记腿碰到新腿和两腿都来自旧层的情形，保留剩余时间及逐层常数。实际选层、真实末端、增长阶尾和穿越极限尚未验证。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4519 项任务），核对全部 13 个锁定 Git 依赖，通过 335 个物理命题检查和 1 个端面算例。新增检查展开两侧反演、整体奇偶性、精确下降配对、阶乘、三个正交阶、最低阶边界及 (176) 的真实平方积分和体积归一。主检出对新增 24 个模块分三批完成内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 963 项输入摘要均为 `1c8ae71ee2bd5fcbd22aa730fb8e77c610149b7f71a03f98fc5246676116916b`，959 个包对象摘要均为 `e97e84d8fc189574cc1eb603ce2fe1ceab5120a7c897e55ad4e60fb9de4db014`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `109757c96b1ffe38681bd4d3fa06d01ce9aced89ef955acdccdff70129bbc9e5`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 934 个模块源码和对象未变，聚合入口与审计清单仅追加。前 3122 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 74 项执行 `#print axioms`，输出摘要为 `22d86f73aa807f0106750ee2e14c9bbe58119818c8a27e0051eede9db9c4b100`，合并逐项摘要为 `781b90aa7884d100046347b453dae2764f7793c88f6db923cb2da624c45b088c`。两处均重新联合审计全部 3196 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R20 (177) 与 R21 (183) 的带时间读取

- 原目标仍为三维板至⑥.6。上轮 344c9b6 与远端一致，推进①至完整 (176)。
- 本轮原关口为 (177) 两条标记腿来自旧层时的读取及其在 (183) 中的时间费用。
- 按原文核对真实能量传播、两腿读取次序、升阶标签和时间平方估计。
- 须在原体积归一及剩余时间预算内继承上一层的读取界，三条新腿留给 (167)。
- 只推进这条原证明所需的接合，保留旧腿、新腿与对称平均的区别。
- 代回原式后，①中两个旧标记的单项已得到 $L\sqrt R\,H$。其余各行未变。

**正确性。** [逐式对照](GROWING_CUMULANTS.md)给出 R19 (167) 在这里需要的平稳路径三腿投影。初态 Gram 被平稳 Gram 控制，逐元立方保序，双时间积分允许各格点独立的平方可积系数。将 (26) 和行列平方和接入 Schur 估计，再代回 [R20 (177)](../rounds/ROUND20_TRUE_ENDPOINT.md#L69-L98) 的同点读取。升阶点和读取点均留在平方和，沿用整板体积归一。对剩余时间内的上一层上界 $H$，[最终单项](../../lean/SlabHeat3D/UniformInheritedRead.lean)允许任意次数、对应置换和模至多一的复时间权。原板参数、长宽限制和穿越窗范围均保留。常数先于尺寸和次数选取。

**对主线的作用。** [R21 (183)](../rounds/ROUND21_MACRO_DENSITY.md#L50-L65) 的旧腿项现可继承上一层实际界。完整 (177)、(183) 仍缺标记分类、新腿项、首层、全张量范数、升阶平均与逐层预算。下一步按原文处理碰到新腿时的两时协方差，位置读数用 (26)，动量读数按 [R10 (83)](../rounds/ROUND10_LONG_STATIC.md#L28) 核对，再用未标记新腿的行堆叠估计。⑥.7 累计漂移仍为纸面开放问题。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4548 项任务），核对全部 13 个锁定 Git 依赖，通过 340 个物理命题检查和 1 个端面算例。新增检查覆盖零时读取、传播与置换、三腿投影、带真实生成元指数的平方界和常数量词。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 992 项输入摘要均为 `08e7e6045782a00580b24b6f0fe9d614580b450f46ca994d771c3b083d301805`，988 个包对象摘要均为 `4edebcdd019e4ff8e35cc8fa958dac765988110785554531fef1f0e2f034022d`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `55e66bce7f3bad0db6b62e071f7b8c7c7c35e762a029362662416d81c81782d7`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 958 个模块源码和对象未变，聚合入口与审计清单仅追加。前 3196 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 91 项执行 `#print axioms`，输出摘要为 `4f296f12d679308e69a12fdf95b72b42eed5d311c63d499a5862bcfa4a9691da`，合并逐项摘要为 `dba14224009d399da833ce1862049e133cc1f736f4ce14765a641d5ea1382249`。两处均重新联合审计全部 3287 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

首次聚合发现复系数切片与既有实切片同名，已将复版本改为 `complexMomentumSlice`。改名重建期间两批重放因旧对象失效而失败。最终构建完成后，主检出对本轮全部 29 个新模块重新执行内核重放，逐项核对名单并通过。

### R20 (177)、R21 (183) 的新腿读取与 R10 (83)

- 原目标为三维板至⑥.6。上轮 c88cb8d 已同步，①的两条旧腿单项有了时间平方界。
- 本轮关口为标记碰到新腿时，在原穿越窗上统一取得可积的两时协方差界。
- 按 (26) 和 R10 (83) 的十三个后向节点做插值微分，接回真实能量坐标的读取。
- 需要尺寸和小耦合一致的十三阶导数界，保留原时间范围、体积及未读腿。
- 只处理该分支所需的原纸面步骤，不优化插值常数。
- 代回原式后，①从两条旧腿的单项推进到 (177)、(183) 的任意层系数估计，并将同一个 $Y_l$ 代入 (176)。二次输入的 $|K|_V$ 仍在右端。②至⑤和⑥.1至⑥.7均未变。

**正确性。** [逐式对照](GROWING_CUMULANTS.md)说明 [R10 (83)](../rounds/ROUND10_LONG_STATIC.md#L28) 在此处用到的动量列如何给出 $(1+t+h)^{-14/13}$。结合 (26)，[新腿读取](../../lean/SlabHeat3D/FreshTimeCost.lean)可按时间绝对积分。两条旧腿则沿用 (167) 的平方估计。[原升阶的两次对称平均](../../lean/SlabHeat3D/RaiseAverage.lean)保留原符号和重数。[R20 (177)](../../lean/SlabHeat3D/MinimumWindows.lean)取实际最短窗，并保留读数所需的全部额外时长。[R21 (183)](../../lean/SlabHeat3D/MacroLayerEstimate.lean)允许首段平方可积，后续用原三角权和相位。两式都保留整板归一化，逐层取 $C_l=\exp(c(l+1)^6)$。在原增长阶小量条件下，[(176) 的真实误差](../../lean/SlabHeat3D/LayerGradeError.lean)同时控制读取项和多一因子 $\epsilon$ 的全范数项。

**对主线的作用。** 层数可以随尺寸增长。仍需将 [R13 (110)–(111)](../rounds/ROUND13_WEAK_TRANSPORT.md#L17-L28) 的两族具体测试与二次系数、谐 Wick 四次输入对应起来，验证其统一矩阵界。下一步按 [R20 (178)](../rounds/ROUND20_TRUE_ENDPOINT.md#L100-L119) 对三角权分部，接入真实源配对。初端用正交性，末端须保留相位直到频率积分后抵消。此后才可按 [R21 (184)](../rounds/ROUND21_MACRO_DENSITY.md#L66-L81) 累加，检验选层和尾项。①的空间镜像与穿越极限仍待接合。⑥.7 累计漂移仍为纸面开放问题。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4588 项任务），核对全部 13 个锁定 Git 依赖，通过 347 个物理命题检查和 1 个端面算例。主检出分五组对本轮新增的 40 个模块执行内核重放，名单和结果均核对通过。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1032 项输入摘要均为 `a8f9298f13c1ab040d6410492698c0de09f7ac27b3cc3e09e139b3f566745652`，1028 个包对象摘要均为 `d34ecdd7f75cd170f4e8a269c3e76ecda1f19893ef2c66e733f7c06f7b6dd994`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `310795c875689c7513f4c86e4dd29d62dedbabd734515ec5f4ff6b8bafb94732`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 987 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 3287 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 136 项执行 `#print axioms`，输出摘要为 `fb9b685d135f6c8c5dc18196b94f5d91eaa4a351aafd6bf8c0a9424c50cb57d8`，合并逐项摘要为 `0ba1ffadf947ef1986661cbf8fe72c3d7be3c1a5dbcaf68a2249ba6dfa622962`。两处均重新联合审计全部 3423 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R20 (178) 的三角积分与真实源

- 目标仍为原板至⑥.6。上轮 7ca4a3c 已同步，①的任意层系数界与真实误差已有机器证明。
- 本轮关口是 (178) 对同一层的三角权分部，以及真实源配对。
- 按原文保留复相位、平均项、真实升阶和两个端点的符号。
- 调用 (176)、(183) 及原板的生成元分部，核对归一化和时间反演。
- 末端在频率积分之前不取绝对值。只沿原文及其实际引用推进。
- 代回后，①得到 (178) 的逐层带号恒等式，初端为零，末端在原文的核支撑和输入时间表示下积分为零。由此得到带显式输入费用的 (184)。②至⑤和⑥.1至⑥.7均未变。

**正确性。** [逐式对照](GROWING_CUMULANTS.md)列出 [R20 (178)](../rounds/ROUND20_TRUE_ENDPOINT.md#L100-L119) 到 [R21 (184)](../rounds/ROUND21_MACRO_DENSITY.md#L66-L81) 的依赖。真实源采用整板体积、动量反演和双线性配对。初端消去使用二次源与真实正交阶的正交性。末端消去对完整投影、非等长窗和任意层数证明，先验证绝对可积并保留相位。最终估计按各层支付阶乘和 Gram 费用，最高次数 $2k+4$ 用于检查小量条件。

**对主线的作用。** [宏观求和估计](../../lean/SlabHeat3D/MacroDensitySum.lean)已经消除真实源、端点抵消推导、六次 Appell 校正和有限求和本身的证明义务。对原物理对象仍需核对 R13 (111) 的两组输入与 R15 (130) 的系数识别、可积性、统一矩阵界及两种时钟核的构造、支撑和一致绝对积分。目前不能把 (184) 对两族测试的应用或 (182) 记为完成。下一步按 R21 第四节选取非等长窗和增长层数，代入已验证的同一个求和式，控制 (185) 的最后真实余项及前层和。⑥.7 保持纸面开放。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4611 项任务），核对全部 13 个锁定 Git 依赖，通过 356 个物理命题检查和 1 个端面算例。新检查覆盖真实源定义、相位和体积因子、三角分部、初端、真实误差、半轴输入的末端消去、求和下标与六次起点。主检出分五组对新增的 23 个模块执行内核重放，名单和结果均核对通过。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1055 项输入摘要均为 `c62124ba93a66d5b00bc02933ece6d015eaa307852da63ea98dbb7eef0960e19`，1051 个包对象摘要均为 `7c8f0255449477b3f00b0b39f3db349ae57a58fbbc131245635b53de82ce216c`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `5fc9e7ecc43d46001acbb92c6a4abdcd37e7c6a06a1ce48334922537fb47d2ac`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1027 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 3423 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 89 项执行 `#print axioms`，输出摘要为 `31ae71481bd0a4043d0dd2c55ad03ad4a8e294345fcbb8075fd0312da03831e9`，合并逐项摘要为 `87df4ac1ffa799ba465ec4d56742c46eebf365523a16fdfb7b09108b5087c8e7`。两处均重新联合审计全部 3512 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R21 第四节的实际选层与增长阶尾

- 原目标为三维确定性板至⑥.6。上轮 430acb6 推进了①，已将真实源、端点及逐层和接入 (184)。
- 本轮关口是用原选层同时满足最高阶小量条件、控制逐层和，并使 (185) 的末项相对 $D/\sqrt n$ 趋零。
- 按原文取 $\rho=7/5$、非等长窗和第一次达到对数阈值的层数。
- 直接代入已验证的 macro_density_sum，保留原物理测试及两种时钟核的未付条件。
- 保留各层自己的常数。只处理原式所需的求和和极限。
- 代回后，(184) 中的时间安排、最高阶预算、末项消失和前层求和均已证明。只改变①。现在在具体列出的输入条件下得到 (182) 和 (186)。

**正确性。** 见[原式逐步对照](GROWING_CUMULANTS.md)和 [R21 第四节](../rounds/ROUND21_MACRO_DENSITY.md#L82-L108)。取首次达到对数阈值的层数，证明 $k=O(\log\log n)$，代回第二节的 $J=2k+4$。末项相对于 $D/\sqrt n$ 的系数趋零。前层各用自己的费用，得到与截断层数无关的可求和上界。(186) 保留真实六阶修正、平均与生成元误差。末端项经共同频率积分消去，先对尺寸取上极限，再令保留层数趋于无穷。

**对主线的作用。** [加权估计](../../lean/SlabHeat3D/MacroWeightEstimate.lean)与[带号截断](../../lean/SlabHeat3D/SignedTailLimit.lean)已消去增长阶本身的证明义务。仍需给出 R13 (111) 与 R15 (130) 的实际输入对应、空间镜像、矩阵界和两种时钟核。下一步接上 (181) 的时间密度，按 R20 (179) 处理短段，按 R21 第五节处理长段，得到 (187)–(189)。这些尚未验证。①还缺四声子识别、端面传播、谐基准和逐时穿越极限。②至⑥各行未变，⑥.7 纸面开放。

**本地验证。** 首次聚合发现截断等式与旧时间窗引理重名。保留旧声明，将新声明改为 retained_read_identity 后重建。两份 Lean 4.29.0 检出均完成整包构建（4627 项任务），核对 13 个锁定 Git 依赖，通过 366 个物理命题检查和 1 个端面算例。新检查覆盖首次达到阈值、窗长、最高阶、末项、可求和性、加权积分、保留项及两重极限。主检出分四组内核重放全部 16 个新增模块，改名涉及的组按最终版本核验。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1071 项输入摘要均为 `f9fdbbae59646980b30d6f9543c889e9ba997917d81d59e71b2ffefbc2963c9b`，1067 个包对象摘要均为 `9cf2640959655c031d2fdde2140ab0de257d7fcf5782a81edb4658866c9e427f`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `9bdcd77106d18d9e7b39509a79a10b0c3f3260c41ce961ec4f6875dc7975314d`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1050 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 3512 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 82 项执行 `#print axioms`，输出摘要为 `66402c067582bdf0b83bb104d3ad40fb72567fec3410823ce9c970e34951aa95`，合并逐项摘要为 `7a14d0cf381dfba4165e1f16713377e3a8c28a452ab0cb07979fd31875781d9c`。两处均重新联合审计全部 3594 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R21 (181) 的时间密度与第五节

- 目标仍为原三维板至⑥.6。上轮 29e6566 已将增长阶代回 (184) 并验证带号尾极限，属于实质推进。
- 本轮关口是①中 (181) 的第二个等号和第五节的短段、长段估计。先共同积分，再对时间密度取绝对值。
- 从已有能量坐标的实际六次 Appell 和完整真实源构造时间密度，按原文处理可积性、短段相位和长段对偶。
- 使用 (182) 的尺寸一致常数。两类物理测试输入的识别、矩阵与时钟核条件仍需单独验证。
- 只沿 R21 第五节及其所引 R20 (179) 推进，保持原时长、次数和归一化。
- 代回后，(181) 的时间等式、短段趋零、(187)–(189)、弱极限的平方可积表示和固定有限合并均已在列出的输入条件下验证。只有①变化。

**正确性。** [逐式对照](GROWING_CUMULANTS.md)列出 (181) 的真实配对、绝对可积性和时间权。短段用 [R20 (179)](../rounds/ROUND20_TRUE_ENDPOINT.md#L100-L133) 的固定次数估计，取 $U=n^{9/10}$ 时可用 $k=20$，真实源仍积分到 $Bn$。消相位和长段对偶都作用于已完成共同频率积分的密度。长段使用第四节增长阶得到的 (182)。缩放保留因子 $n$。对每个固定有限组合，常数允许依赖测试数。弱极限以全部连续测试表示。

**对主线的作用。** [R21 第五节](../rounds/ROUND21_MACRO_DENSITY.md#L110-L131)已排除满足输入条件的六次读数在次线性时间集上的集中。该结论允许宏观带号积分非零。下一步回到 [R13 (111)](../rounds/ROUND13_WEAK_TRANSPORT.md#L24-L37) 与 [R15 (130)](../rounds/ROUND15_SIXTH_WINDOW.md#L18-L27)，把两类原输入、两次升阶和四个带标签选择接入 DensityInput 及 densitySlice，核对归一化、矩阵界和空间镜像。还缺 R11 (88) 与 R13 时钟核的实际构造及一致界。须由 (119)、(128)、(154) 接到 (190)，继续证明带号穿越极限。②至⑥各行未变，⑥.7 纸面开放。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4655 项任务），核对 13 个锁定 Git 依赖，通过 377 个物理命题检查和 1 个端面算例。新检查覆盖 (181) 的相位与真实配对、短段时长、消相位、长段衰减、(187)–(189)、次线性集合、固定有限合并及弱极限表示。主检出分五组内核重放全部 23 个新增模块。弱星紧性所用的五个新增 mathlib 模块已逐个核对锁定源码和两处对象。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1094 项输入摘要均为 `d951cbbe8495771a45254dee9a662474f879aff20023267d772a999d9bb56819`，1090 个包对象摘要均为 `bba787f0050bc196d5b2e2fe0af2a0b9e854dab6048d88ffd6b3de3a6d152dff`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `e7dac7491e127380314f43145b54f1a17c3ed8c5f15f2e12b9269ae80117eea3`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1066 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 3594 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 77 项执行 `#print axioms`，输出摘要为 `4802974d084e41f1d5496ac439b2a3530944741cd0e192dfdf6ca08a4b6bbfac`，合并逐项摘要为 `fc3c40a381bbb2bf815dbbfcfd980e8fab55e0cc52678d4a43f57af74fbcd7ac`。两处均重新联合审计全部 3671 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R13 (111) 与 R15 (130) 的具体系数

- 目标仍为原三维板至⑥.6。上轮 ff63824 已把 (181) 接到 (187)–(189)，属于实质推进。
- 本轮关口是①中两族输入到真实六次读数的系数对应，保留端面半轴、一般测试的 $1/n$、两次力的符号及标签。
- 核对 R12、R13、R14、R15 的原定义和既有谐能量传播，直接代入上轮的频率和时间读数。
- 要区分实际系数、统一矩阵界与时钟核。只在已证明的范围内实例化 DensityInput。
- 仅推进原式的输入依赖。未核对的谐 Wick、空间镜像和中窗接合继续列出。
- 代回后，①的 (181) 已能直接使用 (111) 的积分矩阵和 (130) 的四个标签，短段及 (187) 对列明的板、时钟、初始矩阵一致。②至⑥均未变。

**正确性。** [逐式核对](GROWING_CUMULANTS.md)区分 R6 (44) 的耗散因子和二次 Wick 的二分之一。端面初值恰为原源 $\sigma$，积分到无穷。一般测试带 $1/n$ 并积到 $Bn$。两次升阶为正号，重复行保留各自标签。已证明能量坐标系数的恒等式、矩阵界和真实源下的时间估计。谐半群与 Wick 投影的物理对应仍待补齐。

**对主线的作用。** 原先两族都要提供时间矩阵及其积分后的算子界。现在端面已从耗散给出，一般测试只需在原帧上验证初始矩阵界。下一步按 [R9 的 Gaussian 条件期望和 Wick 规则](../rounds/ROUND9_SECOND_COLLISION.md#L60-L65)，从[已构造的谐轨道](../../lean/SlabHeat3D/ReferenceRecord.lean)证明每条腿按转置传播，并核对两次力的谐投影。另缺 R12 第五节的帧和镜像、R11 (88) 与 R13 的具体时钟。仍须把 (119)、(128)、(154) 接到 (190)，证明宏观带号积分趋零。六阶段没有新增闭合行。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4671 项任务），核对 13 个锁定 Git 依赖，通过 387 个物理命题检查和 1 个端面算例。新检查覆盖端面源、半轴与有限时长的归一化、两类矩阵界、正号和四个标签、真实读数与常数的量词顺序。主检出分四组内核重放全部 16 个新增模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1110 项输入摘要均为 `2a68c4c32cd1414b2b1a352b654fbe90583701f31c433ec38ac7a339cccee454`，1106 个包对象摘要均为 `b142548e947e465b2b2faf77c043edfa1dc89da1b24176f75b65c4b54a5c9fb4`。物理命题、端面算例、合并公理审计程序的文件摘要依次为 `75daf1c0d7e2efeb9ac64c6c7552cfdbea81f6bf3b0438a35e3f402059993e3b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1089 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 3671 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 82 项执行 `#print axioms`，输出摘要为 `d9207d2e6ca2b0db5e2a6d64a0890aaa3273d7dfe924f4fb88b831c84e17fbce`，合并逐项摘要为 `356cfbcb99004668c40edef5d1d64a9b64fa3600725f401e9f5181e3cbc8b17e`。两处均重新联合审计全部 3753 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### R9 第三节的谐 Wick 传播

- 目标为三维原板到⑥.6。上轮 2e01c14 已将积分矩阵和四个标签代入 (181)，属于实质推进。
- 本轮关口为①中 R9 第三节的条件期望等式。需证明各腿按转置传播，任意次数精确相等，无尺寸或耦合损失。
- 从原谐轨道的端面布朗驱动和能量坐标出发，核对 Gaussian 条件律与 Wick 生成系数。
- 结果要接回 R13 (111) 与 R15 (130)。两次力的谐投影是另外的对应。
- 仅补原式这一依赖，保留原频率、时长和归一化。
- 代回后，①的 R9 逐腿传播已从原轨道证明，R13 (111) 的两类谐积分和 R15 (130) 的中间传播可直接用该等式。其余行机器验证未变。

**正确性。** [逐式对照](GROWING_CUMULANTS.md)列出动量直接噪声、协方差、独立矩因子消去和逐腿展开。对每个确定初态、任意非负时刻、任意有限次数和复系数，原谐浴平均绝对可积且等于转置传播的 Wick 多项式。二次积分还核对了时间可积性。该结论只作用于谐转移，左输入后的真实源仍在原 Gibbs 动力学上。

**对主线的作用。** 消除了 (111) 和 (130) 中以系数传播表示谐转移的前提。还须按 R9 核对原力的最高谐投影，再接 R12 帧、镜像和原时钟权。页首已按用户要求从稳态主结论倒查至 R100 (2502)，将没有下游调用的推广移出队列。这里核对的是选路处的引用和所需强度，未声称完整复核全部上游纸面推导。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4685 项任务），核对 13 个锁定 Git 依赖，通过 393 个物理命题检查和 1 个端面算例。本轮直接以原浴路径检查全坐标分解、任意阶条件积分、两种时间积分的绝对可积性与归一化、四次传播的符号。主检出分四组内核重放全部 14 个新增模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1124 项输入摘要均为 `84b7bbdce787a18d5af4a480fc7b844118dda0ee1bca00f1f89c69caee4905bf`，1120 个包对象摘要均为 `521d82d5f3c056dcdc6a2d9e882efa7fa660754362a71310bf29258c8a7326b4`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `828de48a86d78f9c3ec96598f78f9f703c104603dd21634bac0123bda82b7f44`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1105 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 3753 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 54 项执行 `#print axioms`，输出摘要为 `35e583e8d32a861600036baa9e667901eab7b43803176ab21bd0d08a8441925e`，合并逐项摘要为 `4854b5ebf82d272c068c1f31da9fa8edeae1def179bb1823eaec08481e3ca5c6`。两处均重新联合审计全部 3807 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① 从原力识别两次最高谐投影

- 目标是沿 (2502) 所需的 (190) 识别真实源。上轮已证原谐轨道的 Wick 传播。
- 原关口是 R13 (110) 中两次作用与 R15 (130) 系数的对应。
- 从 R1 力、R9 的 Wick 规则逐项核对最高块和余项。
- 下游为 R21 (181)。仍须处理时间积分、真实测度替换与读数。
- 只处理原式所用投影，保留完整低次余项的次数控制。
- 代回 (110)，对每个频率、每个非负传播时间，六次谐投影等于 (130)。在任意平方可积时间权下，积分后的同一个对称系数已识别为 (181) 使用的第一层输入。只有①变化。

**正确性。** [原力](../../lean/SlabHeat3D/HartreePerturbation.lean)保留自洽线性项。两次作用的低次余项在传播和积分后至多五次，已对全部六次 Wick 测试证明可积和正交。[逐时结果](../../lean/SlabHeat3D/HarmonicSixthProjection.lean)包含 (111) 的两族输入，体内矩阵仍为一般对称矩阵。[积分结果](../../lean/SlabHeat3D/IntegratedSixthProjection.lean)保持同一频率、相位、时间权和全部四个标签的重数。详见[原式对照](GROWING_CUMULANTS.md)。

**对主线的作用。** 消除了从 (110) 读出 (130) 及其积分系数的前提。真实源仍在真实 Gibbs 律下读取该系数。尚缺 (154) 的带号替换、(128) 的四次项消去、(119) 的合并及撤去测试等步骤，故 (190) 仍开放。下一步由 R6 (51) 的单位分解接 R12 的原体内测试。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4693 项任务），核对 13 个锁定 Git 依赖，通过 398 个物理命题检查和 1 个端面算例。新增检查直接展开 R1 原力符号、(111) 两族、(110) 六次投影的可积正交条件及任意平方可积权下的第一层输入。主检出分两组内核重放全部 8 个新增模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1132 项输入摘要均为 `37b946b386c2a03b43780361c8a79c9cbdff7cdcd8aef26d2db7382059c00780`，1128 个包对象摘要均为 `4548c122a365b406e13640e52839219763e779498afc025f65be82c4cfbf4c1e`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `c7e51a353220d9625726c7932649b7876c57b1383cc2ee32281875f08052d94a`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1119 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 3807 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 30 项执行 `#print axioms`，输出摘要为 `3c976f7fe674cc6edc2eaa7b02eca37eb24569e4a731cf888980c0eeec6c93b6`，合并逐项摘要为 `6a0f499549e17e41ec739d128208aab100e2a72bad7156a4600d5a64e8fa4218`。两处均重新联合审计全部 3837 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (51) 的周期波包帧与 R12 的矩阵输入

- 上轮已从原力识别 (110) 六次投影及 (181) 使用的系数。本轮仍沿 (2502) 所需的 (190) 回到体内输入。
- 原关口是 R12 第五节量化中精确的单位分解与尺寸一致矩阵控制。
- 从 R6 (51) 后的周期包络、法向 Haar 积分、横向离散波和两极化计算。
- 下游是 (111) 的具体二次矩阵和 (181) 的输入界，仍需符号识别和时钟。
- 只取原量化所需的恒等式与界，不另选包络近似路线。
- 代回后，R13 (111) 的体内输入已从给定对称矩阵推进到 R12 的连续符号和归一周期包络。R21 的密度界所需的矩阵控制由标量符号上界直接给出。其余五行未变。

**正确性。** [逐式对照](GROWING_CUMULANTS.md)列出 Haar、横波、两极化和 $V=(n+1)M^2$ 的归一化。单元取网格点为左端，这一端点约定由本次实现选定。按 (111) 使用已取奇部的符号。能量平方根与原板反射相容，已核对二次 Wick 测试的二分之一、复线性所用的 Hessian 及保实性。

**对主线的作用。** [原体内测试](../../lean/SlabHeat3D/PacketDensityInput.lean)已接到 (130) 的六次投影和 (181)、(187) 所用读数。对每个给定标量上界，密度常数与趋零序列独立于板、归一包络、连续测试和满足条件的时钟。时钟本身、实际卷绕包络、(51) 的符号识别、所需的 $L^2$ 延拓、传播镜像与 (190) 的其它前提仍未完成。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4706 项任务），核对 13 个锁定 Git 依赖，通过 405 个物理命题检查和 1 个端面算例。额外检查展开三重离散求和与 Haar 积分、单位范数、物理体积、符号平方积分、复线性、共轭、原板反射及 (111) 的系数。首次展开帧积分时检查文件的改写未匹配，显式写出同一被积函数后两处重跑均通过。主检出分三组内核重放全部 13 个新增模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1145 项输入摘要均为 `023b46cec70bde75c1cf71aedf5adb86f9a43ad02f52084e794bd384f69bb0b7`，1141 个包对象摘要均为 `2a58b33902c20eee6081bea9413768f9dc6ed7bfae54b0a2a7aa8557a19a1f6d`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `350b4c22b4d9a56717dc83ef5fbe309cb3e652fb51adb0bc1c1689df9320e9a1`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1127 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 3837 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 90 项执行 `#print axioms`，输出摘要为 `4195fa146f395d1a0481617007002cd049015b3f17248f5f10eddedd30fa2aa1`，合并逐项摘要为 `2b4d9c5c854eee41dc48259cc22f743e539c42230ffa3feeebdeadd30ddfd396`。两处均重新联合审计全部 3927 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 原尺度的周期卷绕与体内波包

- 上轮已验证固定板单位帧及 R12 连续符号量化界。目标仍是经 (190) 接入 (2502) 的原稳态证明。
- 原关口是 (51) 后从体内波包到周期帧的误差，须沿每条体内中心序列趋零。
- 按 R6 第二节的宽度离散取样，核对一周期归一化和非零卷绕项。
- 下游在 (50) 到 (51) 的代入及 R12 第五节固定平移检验。仍需端面传播和符号识别。
- 保留原法向相位与板长，估计只用于原包络和所需的固定平移。
- 代回后，(50) 的体内初始向量和 (51) 的帧向量只差已写出的整体相位与趋零的范数误差。固定法向平移给出原字符。②至⑥未变。

**正确性。** 取 $N=n+1$、$w=n^{3/4}$。对每个单位 Schwartz 包络，一周期卷绕级数在 $n>0$ 时逐点绝对收敛，归一前范数趋一，归一后对充分大的板精确为一。对每条 $b_n/n\to X\in(0,1)$，完整向量比较保留原横波、极化和 $e^{ik_1 b_n}$。固定整数法向平移允许连续载波随板改变，跨端相位跳跃由体内尾控制。见[原式及估计](GROWING_CUMULANTS.md#r6-原包络与固定法向平移)。

**对主线的作用。** [物理命题检查](../../lean/PhysicalStatementChecks.lean)已把原包络代入 R21 的体内密度界，消去另给单位窗口的前提。R6 (50) 的传播结论仍须证明，(51) 与 R12 的两支符号识别仍需完整多项式作用和平均极限。这里没有用到 Fourier 变换光滑紧支，传播处保留原条件。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4758 项任务），核对 13 个锁定 Git 依赖，通过 412 个物理命题检查和 1 个端面算例。新增检查覆盖原宽度及振幅、卷绕级数、归一前极限与归一后单位范数、带中心相位的完整向量比较、固定法向平移和 R21 密度估计。主检出分三组内核重放全部 11 个新增模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1156 项输入摘要均为 `493664d80367a6045fd74681441613758f4aadea240ca4c85bb4cb3659512422`，1152 个包对象摘要均为 `e747c6ea3b7f2a28dc408691a81a7d78a86effac6a0eac95e2545f6a7b322c10`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `c59a8e13fcf96dc738c1995b6cb6f02cc210780508359f59ec94d02c2dc7941c`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1140 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 3927 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 46 项执行 `#print axioms`，输出摘要为 `e30ed270d5c79a8f10e20a2298b6d0fd91659b3540085109e1463a3f7d8214f0`，合并逐项摘要为 `e35effcd5e8eda936f2317528a5c0a0173154c281688a9c28f2f250972e88ee3`。两处均重新联合审计全部 3973 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (51) 前固定矩阵三角多项式的作用

- 目标是按 R6 和 R12 第五节识别原板两支符号，供真实二次读数及后续稳态归约使用。
- 本轮原关口是每条体内序列上固定多项式作用的向量误差趋零。上轮已证法向平移。
- 按输出行取位置系数，核对横向载波符号、两分量和有限平移求和。
- (51) 后的帧平均与 R12 第五节的 HS 配对都要用此极限及与尺寸无关的支配界。
- 多项式先固定，保留连续法向频率、离散横向网格和原始体积。传播 (50) 与积分极限另需证明。
- 代回后，固定 $P$ 的完整向量误差已趋零，原板尺寸从支配常数中消去。两极化求和给出多项式自身的逐点平方极限。端面差值在 (50) 下也已化成同一点的矩阵误差平方。②至⑥未变。

**正确性。** [有限平移矩阵](../../lean/SlabHeat3D/SlabPolynomial.lean)按输出层 $r/(n+1)$ 取系数，保留周期加法、两横向字符正号及全部输入输出分量。中心仍满足 $b_n/n\to X\in(0,1)$，横波在角圆上收敛。极化按原文求和，无额外平均因子。详见[逐式计算](GROWING_CUMULANTS.md#r6-固定多项式的波包作用)。

**对主线的作用。** 原板 [R6 (44)](../../lean/SlabHeat3D/FullFaceTrace.lean) 的 $1/2$ 界已用于[把 (50) 从原向量转到帧向量](../../lean/SlabHeat3D/FacePacketTransfer.lean)。[物理命题检查](../../lean/PhysicalStatementChecks.lean)在真实双面 Hessian 上核对逐点误差和支配界。传播 (50) 尚未证明。固定多项式界允许常数依赖整个 $P$，没有得到随逼近序号变化的算子范数控制。单元积分、(51) 的双极限和 R12 的 HS 配对仍待证明。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4772 项任务），核对 13 个锁定 Git 依赖，通过 419 个物理命题检查和 1 个端面算例。新增检查覆盖输出位置字符、三维平移方向、固定多项式算子界、完整向量极限、两极化平方和，以及原板双面 Hessian 在 (50) 下的逐点差值极限和无条件支配界。首次物理检查中局部记号未能展开结构字段。显式引用同一字段后两份完整检查重跑通过。主检出分三组内核重放全部 14 个新增模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1170 项输入摘要均为 `682f0315250eedff7f6740aa61357977ceee5ff2eb445e9e08279fadea5cf106`，1166 个包对象摘要均为 `4b0dc8cecb79491142346e4a83f1fe88d24916cfbaf711eb5fa66e9e56c7f64b`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `2dcaf894aa14661f92920dfce0aa60a1f3208f8ebb4d56a81f0c3aada50556af`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1151 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 3973 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 50 项执行 `#print axioms`，输出摘要为 `1f621046985fea29f74bb10661a4ed9132d60c487439509ee91907f4ae5ccaef`，合并逐项摘要为 `2c6e362cdc8c62f7d1c74b81047793744339d43de12ec6223a2a6bccbedbc268`。两处均重新联合审计全部 4023 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (51) 的单元积分和固定多项式极限

- 目标是原稳态证明所用的 R6 和 R12 符号识别。
- 上轮得到两极化求和的逐点极限。尚须将其代回除以板体积的 HS 平方。
- 按 (51) 后原文把中心和横波求和写成单元积分，核对移动网格和支配收敛。
- R12 第五节直接调用多项式自身的 HS 极限。端面差值还需实际传播 (50)。
- 先固定多项式。支配常数独立于尺寸，允许依赖该多项式。保留归一 Haar 和两极化求和。
- 固定多项式的单元积分已可用。按同一处下游调用继续把 R12 第五节投影前矩阵与它做 HS 配对，核对单元平均及平方差。
- 代回后，固定多项式的 HS 平方及 R12 投影前矩阵与它的复 HS 配对均趋于两支总能量，归一化平方差趋零。真实端面部分已从 (50) 和矩阵逼近归约到 (51)。②至⑥未变。

**正确性。** [单元权重](../../lean/SlabHeat3D/FrameGrid.lean)是 $1/((n+1)M^2)$。半开区间只选择边界代表元。法向载波取归一 Haar，极化求和。已证移动网格收敛，墙面与掠射集为零测。固定多项式的支配常数可依赖多项式。先取板尺寸极限，后取逼近极限。详见[逐式对照](GROWING_CUMULANTS.md#r6-单元积分与-r12-投影前比较)。

**对主线的作用。** [投影前比较](../../lean/SlabHeat3D/BranchPolynomial.lean)直接对给定标量三角多项式构造两支矩阵，无需另给匹配矩阵或假定 (50)。还未对投影后的原二次测试完成这一识别。[真实端面检查](../../lean/PhysicalStatementChecks.lean)代入 (44) 的双面 Hessian。传播 (50) 对 (45) 的实际符号、Fejér 逼近及下游所需的算子控制仍待证。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4793 项任务），核对 13 个锁定 Git 依赖，通过 427 个物理命题检查和 1 个端面算例。新增检查覆盖单元体积、原帧平均、零测例外、逐层积分、两支矩阵、复配对和平方差，以及真实双面 Hessian 在显式前提下的固定多项式极限与 (51) 次序。单独试编检查式时有两个尺寸变量被推断为实数，显式标注自然数后通过。主检出分四组内核重放全部 20 个新增模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1190 项输入摘要均为 `3e8ceb2b46a5194d18a727d5601058e8a841e097ee4e41a7a971fe12561d1178`，1186 个包对象摘要均为 `63f5505541281f761309365d54dfb592f75ef7e89cb967e49a582d68bd2e60da`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `d0a4eee57d3188b9c7ec970211715dc7e05db130dce6ed1f8437d352d6a35b7e`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1165 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4023 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 76 项执行 `#print axioms`，输出摘要为 `f79834618cd0838a8263964b0ca3d43b0a00294840480cda8e6a07d2c0eea777`，合并逐项摘要为 `bf669aaad7e16c554e8e066822246f3acfb163f5fa26249bfd3fa7ca689e704d`。两处均重新联合审计全部 4099 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R12 第五节对称投影

- 目标为原稳态归约所用的真实二次测试符号，保留原网格、两极化与体积。
- 关口为 (106) 前的归一化 HS 平方差趋零。上轮只到投影前。
- 按原文计算转置和镜像对有限平移的作用，控制固定偏移带来的位置误差。
- 接入实际投影，复用保实恒等式。已核对原符号空间上的延拓和两支同时逼近。
- 固定三角多项式，误差界可依赖其频率和偏移，须沿原尺寸序列趋零。
- 代回 (111)、(113) 后，选取逼近矩阵及控制替换误差两个前提均已消除。仍须按 (47)–(49) 识别有限平移矩阵经传播后的读数。②至⑥未变。

**正确性。** [逐式推导](GROWING_CUMULANTS.md#r12-投影和延拓)核对了两个位置相位、完整两支、原单元平均、先尺寸后逼近及 $1/n$。从半开单元恢复坐标，允许两端值不同。延拓对单位帧与原连续测试相等，原包络在充分大尺寸满足单位条件。没有假定输入自带逼近序列。

**对主线的作用。** [原板替换](../../lean/SlabHeat3D/PhysicalPacketReplacement.lean)对固定测试先选同一列多项式，然后适用于任意 $a,B\ge0$ 和 $\eta$。这一步未证明 (106)–(107) 的真实响应识别，也未证明 (113) 的镜面终点公式。[R6 (51)](../../lean/SlabHeat3D/FaceHSApproximation.lean)的真实端面仍须 (50) 和矩阵逼近。这里的标量稠密性没有给出端面所需的矩阵 Fejér 逼近和算子控制。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4816 项任务），核对 13 个锁定 Git 依赖，通过 437 个物理命题检查和 1 个端面算例。新增检查直接展开原归一化，核对位置相位、两支、奇投影、共轭、Wick 测试、任意输入的两重极限及 (111) 和 (113) 所用的同列替换。主检出分五组内核重放本轮 23 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1213 项输入摘要均为 `c3448ae01c0be77df097278518ab7e35d04b0ef5d68a827806473df5099035a6`，1209 个包对象摘要均为 `baee4ec03292afc00aa5b6819f8a304533aa62b53d03ebfdca041cc4322488ad`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `f4676dfa2e9d8b50907e707065856547319e449e198b22320242b56b97af219b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1185 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4099 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 117 项执行 `#print axioms`，输出摘要为 `df0a39e548352f6dfe05ac831f12fd526ced7d38170191daba1e0372a8d95dd1`，合并逐项摘要为 `bf1b3b6352d242d926e55ef266227aefd71ce268a22ba9925c30820976d9fb02`。两处均重新联合审计全部 4216 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 第二节反射波包

- 目标是 (50) 及 R13 (113) 共用的真实板波包传播。
- 本轮从 (46) 构造出发，核对两端虚点条件和逐层常质量方程。
- 保留逐板频率、实际层号、两极化、反射乘积及相邻镜像中心。
- 代回后应只剩未配对的首尾端项与逐层势项，供 (47)–(48) 使用。
- 固定非掠射载波和任意有限反射次数，不要求掠射处的一致估计。
- 代回原式后，相邻两包的虚点误差逐项为零。只余初包背面、末包前面和全板层势。反射振幅乘积的模平方收敛到 $R(k)^j$。仍缺这些余项的时空范数控制和真实传播识别。②至⑥各项未变。详见[逐式核对](GROWING_CUMULANTS.md#r6-反射波包)。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4832 项任务），核对 13 个锁定 Git 依赖，通过 441 个物理命题检查和 1 个端面算例。新增检查核对原角频率积分、位移和动量的导数、带实际摩擦与全层势的格点方程、移动横向频率的反射率极限。主检出分两组内核重放本轮 10 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1223 项输入摘要均为 `975f53e89be537c0a64454c9267d8a4956c28e6ebe8dda57af035ea8f9e5241d`，1219 个包对象摘要均为 `ad9771bdbb6977f9717934fad181e41194252864c78b2a520900e9115f1e903f`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `7b55d2efc79e4b1a239c0f234445ef7320a9fbb1bfd47a4a2d28c0dd7f0148dc`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1208 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4216 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 59 项执行 `#print axioms`，输出摘要为 `f12bda1daab9a63b140ce18fd0078cfaf77c9ad84cb293efa1d9944054500cb1`，合并逐项摘要为 `f6dd1493759b8b7d792487f5d5c390e362d76c506923290412ced2b93b3abd76`。两处均重新联合审计全部 4275 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 第二节移动包络

- 目标是从 (46) 得到 (47)，供 (48) 和往返传播使用。
- 本轮原关口是尺寸增长时对移动中心保持任意固定阶的空间衰减。
- 提取逐板群速度的一次相位，控制二阶 Taylor 余项和紧支振幅的各阶导数，再分部积分。
- 需要位移、动量和相邻格点，常数可依赖固定反射次数和宏观时间上界，须独立于尺寸。
- 保留逐板质量、原宽度和两支方向。初态能量识别与精确传播仍需另接。
- 代回后，完整方程残差在 $[0,Tn]$ 上的时间积分范数趋零，含两端和全部层。真实传播比较还需初值误差、Duhamel 和 (44)。②至⑥各项未变。见[逐式核对](GROWING_CUMULANTS.md#r6-移动包络和完整源项)。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4851 项任务），核对 13 个锁定 Git 依赖，通过 444 个物理命题检查和 1 个端面算例。新增检查保留 (47) 的整层横波范数、(48) 的原格点范数，以及完整源项中的真实时间导数和原板摩擦、刚度。主检出分四组内核重放本轮 17 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1240 项输入摘要均为 `b62b04bdf430c76178ce3b405fe4cff0d8b527ba1baa30711da807ad67dc1109`，1236 个包对象摘要均为 `654b7b5c87c97ddbed855ec0e1408fe820cb64aa3c831e86fc68448674498a35`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `871e80c8dd790ecfad2987adc12fabb3522f6adb33459ad228602ec819fff713`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1218 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4275 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 65 项执行 `#print axioms`，输出摘要为 `b5bb6ff467b43f505c970124b94c1efb3b5a3e8b336c14fa75992cdf43fdc2b6`，合并逐项摘要为 `2debce61a0e5159eab082715207b0851a1d159527c233b22c26c7703686fd12e`。两处均重新联合审计全部 4340 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 第二节单包与能量坐标

- 目标是 (49) 和 R13 (113) 需要的反射传播。
- 原关口是 (47) 后避开碰壁时的整板单包比较，含时间零的能量输入。
- 按同一展开冻结振幅，用 Fourier 反演恢复原包络，再估计各镜像在板内的范数。
- 代回能量坐标用键平移、层势及刚度平方根，随后接 (44) 与 Duhamel。
- 取固定非掠射射线，保留逐板群速度、实际横波、原镜像方向和相位。
- 代回后，(46) 的构造解在非碰壁时刻已满足单包能量比较，时间零已接原输入与周期帧。[逐式说明](GROWING_CUMULANTS.md#r6-单包与能量坐标)保留逐板相位和反射振幅。还需把初值误差和源项积分转为真实传播的两种误差，(49) 仍待证。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4864 项任务），核对 13 个锁定 Git 依赖，通过 447 个物理命题检查和 1 个端面算例。新增检查把镜像方向、逐板相位、复反射振幅与刚度平方根展开到整板向量，并核对时间零的原包及周期帧输入。主检出分三组内核重放本轮 13 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1253 项输入摘要均为 `9fd90b2bfb38f0438e24d039a96b2c7e1c677f1758655744464c29778e603115`，1249 个包对象摘要均为 `a0c2f3d66e882168a2c2ffe013b84f27286b588b4e38cfb889f5d65366051be4`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `ce3ce53d62321e0dc6e82ead0d4121111909b29cc800185412948071cb89eb6a`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1235 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4340 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 45 项执行 `#print axioms`，输出摘要为 `d86939bed6b72133feaff504c24ef9f091d26947aadd5939bd19f8c37ce4dcb4`，合并逐项摘要为 `536f7a9ed2f7cfae6d061fcc316d34e9b5098defd7e1899f4ab63bb19adf1fd4`。两处均重新联合审计全部 4385 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 第二节真实传播比较

- 目标是 (49) 的往返和 (50) 的端面读数。
- 原关口是 (48) 后的全段能量和端面动量误差。
- 逐时传播初始误差与原板方程源项，用收缩、(44) 和 Minkowski 合并。
- 需要把 (46) 的真实时间导数和原刚度平方根接入能量流，再代回已证初值及源项极限。
- 取原文有限停止窗，估计包括碰壁时段，常数须独立于尺寸。
- 代回后，[全段能量上确界与两端动量的时间平方积分范数](../../lean/SlabHeat3D/PhysicalPropagation.lean)均趋零。[正向单包](../../lean/SlabHeat3D/ForwardImage.lean)已可直接用于 (49) 的第一次传播。返程、系数及 (50) 的各次碰壁贡献仍待证。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4874 项任务），核对 13 个锁定 Git 依赖，通过 450 个物理命题检查和 1 个端面算例。新增检查核对真实状态流的两个实分量、全段上确界、原端面动量导数的时间平方积分和正向反射波包。主检出分两组内核重放本轮 10 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1263 项输入摘要均为 `4ef654139ab186256911402594013e9fa058547d1d2829ddfe649175b0e00ca0`，1259 个包对象摘要均为 `bd18394f3c17093737f7fad520c12ce124ee5860b2d2a96c9ca609907440d42f`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `2ceac44a51b024136ad3ca567e5b524e29175b065c9fe6bc4c7183df95f0a11e`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1248 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4385 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 32 项执行 `#print axioms`，输出摘要为 `d4e535de181c586a408e85a15831ae9e41b5aac683fc882da58a79639b998a33`，合并逐项摘要为 `8f33c06400fca62102be629b24bbbc75a3434ab907f2702a638aee8290cf86d0`。两处均重新联合审计全部 4417 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 第三节往返

- 目标是 (50) 所需的整向量 (49)。
- 原关口是返程及系数识别，正向单包已有。
- 按漂移块矩阵证明伴随反演，再翻转极化并按实际速度走同一时长。
- 需要核对镜像中心、包络、相位和归一化，最后代回内积。
- 保留任意固定非掠射射线及远离碰壁的宏观时刻，不除以反射振幅。
- 代回后，[R6 (49)](../../lean/SlabHeat3D/PhysicalRoundTrip.lean) 和 (50) 截尾所用的剩余能量极限均成立。[(50)](../rounds/ROUND6_FIRST_COLLISION.md#L87-L91) 仍需两端信号局域化、(44) 在各区间的算子作用和尾项估计。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4883 项任务），核对 13 个锁定 Git 依赖，通过 452 个物理命题检查和 1 个端面算例。新增检查展开原输入、伴随核指标和反射率，核对复内积方向、(49) 的整向量结论及剩余能量。主检出分两组内核重放本轮 9 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1272 项输入摘要均为 `706f2e1b06576681cd00d586fa8130bbcf5683933d5998d9336ffd329443af75`，1268 个包对象摘要均为 `9c9707a8bb7cd00604ac43c3ce0ef00c87e25d76d6222a117f7b047f844eedb8`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `8bdf60f451d1492e049e38e48deb8f628c149a37cf333971d8c9a27ad372e4d6`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1258 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4417 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 39 项执行 `#print axioms`，输出摘要为 `573b25a3e93100498b27f918be5d4df7bc2f0b5e9231b9743a443bbd7655ffa8`，合并逐项摘要为 `8bbcf0d3b5a64830c048d8add59fa8d678f4d6e065407cc51a73a902e89e7b95`。两处均重新联合审计全部 4456 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 第三节碰壁区间

- 目标是 (50) 中原板带号端面算子的向量作用。
- 原关口是各次碰壁区间外的两端信号和区间内另一面的信号。
- 按 (47) 对离开相应碰壁时刻的板端作统一估计，再用全段传播误差。
- 用 (44) 和 Cauchy–Schwarz 将时间平方积分小量转为向量误差，再估计真实频率下的相位。
- 固定非掠射射线、有限次数和小区间，先取尺寸极限，保留两面归一化与符号。
- 代回 (50)，停止点前的区间外向量已趋零。每个区间内可以使用带固定符号和相位的两面无权积分，替换误差由趋于 $|\lambda/\tau|\,|\ell|\rho$ 的量控制。还缺两端代入 (49)、全积分求和及尾项。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4897 项任务），核对 13 个锁定 Git 依赖，通过 456 个物理命题检查和 1 个端面算例。新增检查将全时间带号读数与原矩阵对照，展开端面平方积分、面号、时间区间与相位，并核对停止点前的区间外向量极限。主检出分三组内核重放本轮 14 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1286 项输入摘要均为 `fa03d6852c669a6141b0802a11f718dd0fbd781f7dbb2c1caa66a0f61fbfc337`，1282 个包对象摘要均为 `f3542da31c5f2431b73c2e7eff6eae71eba42d196a6d8fc74f71a89a0107d18a`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `6ba19f7ff8adf4d10cc3f96f1d859eec77a54b7a3d8ad3c3c7f0412a28bd5119`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1267 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4456 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 49 项执行 `#print axioms`，输出摘要为 `ec97cb3fad9630c11ba23ff2741b348e96697bd7093384f5e0b5701c7fed90c2`，合并逐项摘要为 `ca7fe6cd9f338181dddd6148e1fea7f60399d4ae24eadd42d76aea4bf183e9a3`。两处均重新联合审计全部 4505 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 第三节从碰壁区间到带号算子

- 目标是 (50) 对原板能量向量的极限，供 (51) 调用。
- 原关口是两面无权积分、停止点后尾项和完整求和。
- 用 (44) 的区间恒等式及 (49) 的相邻两次幂，接上已证的换号与相位误差。
- 需要在同一原积分上分割区间，以停止点剩余能量控制整个尾向量。
- 固定非掠射射线，依次取尺寸极限、缩小区间、增加碰壁次数。
- 代回完整原式，(50) 已验证。将实际 (45)、(44) 接入帧，(51) 的固定多项式极限已验证。外层仍须构造有统一界的 Fejér 逼近。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4911 项任务），核对 13 个锁定 Git 依赖，通过 461 个物理命题检查和 1 个端面算例。新增检查核对 (44) 的区间作用和尾界，展开 (50) 的带号级数、载波与记录时间，并核对 (51) 的体积归一化和仍需的逼近前提。主检出分三组内核重放本轮 14 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1300 项输入摘要均为 `e15a2c7fe886ceffd7c9aaa14f777f807f5fd24aee186e6b18ace08ed8dd62dd`，1296 个包对象摘要均为 `3326f32c42e64ac450c4d2ae514cc298d7d2291a16a1cd8fd2593c19da23f840`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `54a0c1ae2bf1acd5cfb47e7e5c00f7963ba5d4621bd1ae875c1246d51e2542a8`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1281 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4505 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 26 项执行 `#print axioms`，输出摘要为 `b1c9376aae42a5eca426f06d457c728b704ea59e3855a6136d23b78599782640`，合并逐项摘要为 `f8702417e5da216d87389e340a3d046cfdde48559201d88c124904ebae64085f`。两处均重新联合审计全部 4531 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 第三节的 Fejér 逼近

- 目标是 (51) 的外层极限及紧接其后的统一符号上界。
- 原关口是对真实 (45) 的极化矩阵构造原文要求的三角多项式。
- 在帧概率测度下作四个周期变量的 Fejér 平均，位置按周期一延拓。
- 须核对核的归一化、实际符号的逼近、有限平移表示和代入原 HS 极限。
- 保留非掠射及体内的几乎处处条件，先取板尺寸极限。
- 代回原式，(51) 已验证。符号上界对阶数、位置、三维频率统一。后续仍须将该上界传给量化后的算子范数。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4925 项任务），核对 13 个锁定 Git 依赖，通过 466 个物理命题检查和 1 个端面算例。新增检查展开 Fejér 平均中的实际极化矩阵，核对位置字符、统一符号范数、矩阵平方误差和原记录时间下的 (51)。主检出分三组内核重放本轮 13 个模块。两处使用同一锁定 mathlib 中的 Tannery 定理，另核对了该模块源码和编译对象一致。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1313 项输入摘要均为 `ac52038b6bddc50286ee2cd6f48f3b8c73617428efa5f566e25a1b16ce05268f`，1309 个包对象摘要均为 `5ce3d98291588fe60c04f78aa3ad2e58706e4bbe123f31716ec3e53266428981`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `a9337c0fb35c330ea16669c0cd4f18522cc0c4367fdfee146a9ed76cb8519543`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1295 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4531 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 54 项执行 `#print axioms`，输出摘要为 `a7601ea1317dfbb937fb1ad4ea5613e92592cdeb82638cdf1d75a7b34432bc33`，合并逐项摘要为 `422ab611931b107553d15b2f9bd071d7f2269cf5b4047c0ea4564cac1656efd2`。两处均重新联合审计全部 4585 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (51) 后的滑动区间

- 目标是将固定多项式的符号上界传给量化算子，供 (52) 和 R13 (113) 使用。
- 原关口是已有 (51) 的归一化 HS 逼近，但有限平移逐项求和的范数界依赖多项式阶数。
- 按原文用全部周期区间局部化、控制交换子、冻结位置并作离散 Fourier 估计。
- 须代回 (51) 的同一批 Fejér 多项式，保证取尺寸上极限后的界对阶数统一。
- 保留周期接缝、矩阵极化与先尺寸后阶数的次序。
- 代回原式，[physical_quantized_bound](../../lean/SlabHeat3D/PhysicalQuantizedBound.lean) 已给出 $\limsup_n\|\operatorname{Op}_n(P_j)\|\le\sup_x\|P_j(x)\|\le2$。任一更大的共同常数在各固定 $j$ 下最终适用。尚未替换 $D_H$ 或证明 (52) 的乘积极限。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4938 项任务），核对 13 个锁定 Git 依赖，通过 470 个物理命题检查和 1 个端面算例。新增检查核对带号平移的交换子界、离散 Fourier 体积因子、实际板上矩阵的欧氏算子范数和尺寸阈值的量词顺序。主检出分三组内核重放本轮 13 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1326 项输入摘要均为 `04b815d1a9aef512db3d3d84b5019454148e00000578b2c17f5a2d90d2809e39`，1322 个包对象摘要均为 `e313a5003b19610917699b044b778919b054367ba941ef6f0cddfe4ea86677ba`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `138cfe7316c5fec1a0057fac66c9ce4cca54305d2a3f500b964c86d942fd6c0d`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1308 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4585 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 46 项执行 `#print axioms`，输出摘要为 `a77b122a918dd729c2ca229c127f77156b1dfa7d660ff72e97a3bb57abc32afc`，合并逐项摘要为 `79e2506a6537707a966b27616ddcc90f542d7253e06004235c911f6b84881b55`。两处均重新联合审计全部 4631 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (52) 前的刚度平方根替换

- 目标是在原板上把 $D_H$ 换成裸周期乘子，供 (52) 和 (43) 使用。R9 也调用这一步，R13 (113) 另用 (51) 的帧论证。
- 原关口是已证 (51) 和量化算子界，仍缺能量坐标矩阵的替换误差。
- 按原文分开自洽质量和跨端键，使用两套谱基中的差商。
- 须识别周期平方根的真实 Fourier 乘子，保留两个极化块和体积归一化。
- 只处理给定钉扎参数下原式需要的 $O(\epsilon+N^{-1/2})$。
- 代回原式，已证明 [原板误差](../../lean/SlabHeat3D/ChartReplacement.lean)、[精确周期乘子](../../lean/SlabHeat3D/BareMultiplier.lean)及 [两侧乘积的有序极限](../../lean/SlabHeat3D/PhysicalProductLimit.lean)。R5 (39) 的传播积分识别、动量行读取后的收缩和 (52) 的局部符号极限仍待证。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4951 项任务），核对 13 个锁定 Git 依赖，通过 475 个物理命题检查和 1 个端面算例。新增检查核对实际刚度差、两块矩阵的体积归一化、周期乘子、两侧乘积的算子界和原记录频率下的两重极限。主检出分三组内核重放本轮 13 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1339 项输入摘要均为 `5304c216a07376cf408a10f3a1c27ed10ff2fe0eaa60736be2761f612186ed4c`，1335 个包对象摘要均为 `e8785dc9ddf2fa4e3e50ca456d692a31aa4ee1165e17d68cb94936ef5813a0e7`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `c9096e37b03b8e2a1ad47b98aa165875f4587ddf048209b4fad4eb163e1f2a97`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1321 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4631 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 39 项执行 `#print axioms`，输出摘要为 `09e1bc02706895ecd1c65a50f21bf3889e89f0ddaf9919649988bc039de6e863`，合并逐项摘要为 `b3ab989b25208801f366545fc905248f88735961a40cd5024dc2edbb7af97b85`。两处均重新联合审计全部 4670 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R5 (39) 的原坐标与 (40) 的两项收缩

- 目标是把 (44) 右端的近似代入 (39) 和 (40)，供 R6 (52) 使用。
- 原关口是已有两侧矩阵乘积的 HS 逼近，还须接回原传播积分和两个收缩。
- 按原文取动量行、右乘反演符号，在收缩中逐因子相减。
- 须保留完整双线性转置、同一频率、两个系数和体积归一化。
- 只跟踪固定短时比较所需的算子界与归一化 HS 误差。
- 代回后，固定短时的两个端面因子已可同时替换，见[推导及适用范围](GROWING_CUMULANTS.md#r5-两项收缩中的端面矩阵替换)。原板 $C_n$ 已验证所需界。代入 (42) 的 $C_n^0$ 仍须证明周期界及短时比较，完整积分与 (52) 仍开放。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4960 项任务），核对 13 个锁定 Git 依赖，通过 481 个物理命题检查和 1 个端面算例。新增检查核对原坐标积分、位置块、动量反演、两项双和、原板两时矩阵界及同频率下的替换极限。主检出分三组内核重放本轮 9 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1348 项输入摘要均为 `8dfdb1b6ba38a3a61091301894edd132ec09177b9ea8fe449f8ab9dd17b51849`，1344 个包对象摘要均为 `998cf94e218cfd869ac36b46e27e9829c49a0e7ad2705dfb24a3d93374e16918`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `e1075fb9274a3beac9913d8887ce0bb71c26d38e5223527bf55de31b3078fb55`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1334 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4670 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 35 项执行 `#print axioms`，输出摘要为 `39230671b8695982c23622be696c290941e38fb6a928df67f496c3950d637b1a`，合并逐项摘要为 `4f0a8dd897e0787b476158adfef87e3154bac51312c553c8baa95188fb4e9531`。两处均重新联合审计全部 4705 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R5 第三节的短时周期比较

- 目标是 (42) 所用内部两时矩阵替换，供 R6 (52) 求和。
- 原关口是原板两时矩阵界及收缩连续性已证，周期比较仍缺。
- 按逆矩阵恒等式和一次 Duhamel 比较，保留真实端面耗散与跨端键。
- 代入两项收缩时沿用同一原板记录，短时相位的费用仍须在换体之前支付。
- 只处理原文所需的同尺寸、体积归一化界。
- 代回后，[逐频率内积分](../../lean/SlabHeat3D/NativeInnerComparison.lean)已得到截尾、短时相位与换体三项误差，且周期协方差已可用于 (52) 的记录逼近。[原文对照](GROWING_CUMULANTS.md#r5-短时周期比较与内积分误差)列出尚缺的外层平均、二次项和局部极限。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4978 项任务），核对 13 个锁定 Git 依赖，通过 488 个物理命题检查和 1 个端面算例。新增检查核对周期初态、无阻尼漂移、按格点体积归一化的整块协方差界、截断积分、(41) 的两个指数、含原相位的内积分差以及周期协方差下的两重极限。主检出分三组内核重放本轮 18 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1366 项输入摘要均为 `c78556f6fbead5b5d69025b4f5aa5b7b3bf7668f01898da09daf9d16de920d9c`，1362 个包对象摘要均为 `8a4e29667379c70ae470106f10ccb7753e374d76c3e8d092d366592cde7599ce`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `19026badb10e199a25f7df1f5eac4dd072b74103c1da4b2175ea9e6a007cd045`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1343 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4705 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 57 项执行 `#print axioms`，输出摘要为 `aadba1f3ff13f5e493ee1366098c4350fbce99ca008695314bf899448a0f172a`，合并逐项摘要为 `836777dfefc5dcb4f7c379fa2718f6de56f1242dfff14d1d8e62c09d25d4aaec`。两处均重新联合审计全部 4762 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R3 (17) 与 R5 (42) 的外层平均

- 目标是把 (40) 的实频率与记录时长积分接到 (42)。
- 原关口是内积分误差已证，还须核对实线三角窗、频率归一化和外层权重。
- 由 (17) 的密度和单位质量控制短时相位，再接原来的带权时间积分。
- 保留两条长记录的同一频率、原相位符号和外因子。
- 只做 (40)–(42) 所调用的实线公式与误差。
- 代回后，两项矩阵和已从面积归一化的三时间积分接到 (42) 的周期主项，余下三项误差均已控制。原 OU 配对及换元、(37)–(38) 仍缺，故尚不能对完整原量使用 (42)。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（4995 项任务），核对 13 个锁定 Git 依赖，通过 493 个物理命题检查和 1 个端面算例。新增检查核对实线密度的质量、缩放相位、对数费用、三时间积分和以面积归一化的四次项误差。主检出分三组内核重放本轮 17 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1383 项输入摘要均为 `317ecc2a7d0a621eb90332ca71a61d1330b7976df5fb9b484fb0a847cf014245`，1379 个包对象摘要均为 `d8db42f14df916509394822dec5e66f52761dac980a9c0246f706d377b775e8c`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `6e6f45cbb6e7b075f12b07e1161691557f82af7f4708e181daec5ef5e7ff1044`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1361 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4762 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 68 项执行 `#print axioms`，输出摘要为 `43bb951df1620939c0da13f08a697d89ad9625f35fb9de23c1b4efa478089ac4`，合并逐项摘要为 `7b6ccb091b1db5e29d1cb00d949fe73b79bb764ea26509cd9d5619b356ac29e6`。两处均重新联合审计全部 4830 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R1 (4) 的原端面源与两时配对

- 目标是从真实端面源的 Hartree 演化得到 (4)，供 R5 (37) 和 (40) 使用。
- 上轮已将两项矩阵和接到 (42) 的四次主项。仍须证明原被积量恰好给出这些矩阵和及二次项。
- 本轮从已证的端面源演化求动量导数，按原文区分同槽和跨槽收缩。
- 保留真实两时传播、右槽动量反演和全部系数。记录时长换元与 (37)–(38) 另须核对。
- 只处理原配对调用的等式，复用已有任意阶 Wick 理论。
- 代回后，原中窗中两项四次收缩恰为 (40)。第三项已识别为含实际 $d_{ai}d_{bj}$ 的积分，尚缺 (37) 和 (38) 的估计。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5020 项任务），核对 13 个锁定 Git 依赖，通过 499 个物理命题检查和 1 个端面算例。新增检查核对真实端点与平稳律、动量导数、内部收缩、反演后的三项配对、原中窗及保留二次项的误差。主检出分三组内核重放本轮 25 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1408 项输入摘要均为 `7ef678065dfc198ec21fd205ef9f59a182d32ae078b29020368577b35b059219`，1404 个包对象摘要均为 `043fdeb256b5fe1c04d7aefe3bc8505882c5a979a6eedc1fa28b1f0fb839646d`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `68a9ccbf3880ce464b742484018a77ff4113a4e67e0345ff6ab63502b996c40a`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1378 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4830 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 94 项执行 `#print axioms`，输出摘要为 `6eef04dd55d6ce43917a77822fa6fa2cb8337b4156040cb7fbb4e588b84bbf1d`，合并逐项摘要为 `aecd3190f1c1261a378ab2713cf4e5c8f5a6b59bce111417dca80fb54fc5987e`。两处均重新联合审计全部 4924 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R5 (37)–(38) 的带号二次项

- 目标是在原中窗上补齐 (42) 的二次项误差。
- 上轮已接回 R1 (4) 和换元，仍须证明真实的 $\epsilon^2 Q_n=O(n^{-1})$。
- 由 R1 的参考律配对、伴随作用和耗散得到原始函数，再按 (37) 分部积分。
- (38) 须对时长积分，保留 $D=M^2$、$N=n+1$ 和移动正宽的上界。
- 只做代入 (42) 所需的卷积和矩阵界。
- 代回后，原中窗量与周期主项之差直接满足 [R5 (42)](../rounds/ROUND5_SIGNED_PAIR.md#L73-L87)。同一常数容许移动正宽。还需 (52) 才能继续识别 (43)，②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5036 项任务），核对 13 个锁定 Git 依赖，通过 504 个物理命题检查和 1 个端面算例。新增检查核对物理初态、原配对与导数、带号卷积两种时间范围、面积因子和原中窗的 (42)。主检出分三组内核重放本轮 16 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1424 项输入摘要均为 `17b98bc78745514e6701c6aa6e77ad2df8c462eb658e1aedab2ee59117483d63`，1420 个包对象摘要均为 `6265f52a9cde4444b51d6618ddd5000010b9ed798b4224a6c8dbd0641edd53f1`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `543a4879a8b86bbed4c7110c6423436c1eb5fe21a1aa5f3e371b6e0e6d6b6b5e`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1403 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4924 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 49 项执行 `#print axioms`，输出摘要为 `f58066944777b42f1af040a8db0984d0e4e399a756ef1b134fa4b3703175120f`，合并逐项摘要为 `2ad196326ebf874f104ef8bdb98b0bac893c13830a2b7d6eaaee26976e2d4ad7`。两处均重新联合审计全部 4973 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (52) 中的周期两时乘子

- 目标是按 (52) 把 (42) 的两种收缩接到 (43)，供 R12 (99) 调用。
- 当前尚未从实际周期矩阵识别 (53) 前的裸两时线。
- 从裸刚度的 Fourier 作用和实际传播方程计算两个极化，保留初态协方差。
- 需要代回 (42) 所用矩阵，固定时差后仍须有限平移、冻结求和及撤去逼近。
- 只处理上述识别与下游所需的乘子逼近，不改变两条开板端面腿。
- 代回后，[finite_shift_reduction](../../lean/SlabHeat3D/FiniteShiftReduction.lean) 已将真实开板两条长腿和周期两时线同时换成有限平移，误差任意小。还须按原文冻结求和，撤去逼近后才有局部极限。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5047 项任务），核对 13 个锁定 Git 依赖，通过 507 个物理命题检查和 1 个端面算例。新增检查核对实际两时矩阵的极化表达、常系数平移和原式两种收缩的有限平移归约。主检出分三组内核重放本轮 11 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1435 项输入摘要均为 `966255161637ed995735ee52d6629e6e5f4e7c090a51a69ffecf913e13c1fdcc`，1431 个包对象摘要均为 `9344e910a9d8fd825b81f479410e9fe5b57f4c86e9a336623c965e9421e969ad`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `e545f2742704623a3863d602b802d8cac7ddb17ef08563647d5c0d56b7499109`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1419 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 4973 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 30 项执行 `#print axioms`，输出摘要为 `3dfeed311966c4a98d9192fa2532c6a8e640fd3c0888f97866dba9016d76d066`，合并逐项摘要为 `438d74d116698f86dedb3943e4d885437927aac841b9beb0649ed174b755d24c`。两处均重新联合审计全部 5003 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (52) 固定有限平移的局部收缩

- 目标是从 R5 (42) 的两项收缩得到 (52) 的局部极限，供 (43) 和 R12 (99) 使用。
- 上轮已同时换成固定多项式，尚须对真实矩阵乘积冻结位置和取和。
- 保留每次周期平移产生的位置相位，固定步长后令相位趋于一。
- 在四条线共同的相对格距上按体积归一化求和，转置反转波数。
- 本步固定多项式。极限端撤去逼近和 (53) 的四腿组合另待完成。
- 代回后，[固定多项式极限及原式逼近](../../lean/SlabHeat3D/FixedShiftLimit.lean)均已验证。两条长腿在同一局部积分内，误差可任意小。还须用 Parseval 恢复原符号。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5058 项任务），核对 13 个锁定 Git 依赖，通过 512 个物理命题检查和 1 个端面算例。新增检查核对局部系数的 Haar 归一化、右腿的反向波数和动量符号、共同位移上的两种收缩、固定多项式的体积极限及代回原式后的误差。主检出分三组内核重放本轮 11 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1446 项输入摘要均为 `1f5cfd98866db78f31d6ecd8d625a834f46e4345dbd3da143f68e7116fdd3d25`，1442 个包对象摘要均为 `8e30c917e15f9072bfddb625866609034a3a35917d38c82fbf871e29381ccebb`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `b298cac88a76eddc5b4998670c632514d9d9a2f4cb91bd63dfce6d2c631e9e6b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1430 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5003 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 54 项执行 `#print axioms`，输出摘要为 `d5d83d2afe843e6708df76311903c62fb4b2bc1be014cd8daef1a69e23ad132b`，合并逐项摘要为 `eed41a779a08b999dbd9525d6f72984b913fc6ee78ee4ccdc845d39b70b58091`。两处均重新联合审计全部 5057 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (52) 撤去多项式逼近

- 目标是把 (42) 的固定时差被积量送到 (52) 的真实局部收缩，供 (43) 和 R12 (99) 使用。
- 已证固定多项式的局部积分，尚需证明极限端的替换误差趋零。
- 按原文用 Parseval 的平方和上界与逐元界控制四因子乘积。
- 对齐位置和三向 Haar 测度，保留两侧完整端面乘子、右腿动量符号和反向波数。
- 固定内部时差、记录参数和频率变量。四腿组合与外层积分另待完成。
- 代回后，local_record_limit 已把 (42) 的原带号收缩直接送到 (52) 的真实局部积分。逼近阶数和多项式均已消去。下一项是 (53) 的零总动量表示和极化配对，(43) 尚未闭合。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5068 项任务），核对 13 个锁定 Git 依赖，通过 516 个物理命题检查和 1 个端面算例。新增检查核对帧测度、波数反演、两侧能量因子、极限可积性和展开为原体积归一带号和的 (52)。主检出分三组内核重放本轮 10 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1456 项输入摘要均为 `f9b9facc029556449ed13d4d916abb4401ebbc4b208edca72709e47bcba6b13e`，1452 个包对象摘要均为 `226f034647269bac18225c4f449a73fb5454409b58e2a5355e56dc446f9e433e`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `5332a28e44a53fa41ccf3480bda5312af4e11f4ff4b3fd67cfe25d0f445202c7`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1441 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5057 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 29 项执行 `#print axioms`，输出摘要为 `4010f7a2812ea20451a4ed1b3caaf429aad18568c57b2d05a69ed6705970ab1d`，合并逐项摘要为 `420062310668530d5490268a9a03143fae0d7abdbe22adfcaeee073a0152444e`。两处均重新联合审计全部 5086 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① 从 R6 (52) 到 (53) 的四腿收缩

- 目标是按纸面把 (42) 的极限写成 (53)，供 (54) 和 (43) 调用。
- 原关口是同一格距上的四系数和如何给出三个自由归一 Haar 波数及两槽的带号配对。
- 先在固定平移展开中使用字符正交，再按 (52) 的同一逼近撤去截断，核对左右极化因子与平均。
- 直接使用 local_record_limit 的原对象，保留普通转置、反向波数、共同位置和原体积归一。
- 本次只处理这一步的真实依赖。共振撤宽和外层时钟另需证明。
- 代回后，four_record_limit 已把 (42) 的固定时差被积量直接送到 (53) 余弦形式的位置平均。尚须把 (41) 的可积界传到该平均，按原文加阻尼、识别共振面并撤宽，才能得到 (54)。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5084 项任务），核对 13 个锁定 Git 依赖，通过 522 个物理命题检查和 1 个端面算例。新增检查核对零总波数、第四边际、右槽反向波数、展开的 (53)、余弦替换和代回 (42) 原带号和后的极限。主检出分三组内核重放本轮 16 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1472 项输入摘要均为 `74c9de9837ad373838ea39f520cde329ee78a19780d3a72a12339b1f2daf969b`，1468 个包对象摘要均为 `5e2d0eedbbdea96b26202bc687c970f0f9fa4facd9c615e9c9c1e92ddf6811cd`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `b45a32804ecbccdf912e28ae5f0392515f5443fe60e30f7c3a01ae6294d5fc39`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1451 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5086 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 60 项执行 `#print axioms`，输出摘要为 `6a7e29f7fb357ca8c79fb89887c1b4b4e5bf9b577177bfdabccb1e651088b859`，合并逐项摘要为 `ffc1b4e3a516e0a32b4f48c33958b0eb5cc6b023f6be11bac29e4b0278a53d7d`。两处均重新联合审计全部 5146 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (53) 后的半轴时间积分

- 目标是按原文把 (53) 的位置平均送到正宽共振核，供 (54) 撤宽。
- 原关口是把 R5 (41) 的时间可积界传到极限，并证明插入阻尼、交换积分与撤去时间阻尼均合法。
- 固定内部时差，用 (42) 的短时周期比较接原板衰减，再对有阻尼的余弦积分计算。
- 使用 four_record_limit 的同一带号位置平均。保留三向 Haar、四腿符号及两槽的复振幅。
- 本步区分时间积分去阻尼与波数测度的共振面识别。后者还需要临界集和边际控制。
- 代回后，resonance_time_limit 已将 (53) 的半轴积分归约到系数为 $-9\pi/16$ 的正宽二对二积分极限。尚须证明这个极限就是 (54) 指定的正则面形式。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5100 项任务），核对 13 个锁定 Git 依赖，通过 530 个物理命题检查和 1 个端面算例。新增检查核对位置平均的衰减与可积性、阻尼核、六种符号、正宽可积性和展开后的二对二极限。主检出分三组内核重放本轮 16 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1488 项输入摘要均为 `dc7781e1f6ac7dcb1cfbd79c8b1a473c1309afb9477f4af704c4e7032ed47496`，1484 个包对象摘要均为 `dd0465142d8088c769d073f06da3481064cf256af9966c6bc2e13921141ac6e6`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `ee4efdc66c3b36b0de7e3559a3391411a55c7af526205d764dfde2f40aebc1b5`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1467 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5146 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 51 项执行 `#print axioms`，输出摘要为 `c1867644fede5d937169dcc65275a17489cbd42d7ce80220f7ebea82c8492135`，合并逐项摘要为 `f129fa4a0cf065d06020a00bc3ae9c87fe95a859fcdefee7c8b8f50ce937f9bf`。两处均重新联合审计全部 5197 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (54) 前的单腿边际

- 目标是按 R1 三核估计，证明 R6 正宽共振测度的各单腿边际由同一常数乘归一 Haar 控制。
- 原关口是从 (35) 的角度积分到固定一腿后其余三核的时间可积界。
- 对齐字符和质量，使用一份逐元色散界与两份 Fourier 平方和界，再代回 Poisson 核。
- 下游用于排除退化腿的质量及按单腿误差恢复原端面振幅。常数必须独立于宽度和所固定的波数。
- 本步保留二对二动量约束和正测度，临界点邻域与正则面识别另须证明。
- 代回原式后，四条边际均由同一个常数乘归一 Haar 控制，且对全部正宽成立。弱极限在临界集上是否无质量仍待机器验证，(54) 未闭合。②至⑥及其分项未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5108 项任务），核对 13 个锁定 Git 依赖，通过 532 个物理命题检查和 1 个端面算例。新增检查核对固定腿余弦衰减的时间指数，以及展开相位、动量约束和 Poisson 分母后的四条边际界。主检出分三组内核重放本轮 8 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1496 项输入摘要均为 `42c8280ac839ff5fb567a1af269e2250f31e032a62acac0d0655fa5ce1d6152c`，1492 个包对象摘要均为 `66d342bc6ad36b30a23e9e5ae0e57548a37638e9b6f4229e4fa74220e8d6de68`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `372d39430dee78480bc8bcfe7443210460f33548d6e598654b7978fdfb63be10`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1483 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5197 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 19 项执行 `#print axioms`，输出摘要为 `75cc9eff8f655ae21187b2e6b53536626b705da4ca100478312bed06b2f0c92c`，合并逐项摘要为 `b0a65a81f395853c06589079fa8b204688a53b5a8f4df77c4e7cc0b38be40cce`。两处均重新联合审计全部 5216 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (54) 前的弱极限与退化腿

- 目标是按原文撤宽，先处理任一腿的色散 Hessian 退化集合。
- 原关口是从正宽测度的一致边际界转到弱极限上的零测集。
- 在紧波数空间提取弱极限，传递四条边际界，核对原色散行列式的解析性和原点值。
- 这一步用于在其余临界点选取秩三的混合 Hessian 块，边际界还用于恢复 (53) 的端面振幅。
- 仍需另证 Morse 分裂邻域估计和正则面 coarea 识别。
- 代回后，每个弱极限都避开四条退化腿。对余下点已逐点算出混合块，证明总 Hessian 对称且秩至少为三。仍须控制临界点附近的质量。(54) 未闭合，②至⑥及其分项未变。

**下一步的适用范围。** 先在九维实对称 Hessian 的正交特征基中选三个非零特征值对应的方向，其余六维作参数。混合块可逆只说明总秩足够，不能直接把某一组自由波数的三个坐标选作非退化主块。R4 已有[临界图](../../lean/SlabHeat3D/CriticalGraph.lean)和[配方坐标](../../lean/SlabHeat3D/RidgeChart.lean)，其中分裂的是单波相位的两个方向。R6 还须在四腿总相位上验证三方向分裂、局部可逆性和换元所需的密度界。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5138 项任务），核对 13 个锁定 Git 依赖，通过 539 个物理命题检查和 1 个端面算例。新增检查核对原有限测度、弱紧性与统一边际界、原点行列式、退化腿零质量、混合块的负号与总秩下界。主检出分三组内核重放本轮 10 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1506 项输入摘要均为 `6bf5e5e9d00a72947d3031951228947c42a76855ba7f1088e93afeb5f7e46ab0`，1502 个包对象摘要均为 `cb33d26bb31d0091c4ed528ecd9ee72c4ecd1a9ed606306233002d883c9fcda4`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `a0ceb13749cc22bd9af0d434ebe8fb05a452d0bede24dfccf5be6f1f97eea576`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1491 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5216 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 35 项执行 `#print axioms`，输出摘要为 `efa3dd0485bd91fcb646559fe7934a80418bf423324aaaa600903c485d2332e1`，合并逐项摘要为 `02a9f5b87a51731a9a0a909ca110eb0589870b9e3f43412dbfabe1c1c30470bd`。两处均重新联合审计全部 5251 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (54) 前的三个非退化方向与参数

- 目标是在原九维相位上实现带参数 Morse 分裂。
- 原关口是从总 Hessian 的秩下界选出非退化三维方向，并保留其余自由度。
- 在实对称矩阵的特征基中选择三个非零特征值，拉回真实角增量，按参数求三方向驻点。
- 下游要对三个方向配方并局部换元。须保留互逆坐标、临界图的正则性和原相位。
- 只处理 R6 所需的非退化方向，不要求整个九维 Hessian 可逆。
- 代回后已得局部互逆坐标、三个带号平方加六参数余项的等式，以及临界点必有 $y=0$。仍缺对所有正宽一致的 $Cr$ 质量界和正则面识别，(54) 未闭合。②至⑥及其分项未变。

**下一处原式。** 在 [R6 这一段](../rounds/ROUND6_FIRST_COLLISION.md#L129) 中固定第三个平方坐标和六个参数后，同号平面的积分可用
$2\pi\int_0^\infty t\,\delta_\eta(\pm t^2+b)\,dt\le\pi$，
其中 $b$ 保留其余相位的值。对长度至多 $2r$ 的第三坐标积分才得到所需的小量。Lean 还须处理坐标置换、参数局部有界、九维换元和归一 Haar 后的常数，并将局部界传给弱极限。这里记录的是纸面下一步。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5153 项任务），核对 13 个锁定 Git 依赖，通过 542 个物理命题检查和 1 个端面算例。新增检查核对所选三个非退化方向和六个参数、原相位的双向局部坐标、带号平方和、临界集包含关系和弱极限上的适用性。主检出分三组内核重放本轮 15 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1521 项输入摘要均为 `4efbd124d2fdc8ff3a5f3c041384fa4befaa591f084ee5ac45358c18677e3077`，1517 个包对象摘要均为 `a3fc200b884df5709e88b581980754724da748ef2c34623905e64deeab928a93`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `7bc15890ed860c1d4f3b5c073c55a79231b60ad1dd3cc4e5d6a4c024772a0fbd`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1501 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5251 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 54 项执行 `#print axioms`，输出摘要为 `7778ec579839d6929258fdb4de6e1b2e485cc46b336771311801387f767ef57a`，合并逐项摘要为 `fe0d7bc343f05a500cd9034ba9bc2b879ff94f75dc3f96ca9dab6230924000cc`。两处均重新联合审计全部 5305 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (54) 前的临界质量

- 目标是证明每个弱极限在原相位临界集上的质量为零。
- 原关口是从带参数 Morse 分裂到独立于正宽的邻域质量界。
- 按原文先积同号平面，保留第三维长度与六个参数，再接局部换元和归一 Haar。
- 下游要用局部截断、趋零半径与可数覆盖排除临界质量，才能在正则面识别极限。
- 本步不预设临界集零质量或正则面公式。
- 代回 R6 (54) 前的测度核对，任一撤宽弱极限在相位临界集上的质量已证为零。正则共振面上的密度与唯一性、(53) 振幅的恢复仍待证。其余五行未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5163 项任务），核对 13 个锁定 Git 依赖，通过 545 个物理命题检查和 1 个端面算例。新增检查展开原 Poisson 核、任意符号三维积分界、固定邻域对全部正宽与半径的界，并核对原九个角增量上临界集的零质量结论。主检出分三组内核重放本轮 9 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1530 项输入摘要均为 `e1464095c4d7990371c98b86c2cd09df0ba0317bcba30567bd0a7a9cbe721c5a`，1526 个包对象摘要均为 `b546f0792a1807dcd0e4a7f5f2bbb515dc6d9e9becfd0511ec4bde8ab08c51d5`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `f9d7b707c10cf8dbb0531bb60cd887151bed2c5bd18a51b945ae333f688bfbdc`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1516 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5305 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 14 项执行 `#print axioms`，输出摘要为 `b3baa52ae9cef6fbc7dde7b42d50552ad600b21e4f9c5f59b82ccb5235700338`，合并逐项摘要为 `a88f6d9ec4868f534fed5d07e356d15c83f1e1f08cda185428bc8eda495e05b4`。两处均重新联合审计全部 5319 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 (54) 前的正则面识别

- 目标是识别 R1 预定的正则共振面测度，使 R6 (53) 的撤宽可以进入 (54)。
- 原关口是排除临界质量后，正则点附近的弱极限仍未识别。
- 按原文在相位偏导非零处用相位作一维坐标，核对正则图上的积分与角测度归一化。
- 下游仍须从局部识别得到全局唯一极限，并用单腿边际界恢复振幅。
- 保留九个原角、动量约束和正宽趋零的顺序，不预设正则面公式或唯一性。
- 代回原式，已在每个固定记录参数下得到 R6 (54) 的完整局部等式。下一步按第五节做时间窗极限并接回共同记录时钟。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5179 项任务），核对 13 个锁定 Git 依赖，通过 549 个物理命题检查和 1 个端面算例。新增检查展开原九角归一化、正则图权重、唯一性与整个正宽族的弱收敛，核对原动量约束、两槽复振幅、频率分母、位置平均和 (54) 的符号与系数。主检出分三组内核重放本轮 16 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1546 项输入摘要均为 `e2764423741b400757e8c8e2142ab9bee9c38982c72d16aa379273a98ad282fa`，1542 个包对象摘要均为 `46750bda5c243ef9d11929f536f3042170eb1b35d383d9133ab50506093298aa`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `b31fe6776620e281dd4581423322976584a4dfef0123cd447afecb718bcd614b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1525 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5319 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 46 项执行 `#print axioms`，输出摘要为 `42597e0f22a2b4190c566034a1421986682fe60a7dc91c3621cf8ac70501aedb`，合并逐项摘要为 `21142299c43a213e221fea7ac2970c099ea89138136cd17416cf22e020e05aef`。两处均重新联合审计全部 5365 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 第五节的尺寸极限

- 目标是按 (43) 识别同一记录时钟下的第一次碰撞。
- 原关口是 (54) 只给固定记录参数的局部等式，尚未代回 R5 (42)。
- 先固定 $U$，在 $y,\lambda,u$ 积分中取尺寸极限，再用 (41) 和 (42) 撤去 $U$。
- 下游 R12 (99) 要用 (43)，还须识别共同频率平均与两段零碰撞历史。
- 保留原中窗、面积、$\epsilon^2N$、移动窗端点和极限次序。
- 代回后得到原板中窗读数的极限，含 $\ell\,dX$ 和同一频率下的负双线性形式。由此消去了 (42) 的全部误差。尚缺从两份撞击历史得到 (43) 的时间卷积和 $x=\ell X$ 换元。固定 $\alpha$ 的这一步不计入②。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5188 项任务），核对 13 个锁定 Git 依赖，通过 552 个物理命题检查和 1 个端面算例。新增检查展开 (42) 的误差预算、固定截断时的两个移动端点与长度因子，以及撤去截断后同一频率下的两槽和负号。主检出分三组内核重放本轮 9 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1555 项输入摘要均为 `50476be96840c96d51f2e0ea7c52417d09fa88aa4dc1626b5a181f0a0036ae61`，1551 个包对象摘要均为 `146f48831d64622ec11ae66306f50135d0bf957e2b962de39d44c2a7a0991619`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `02b7bc90b1a516be14e1cdba839180dbda2e1df8ff25f12c5070c08743b4ee14`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1541 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5365 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 28 项执行 `#print axioms`，输出摘要为 `f160b1412c427008d2054d00e50adc3cd214ecad354340be0a6c5256bf983935`，合并逐项摘要为 `3d59bf14cbc3f46f7626e8e7c47dc7253ce7b00d1631cc22f47859708b9513d5`。两处均重新联合审计全部 5393 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R6 第五节的两份撞击历史

- 目标是原中窗单碰撞极限 (43)，供 R12 (99) 第一项调用。
- 原关口是 (54) 的共同频率平均还含两份复振幅。
- 按 (45) 展开两份带号历史，利用总变差至多 $1/2$ 交换积分，以同一频率恢复时间卷积。
- 要将结果代入原正则面形式并在 $x=\ell X$ 下识别反向入射与法向反演。
- 保留原板极限、双线性符号、两槽时长之和与 (46) 的反射率。
- 代回后 [R6 (43)](../../lean/SlabHeat3D/ReferenceSingleCollision.lean) 的左端是原板 $\epsilon^2\mathcal W H_{H,P^H}$，右端已为物理坐标中两段零碰撞历史的时间平均。由此消去 R12 (99) 第一项所需的 (43) 前提。其余返回和②的移动参数均未因此解决。

**联编记录。** 开发时临时目录中的同名模块遮住了已有的 `ImpactRead`，导入形成循环。将新模块改为 `RayHistoryRead`、恢复对旧对象的引用后重新编译。保留原 `ImpactRead` 的源码与对象，未调整正式构建的栈限制。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5202 项任务），核对 13 个锁定 Git 依赖，通过 559 个物理命题检查和 1 个端面算例。新增检查展开 R6 (43) 的原板中窗、法向反演、两段时间、负号、长度与平均因子，并核对 (45) 的重叠、R1 的零初值与入射递推以及各层可积性。主检出分三组内核重放本轮 14 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1569 项输入摘要均为 `4be89ad8ff0556b474f984967bcf24fd98d6debf5dcc75c8ad8da1d9c4f3d967`，1565 个包对象摘要均为 `fa252ddec0d874f5cb2e0bf7a1f814133318587aa74e6f474c574ad9ead72b84`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `247a9360b079490459dd05b9846721ce06342c10eb08dea8929c0f67b20afaa1`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1550 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5393 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 48 项执行 `#print axioms`，输出摘要为 `1abe1b8cfc8c3a33b89213fd8b443445d57c7b1a744630bdc5a6e2096ae9354c`，合并逐项摘要为 `f4e04127959d0d9d746ca92c84dfaea2e266c98ebff035778918f9b27e7f2168`。两处均重新联合审计全部 5441 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (113) 的终点读数

- 目标是 (119) 所用的原板反射测试 (113)。
- 原关口是换入有限平移后，还缺终点极化包上的向量误差趋零。
- 按 (47)–(49) 把终点包的平移和位置乘子作用代回，接伴随返回。
- 下游还需把逐包结论接入原帧、时间积分与测试逼近。
- 保留实际横模、复反射振幅、两支极化以及任意固定非撞壁段。
- 代回 (111) 后，对固定有限平移和任意固定比较多项式，归一化矩阵平方误差收敛到 (113) 两支符号的平方误差。原平滑测试的极限还缺同列符号逼近和撤去比较误差。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5218 项任务），核对 13 个锁定 Git 依赖，通过 563 个物理命题检查和 1 个端面算例。新增检查展开 R13 (111) 的时间与频率换元、(113) 两支的反射权重与相位、伴随返回后的起点向量误差，以及固定平移比较的整块矩阵积分。主检出分三组内核重放本轮 16 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1585 项输入摘要均为 `9398be4e16702a89368e5be66f985beecd97d5511910635f484625597790407d`，1581 个包对象摘要均为 `72d9e067669b8004d33a95c686871e919badaf2debbdbc72d3c9ccc83e9def84`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `81780732503356676a7663ea3646121b22dbeb3514423524358fd1c90fb0ad19`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1564 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5441 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 39 项执行 `#print axioms`，输出摘要为 `08ec17ff3dd90de9badef4754882a6508f4b1ad647833f5c84d912512a84f39a`，合并逐项摘要为 `b10ed4a7ac89ef612c3d1f486e3bbc897db689b3dcd2c2f2464bcac4ce254566`。两处均重新联合审计全部 5480 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (113) 撤去输入逼近

- 目标是 (119) 实际调用的原板平滑测试在 (111) 的整块矩阵极限。
- 上轮已识别固定有限平移的误差极限，尚未证明同一列反射后逼近原符号。
- 按 R12 (106) 前和 R6 (51) 取有统一界的三角逼近，在内点取极限，撞壁时刻按 (113) 略去。
- 原板一侧调用两腿收缩和归一化帧误差，符号一侧须支付时间积分和两支误差。
- 固定逼近后先取尺寸极限，不能假定平移矩阵随逼近阶一致有界。
- 代回 (111) 已得到原板平滑测试的 (113) 射线矩阵极限和算子界，可供 (115) 调用。谐源配对和原输运空间中的伴随识别仍待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5230 项任务），核对 13 个锁定 Git 依赖，通过 567 个物理命题检查和 1 个端面算例。新增检查把 (111) 的原谐积分接到同一 Wick 二次式，展开固定比较中的时间、频率、体积与两支矩阵元，并核对 (51) 的极限次序和实际允许序列上的算子界。主检出分三组内核重放本轮 12 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1597 项输入摘要均为 `96a1a791863861cdc72a3a891bb7800be81cb0b1782d5525394f9735b2ccc7cf`，1593 个包对象摘要均为 `25b04c5b8407503b0ebbc9f2f899db86f07212f05a5377f25eb7e2f8cc564333`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `64fef1a4dca4135ab924c4f1efa1d26ac21ac0db340516360dca32224b58e689`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1580 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5480 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 23 项执行 `#print axioms`，输出摘要为 `97d2f37a76f7df762245ac322c305459ac25583e48e9ac55094b11f01d4b8221`，合并逐项摘要为 `781b2f946dea0551c5d24c80faa9539ab696a1c064cc244ee953b4ff610a207f`。两处均重新联合审计全部 5503 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (113) 后的谐源配对

- 目标是 (116) 中由原测试和端面源给出的零碰撞项。
- 现有端面矩阵极限用另一频率，且仍须识别反向配对。
- 按 R6 (44)–(51) 在有限反射时间内控制换频，再由停时剩余能量控制两条尾。
- 下游用原测试的二次迹和反向撞击测度，尚须接入微观移槽及频率积分。
- 保留原板频率、两种极化和体积归一化，不能假定掠射附近有统一停时。
- 代回 (116) 时，已把 (112) 谐项移槽后的频率二次迹接到反向零碰撞历史。尚须构造权、证明左端移槽并核对原空间。②至⑥各项未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5245 项任务），核对 13 个锁定 Git 依赖，通过 569 个物理命题检查和 1 个端面算例。新增检查展开体积、两槽动量符号、反向分支和时间指示函数，核对实际序列的频率积分结论。主检出分三组内核重放本轮 15 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1612 项输入摘要均为 `e678fe8af84ed52433a0c95715288e3cc9030fc36962198603cd9ff8f3c4381a`，1608 个包对象摘要均为 `20caed72886219008d34baf5a749e2ba2d5a83ab40e23415d5a437bc32dc7973`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `b8efe68d4028fc50db80e245d6bbd654a440ed7b5bef275bbe2f4a3dc96d27d5`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1592 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5503 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 34 项执行 `#print axioms`，输出摘要为 `d777badd55fc7f430681b5a145a2f06f436ddae48c0a0651900c5f313a47be41`，合并逐项摘要为 `c0873abf002d916ba8fd4fbb79ed4f74d29c4d4f315676139338bb76fc274a42`。两处均重新联合审计全部 5537 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 的时间权与谐源

- 目标为 (116) 调用的 (113) 后的谐源极限。
- 上轮已证从二次迹到反向累积。本轮须消去傅里叶恒等式前提并接回时间积分。
- 按原文在负轴作光滑截断，保留正半轴的整个原始尾积分。
- 同一权用于 (112)、谐源及 (116)。频率为角频率，须核对换元的雅可比。
- 逐板交换积分，保留原热源、时间、两槽反演和体积归一化。
- 代回后，(112) 一般测试左端已等于原时间测试对 $h_n-h_0$ 的积分加 $o(1)$。这一步对每个原测试成立，尚未给出 (112) 右端和 (116)。②至⑥各项未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5260 项任务），核对 13 个锁定 Git 依赖，通过 572 个物理命题检查和 1 个端面算例。新增检查展开角频率反演、谐源的 Gibbs 积分与体积、真实路径观测和 (106) 的原时间上限。主检出分三组内核重放本轮 15 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1627 项输入摘要均为 `19926bc6c4ec35fc1d9d0ea1f4e381674663bb8f1ca75170169a7add9afe46fc`，1623 个包对象摘要均为 `8eb117d4660c0edcd351665abb7aa9933bbd418cb837caac9683e43017d55a1c`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `69dcd0120647d2f16aba534840ba850aebf9e85784904236eb237b08152cd4ad`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1607 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5537 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 27 项执行 `#print axioms`，输出摘要为 `52da7b633dd1df494942f50fd631e115dae90fcc3e4501a36a5b31df1acc0b94`，合并逐项摘要为 `a0de8c83c01bea13883b46fdd9cd9ebb361cc171f3ac65c1f1a373d650edd683`。两处均重新联合审计全部 5564 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (112) 的两次 Duhamel 展开

- 目标为一般测试和端面测试共用的 (112)，下游用于 (116) 和净热匹配。
- 上轮已识别一般测试的左端，右端还缺真实与谐传播之差的精确展开。
- 按原文在谐传播的多项式上核对生成元差，沿剩余真实时间对源配对求导。
- 第二次应用必须覆盖第一次力作用后的完整多项式，保留真实末槽。
- 逐板做有限时恒等式，频率积分、半轴和归一化须单独核对。
- 代回后，[两类输入的逐时等式](../../lean/SlabHeat3D/PhysicalSourceDuhamel.lean)已无生成元、求导、第二次展开或末槽移位前提。还缺[频率分解和截断](GROWING_CUMULANTS.md#r13-两次时域展开)。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5274 项任务），核对 13 个锁定 Git 依赖，通过 575 个物理命题检查和 1 个端面算例。新增检查展开任意阶生成元的漂移符号，并分别对端面与波包代入原路径、真实 Gibbs 律、体积分母和末槽时间。主检出分三组内核重放本轮 14 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1641 项输入摘要均为 `b2849156d49f64186d54e5761673a5b6a384fd233c65885e8d4f0a244230c78a`，1637 个包对象摘要均为 `4fba12609ad8b9fbaf6d1e3cdf781c8b77495b38ebffa9113705e4aadce63d2c`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `540245a0b1c80a58c055145b4e6916545bccfe7aecc8dba156bb9c00e1d0b4fe`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1622 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5564 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 31 项执行 `#print axioms`，输出摘要为 `fbd5c51f05dca320bac3bfbaed16a36bb383ca597042f5447b0b702c68f251de`，合并逐项摘要为 `acb53bdca14db3cceb2fda6505cf0d9c4bcfc8d008a7dde445c45e3d61897363`。两处均重新联合审计全部 5595 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (112) 的时间换元和频率分离

- 目标为 (116) 与端面净热实际使用的 (112)。
- 原关口是逐时展开与右端独立时间积分之间的等式。
- 对原配对做时间换元，利用反演后的支撑处理合成时间超出截断的区域。
- 必须保留真实末槽，并追踪 (110)–(111) 定义、端面半轴和一般测试外因子。
- 此处只需逐板绝对可积，尺寸极限及返回估计另计。
- 代回后，一般测试已得原频率等式和 $h_n-h_0$ 时间配对。端面已消去时间交换与半轴截断前提，仍需 (88) 的密度和原记录窗识别。两类输入都未消去一次项或低阶投影。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5291 项任务），核对 13 个锁定 Git 依赖，通过 577 个物理命题检查和 1 个端面算例。新增检查将两类输入、第二次力积分和真实源展开到原时间域，核对相位、体积与外因子。端面检查保留 (88) 中待证的可积反演。主检出分三组内核重放本轮 17 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1658 项输入摘要均为 `56c38ce5f3e9d91ccd2ecc081907597bdcb44f9f9a3a84a1851de301ca149ad5`，1654 个包对象摘要均为 `932ad9b9c66b008a548ceba57e0d63553f5450b3b955c53e861aaf50f1b9ebbf`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `f3b638469911ac5c711ebd29e01b1622059d5e8076c8a9f5afc48d5ff6aada5c`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1636 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5595 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 40 项执行 `#print axioms`，输出摘要为 `ac528637d2927ce10fb6861bf5afa0f5382bebbd86c943f3df442f9257033a7a`，合并逐项摘要为 `ce3eb5831e5ffbe1900bf772dcd6e1030c956280bda20d4963f8877352c6f264`。两处均重新联合审计全部 5635 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R11 (88) 与端面频率反演

- 目标为 R13 (112) 和 (117) 所用的同一个端面密度。
- 原关口是从实际记录权构造反演，并在允许的尺寸序列上证明一致三次衰减。
- 保留零附近的仿射段和固定负轴光滑截断，以分部积分计算三阶分布导数的各项。
- 将密度、绝对可积性与反演代回端面半轴公式。原记录窗与投影估计另行核对。
- 只需纸面参数范围的统一界，不改原角频率或截断。
- 代回后，端面 (112) 已消去密度与反演前提，左端乘 $N$ 已按 R1 的相关函数定义识别为 $L_{\rm mid}$。两类 (112) 都还含一次力项和完整 $D_F$。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5305 项任务），核对 13 个锁定 Git 依赖，通过 580 个物理命题检查和 1 个端面算例。新增检查核对 (88) 的原记录权、统一常数与角频率符号，并将中窗展开到原积分端点、两种初态、面积、半轴输入和真实末槽。主检出分三组内核重放本轮 14 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1672 项输入摘要均为 `ebb26108828c36fcffdc5b216dc485adfd7a86361cc397dc00d7ae3346d9f060`，1668 个包对象摘要均为 `1e38106a027106742b2554732349b7b57ec660c26286cbff29595afe5a30d961`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `d5fb4a942a6853496c0c6b09e60cdb317e615bc904dda8301b4326e0bb24e2ef`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1653 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5635 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 41 项执行 `#print axioms`，输出摘要为 `d6cfdebe95fe5c18042f08a8196e18c6a3f399a54e21a9fb8c4f4921dc899d93`，合并逐项摘要为 `308719c034b21dfec07def2780ea81809898d74f73a720a4e535fe39fa95169b`。两处均重新联合审计全部 5676 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (114) 中两类输入的频率小量

- 目标是按 (114) 消去 (112) 中的一次力项，供 (116)、(117) 使用。
- 本轮关口是原矩阵的对角收缩 $d_{Fi}$，两类输入共用谐反演导数。
- 端面按 R8 (68) 后的论证保留零频消失，一般测试按 R13 第三节保留两个端点。
- 代入 (114) 后还需真实动量分部、(84) 与两条腿的求和。常数须独立于尺寸、频率和格点。
- 同时沿原式证明端面矩阵的归一化时间积分和右端频率平均，保留两种外因子。
- 两种对角界、(44) 所需积分及右端平均已证。尚未得到真实逐时界，故仍保留 (112) 的一次力项。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5317 项任务），核对 13 个锁定 Git 依赖，通过 584 个物理命题检查和 1 个端面算例。新增检查按原时间积分读取两种物理导数，核对原包络的尺寸量词、两端输入列、体积分母和两个频率外因子。主检出分三组内核重放本轮 12 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1684 项输入摘要均为 `8769a326ebd154ea2c7e8fd5f0e045425e2ac261ad46a6e903b064d24fe76dae`，1680 个包对象摘要均为 `0cf1cbbd37e2d056f81f88a860223c8dece7af0a8c2c94fa098408b066228bc5`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `6fc1f4bcb17c0ce411f94363e24cc2534b0ee695b3b00efc9ee923ae472eab20`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1667 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5676 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 33 项执行 `#print axioms`，输出摘要为 `bfffb28cd91777eb548bff2ec87e0b597938242dba6ed4f388c58e3336cd1db3`，合并逐项摘要为 `3ad7e158ec9ffd2b4e726127ccafc311769ccce675fe95b7e52cca316ab598d6`。两处均重新联合审计全部 5709 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (114) 中的真实端面配对

- 目标为 (112) 中同一个一次力项，供 (116)、(117) 消去。
- 原关口是把真实 Gibbs 配对逐时归到含端面矩阵平方的界。
- 按 R13 第三节分部两次，保留谐 Wick 常数、真实期望、两端符号和原体积分母。
- 二次项须接上已证的对角界，四次项须接 R10 (84) 的协方差差。
- 仅展开原式实际取走的两条腿。
- 已用 R7 (58) 接通 (84) 所需的协方差差，证明两类 (114)。[代回 (112)](GROWING_CUMULANTS.md#r13-一次力项消去) 后分别剩 $N\epsilon^2$ 和 $n\epsilon^2$ 乘完整二次返回的频率积分，加 $o(1)$。(115) 尚未代入。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5341 项任务），核对 13 个锁定 Git 依赖，通过 589 个物理命题检查和 1 个端面算例。新增检查展开两种原输入、真实初态、体积分母及剩余的完整二次返回，并核对 (84) 所需的双线性界。主检出分三组内核重放本轮 24 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1708 项输入摘要均为 `5eef1ee83a5426cc53886bc9f8573ddbbc4ea74ca61d89d42f965db4683ddc7f`，1704 个包对象摘要均为 `64bb49b802d74ddbc16fe7be02985986e8256cf813eceabe3fdc6335ff56b30d`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `3a01ca081362873063392bb5ad7ca3f5133a6202eed09c39b6685141795025f4`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1679 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5709 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 73 项执行 `#print axioms`，输出摘要为 `cb611fa7854060d1f6deb89804a97cf38bf66e2301b01d9deced40100db51c5d`，合并逐项摘要为 `21fd733274a930f79ae03e975a74a011c8c0eaebfbf1e9233539b0852e211a25`。两处均重新联合审计全部 5782 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (115) 的二次投影

- 目标为两类 (112) 留下的完整返回在 (115) 中的谐二次投影。
- 原关口是 [R12 第三节](../rounds/ROUND12_TRUE_QUADRATIC.md#L73-L85) 两种输入的实际收缩。
- 从原扰动和谐传播提取二次输出，保留原矩阵行及自洽协方差。
- 供 (115) 第一项时间估计及后续短时符号使用，真实源和频率平均仍须接合。
- 只处理该投影所需的 Wick 运算和实际积分。
- [代回结果](GROWING_CUMULANTS.md#r13-二次输入的返回)已覆盖端面和一般测试。二次输入的二次输出按 (102) 与原 $S_\eta$ 配对后为频率积分中的 $o(1)$。四次输入的二次输出仍待提取，完整 $D_F$ 的其他投影也保留。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5360 项任务），核对 13 个锁定 Git 依赖，通过 594 个物理命题检查和 1 个端面算例。新增检查从完整返回读二次输入的投影，核对位置协方差的初始列、时间导数、长段界、真实配对及两种原输入的绝对积分极限。主检出分三组内核重放本轮 19 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1727 项输入摘要均为 `5cde686687566adffda5ff5fdb21f666181f609dce58d968cbd5f47b60c4032d`，1723 个包对象摘要均为 `e5d063eaaef6476d3cc7ea27a9064ea2344bb975746ec849a4ff3509e55577f7`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `868c1afb9265ae3a2054ca1d1636c48cfe4ba1e5a351c7f29b5855d64267a913`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1703 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5782 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 65 项执行 `#print axioms`，输出摘要为 `361186bbdad9afdd69befb6237276cb67f245029d309da82b34a765d94a19e56`，合并逐项摘要为 `ca25224bf123a8240e575e965b439fa9ef20f72abe57f29f794f479cfe6143f1`。两处均重新联合审计全部 5847 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (115) 的四次输入

- 目标是两种原测试的完整谐二次投影，供 (116) 和 (117) 使用。
- 当前缺口为 R12 第三节中四次输入产生的二次输出。
- 识别上轮保留的真实余项，接谐传播、动量微分和两次跨槽收缩。
- 确定原矩阵行、符号和重数后，还需可积时间界与短时极限。
- 保留完整外层扰动、所有二次测试和原时间积分。
- 代回结果见[完整投影](../../lean/SlabHeat3D/FourthIntegrated.lean)、[逐元积](../../lean/SlabHeat3D/FourthBlock.lean)与[两种原测试](../../lean/SlabHeat3D/FourthReduction.lean)。两种密度下，完整投影与四次输入矩阵之差同 $S_\eta$ 配对的频率绝对积分趋零。尚未给出剩余矩阵的极限。②至⑥各行未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5376 项任务），核对 13 个锁定 Git 依赖，通过 599 个物理命题检查和 1 个端面算例。新增检查展开三项逐元积、两部分合成的完整投影和真实源配对，并对端面与一般测试分别核对原始积分、时间窗和差值的绝对积分极限。主检出分三组内核重放本轮 16 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1743 项输入摘要均为 `5b19d6593ee107d6eef4e45311a382a97d16aab80270b0f4558a858a72672a5c`，1739 个包对象摘要均为 `089d2dc7805032e36d40bb1f71fa40cc433206ac0f1525284c3afacd8e6fe5be`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `34aae271ff09a290a2aa932764c83d5161c3ede3ab8b3eda8f7277851d569dff`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1722 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5847 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 67 项执行 `#print axioms`，输出摘要为 `93b674b076b143d7266694165395a1c9697528d603f51ec1bc3ad075d3efacb5`，合并逐项摘要为 `b4d114825239ad3ca8ebeba0df280530e0f9d42e43981f98047f0bcd741e09f8`。两处均重新联合审计全部 5914 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (115) 的整块矩阵时间尾

- 目标为两种原测试只需保留固定短时间的四次输入。
- 当前关口是 R12 第三节的整块算子范数及截断尾界。
- 对三个逐元积接 (83)，另两条腿用行列平方和，再接余行并对称化。
- (115) 还需原温差源配对和短时识别。
- 保留原穿越窗、频率相位和板宽条件。
- 代回后，[端面](../../lean/SlabHeat3D/FaceShortReturn.lean)与[一般测试](../../lean/SlabHeat3D/PacketShortReturn.lean)都可只保留固定短时的四次输入。完整和截断两侧各自可积，按原极限次序其频率绝对误差趋零。时间尾这一步已证，短时识别仍待证。②至⑥各行未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5393 项任务），核对 13 个锁定 Git 依赖，通过 603 个物理命题检查和 1 个端面算例。新增检查展开尺寸一致的矩阵界、时间尾、真实源的两侧积分，并对端面与一般测试分别核对原输入和截断次序。主检出分三组内核重放本轮 17 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1760 项输入摘要均为 `49579e88b97cedc35acfd2386ca75168871045696f354af613a98cdf1c2e6ddf`，1756 个包对象摘要均为 `bf513d701f2e898d8bcaa9caebc731a9b090f3e9e9da467a85346c7519fbea3e`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `2a5c36b297f20d40eda600f570acc8a0ad6f4e10506d886bfe0c0dbad0167a36`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1738 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5914 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 54 项执行 `#print axioms`，输出摘要为 `38a9f6d8374c5d6e63cd8e0e005c8c17adbed3954b134226f2772032c65097e0`，合并逐项摘要为 `6e3eca32bb4f5ea79cdf2e84e60f4b1c6ffccbbb77193ba9309e95d785a11756`。两处均重新联合审计全部 5968 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (115) 的短时行替换

- 目标是固定短时二次输出在原配对中的冻结极限。
- 原关口是 (113) 的归一化 HS 误差经过两次收缩后仍可控。
- 按 R9 第三节逐腿替换，误差腿用 HS，其余用整块算子界。
- 接到原端面与一般测试，保留尚未支付的冻结和极化步骤。
- 先固定短时与频率，保留原体积、相位和尺寸极限次序。
- 代回上轮 $P_L$ 后，对每个固定 $\eta$，可将其被测矩阵替换为裸周期传播下的 Fejér 输入输出，仍在原 Gibbs 下用全时钟 $S_\eta$ 配对。还没有把这一步移入频率积分。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5409 项任务），核对 13 个锁定 Git 依赖，通过 606 个物理命题检查和 1 个端面算例。新增检查核对原板行矩阵恒等式，并分别展开端面和一般测试的短时相位、原源时钟、真实 Gibbs、动量反转及两处体积归一化。主检出分三组内核重放本轮 16 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1776 项输入摘要均为 `b27a4bc47fbdbf8be461d25397498c6c0bc1b95f41fc9b33ea4459010aa16da3`，1772 个包对象摘要均为 `9597a2c6bbca1574e4c166593290408c5728c2f5d34108de27a413381c5e1658`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `37607d7ba81d1fecf0cf8922b4ad9e29fb550b240657ceb52ce08aff4c0f60d1`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1755 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 5968 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 59 项执行 `#print axioms`，输出摘要为 `e83b6ad26f6a97d679f6c7fc6d644131a2e375a3363db554bd94f86ba360ecbe`，合并逐项摘要为 `f3ed2cb0e2b9c651dabfc3841bfa97e8ba270907235bb6de8d1eaf27fae2dc8b`。两处均重新联合审计全部 6027 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (115) 的有限平移

- 目标是原二次投影在真实源下的碰撞符号。
- 原关口是裸周期输出仍含非有限平移的乘子。
- 按 R9 第三节用同尺寸有限平移替换整块矩阵，保留短时积分。
- 调用上轮的两种原配对，再向冻结及 (77)–(80) 传递。
- 逼近先固定短时和输入多项式，控制尺寸一致的误差，保留后续极限次序。
- 代回后，两种原配对中的短时 Hessian 都可换成同一慢位置计算的有限多项式量子化。误差逐频率消失。仍需撤去符号近似并识别对角项。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5420 项任务），核对 13 个锁定 Git 依赖，通过 611 个物理命题检查和 1 个端面算例。新增检查核对有限近似的存在性、周期位移重合、波数卷积，并分别展开端面和一般测试的冻结符号权重、原时钟、内相位、动量反转和两处体积归一化。主检出分三组内核重放本轮 11 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1787 项输入摘要均为 `fe11672e8946ce8a3a4066f81ae06b3e4e4f501a38f82f4850a472196038d738`，1783 个包对象摘要均为 `8813929a1a86aa986f39474a7bc32461e3aa2b317e4b15ff9a9f659271c95dc4`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `f6cf0c7b5bfc7de65f09b642da65ec4aa159443129275e8255faedcd05876585`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1771 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6027 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 45 项执行 `#print axioms`，输出摘要为 `edd3d0b48456bea6e4b3fa2db0abd9329645e0b9c44f7c538a7ed97aec9ff429`，合并逐项摘要为 `778052e4ea79ff56fd03381fab7a46302931be90f5dcefe8df307f93242ece9f`。两处均重新联合审计全部 6072 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R9 (77) 的冻结符号

- 目标是 (115) 的两种原短时配对所需的对角碰撞符号。
- 原关口是冻结矩阵仍使用有限平移乘子，两个极化的读数尚未接合。
- 按 (77) 撤去裸乘子近似，核对反演与二次配对半因子。
- 代入上轮的冻结多项式，保留真实源与后续 Wick 配对义务。
- 固定频率、短时和输入近似阶，保留尺寸在先及未付的强误差。
- 本轮只改变①。[两种原输入](../../lean/SlabHeat3D/BareShortReturn.lean)均已接到[同一个多项式的两种配对](../../lean/SlabHeat3D/BareReturnLimit.lean)。[计算与量词](GROWING_CUMULANTS.md#r9-冻结二次配对)保留先取尺寸极限、再撤裸乘子误差。还缺输入极限和真实谐力配对，(77)、(80)、(115) 均未闭合。②至⑥及⑥.1至⑥.7均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5436 项任务），核对 13 个锁定 Git 依赖，通过 616 个物理命题检查和 1 个端面算例。新增检查展开有限板二次 Wick 配对、全波数反演和两支矩阵迹，分别核对两种输入中同一多项式的符号误差、周期配对、真实源、时钟和体积。主检出分三组内核重放本轮 16 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1803 项输入摘要均为 `c1b99f1f4b31758ceee0de6484d1ae2b132587526bc0bb0975ff24ff5ecaf1d9`，1799 个包对象摘要均为 `8ba8154309dfbbf9acb08d2e05aff1b553b80d75ad472b38eee96b3a05b5a7a5`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `cdb86049ed143dabb6ded6fb736b46574b44472265c428518b893f1a208d1db2`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1782 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6072 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 73 项执行 `#print axioms`，输出摘要为 `48edad4af638dd489bbdb3560622ccc46f7b5f68cb1f669dcd0a63f7af567851`，合并逐项摘要为 `ce293fb92c6fa2068a76179e8526b1e2aec291b49932f12d119644cb3d98f335`。两处均重新联合审计全部 6145 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R13 (115) 的原射线输入

- 目标是固定短时、频率下把 (77) 的冻结读数接回两种原输入。
- 原关口是输出仍依赖输入 Fejér 阶，逐测试弱收敛不足。
- 将 (113) 的有界逼近传过整块收缩、时间积分和极化。
- 接回真实源所用的同一多项式，保留后续谐力与 (80) 的误差义务。
- 仅取固定短时，误差对近似阶趋零，尺寸在先。
- 代回后，[两种原输入](../../lean/SlabHeat3D/RayShortReturn.lean)共用[尺寸先行的近似结论](../../lean/SlabHeat3D/RayReturnLimit.lean)。固定短时的输入阶已撤去，[交叉收缩](../../lean/SlabHeat3D/RaySelfPair.lean)的符号积分为零。尚缺原谐力与冻结矩阵的识别，(77)、(80)、(115) 均未闭合。②至⑥及⑥.1至⑥.7均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5449 项任务），核对 13 个锁定 Git 依赖，通过 620 个物理命题检查和 1 个端面算例。新增检查展开交叉符号的全波数反演、波数强极限与周期配对的两层极限，分别核对原端面和波包输入的矩阵均方误差、正支积分及真实源的时钟、动量反转和体积。主检出分三组内核重放本轮 13 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1816 项输入摘要均为 `6292ba4233b63aa962a0b6a272a0aa52bd74519442f70ba22aae261eef0db7f9`，1812 个包对象摘要均为 `f5db68d8d8632e7f1001064243cd057777a30eea6d8fc1dcf31d96a1177e3876`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `63c4a49d9dffba804b81df65de13717aaf3c93ef132865407c59e4eba03c2b43`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1798 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6145 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 41 项执行 `#print axioms`，输出摘要为 `87265bbbd8d75c39a97e4b76afe33e442a8317db9175ab4e99451b3cb256fab5`，合并逐项摘要为 `fa2b3d9e776c1553c5a289a4b5de08019362a2ea521ae520c4508d1b61581716`。两处均重新联合审计全部 6186 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R9 (77) 的裸周期力

- 目标是 (115) 第二项调用的原谐配对。
- 原关口是已证交叉符号积分为零，未接回有限周期板的力。
- 按第三节在能量坐标消去内部收缩，再核对无浴传播。
- 接回 (77) 的输入，保留第二次力、每格点二次配对和极限义务。
- 只用裸方差和原位移反演，不引入原板热浴。
- 代回后，[原谐力配对](../../lean/SlabHeat3D/BareFinitePair.lean)在每个尺寸上就是已有周期输出矩阵的配对，[积分后](../../lean/SlabHeat3D/BareIntegratedPair.lean)仍成立。固定位置的尺寸极限及其向原射线的推广尚未接完，(77)、(80)、(115) 均未闭合。②至⑥及⑥.1至⑥.7均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5467 项任务），核对 13 个锁定 Git 依赖，通过 625 个物理命题检查和 1 个端面算例。新增检查核对有限板内部收缩和裸方差、纯四次对称张量、无浴传播、两次物理动量微分、每格点双线性配对与固定短时的多项式等式。主检出分三组内核重放本轮 18 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1834 项输入摘要均为 `6791ada2b605a2ebf08ff70264bf4e7dce622490eb4745cc6f36f56030549ce3`，1830 个包对象摘要均为 `85b20e6cd1f8c89920dbbd9da149cb7b7e9bacb1691f3f90078d616e42a1c100`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `284f528eefb06eb5a33abcf5221437fbee7f2235b5faa47da30c1241b1ad1093`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1811 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6186 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 72 项执行 `#print axioms`，输出摘要为 `df71a0e5e05cb6d4fcc4041c61a1cf5c175b90e6cf10d0406026ab050afa6ce8`，合并逐项摘要为 `1c8ef59d8f25dd75c332628363d532d33464002df08b6596256b59ae1fb814f1`。两处均重新联合审计全部 6258 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R9 (77) 的尺寸极限与 (78) 的谐不变性

- 目标是 (115) 第二项需要的原射线对角符号。
- 原关口是有限周期板的谐力配对尚未接到连续波数积分。
- 按 R9 第三、五节使用同一组有限平移、Parseval 和双侧逼近误差。
- [尺寸极限和原输入](GROWING_CUMULANTS.md#r9-力配对的尺寸极限)给出逐时和固定短时积分公式。实际使用时取此前的短时长度 shiftSpan，包括零长度。
- 先取尺寸极限，再撤输入近似。测试仍为三角多项式，衰减估计须在无限体中证明。
- 代回后已识别 (77) 的正支积分，且 (78) 中 $L_0Q_h$ 项已严格消失。高斯分部、端点、(79)–(80) 与 (115) 的其余步骤未闭合。②至⑥及⑥.1至⑥.7均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5479 项任务），核对 13 个锁定 Git 依赖，通过 629 个物理命题检查和 1 个端面算例。新增检查展开原物理力与每格点体积、端面和波包输入的两层极限、谐流导数与逐初态不变性。主检出分两组内核重放本轮 12 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1846 项输入摘要均为 `4878e86c4cda36be1ed82a2aafc7214b1fec497bd07841295fde29f54fe6ccde`，1842 个包对象摘要均为 `e0da8c5909c3627bca6c4b896608a2aee4ffa463e8abd94ee17ec2c0c8f9f743`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `56ad29511825bb037c016fdc7526143c820d3124bc34731cc7d92f2d6e5e402d`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1829 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6258 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 31 项执行 `#print axioms`，输出摘要为 `63f5dc6c9585f2fee243f4690bf030386232ef6b89584cc22fe849ba4cb2fd32`，合并逐项摘要为 `afb8c9d78a558febc26482e72c00e75834e639acd4fe5ee3a70c6d79955cd479`。两处均重新联合审计全部 6289 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R9 (78) 的有限板分部与积分代回

- 目标是 R13 (115) 第二项中两类输入共同需要的短时对角符号。
- 原关口是 (77) 的两次力作用尚未分成力配对和时间导数。
- 按 R9 第五节做动量分部，以裸谐反对称性转移导数，用联合反演消去下端点。
- [有限板恒等式和两类输入](GROWING_CUMULANTS.md#r9-有限板分部和零端点)在固定短时长度（含零）接回 (77)。上端点仍在，且取正号。
- 对原射线只对带号和取了两层极限。单项的无限体界、长时极限、一般测试和 (115) 的其余适配仍缺。
- 代回后已去掉第二次力作用和零端点。下一处是上端点中 $Q_hD_4$ 的四阶投影。②至⑥及⑥.1至⑥.7均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5494 项任务），核对 13 个锁定 Git 依赖，通过 634 个物理命题检查和 1 个端面算例。新增检查核对四次 Wick 扣项和导数、每格点分部的符号、零端点和固定短时积分、端面与波包输入的带号和极限。主检出分两组内核重放本轮 15 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1861 项输入摘要均为 `0ab131d7252cdfccdce885b34dc3ac488c67f0509aed4c232f7c92771a8f426f`，1857 个包对象摘要均为 `81f72d4e2461a6784d45c8b4fb47872c22a844a6607dd709272a4ee310ef0fd2`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `196c957b045ada585d349f396d065c56cd6cdc1f08f3323f08b7b042ff62c76a`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1841 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6289 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 67 项执行 `#print axioms`，输出摘要为 `ecdb327c18e90b7e720eb95d07960d27ead15a8ab5d887fce0b920234ff45c64`，合并逐项摘要为 `5ee8597dc5dfcc4a048a18835406da1e94840450499cdda05efac45137b4e27d`。两处均重新联合审计全部 6356 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R9 上端点的四阶投影及两类收缩

- 目标是 R13 (115) 所需的 (80)，其中 (79) 要分别控制力配对和上端点。
- 原关口是 (78) 中 $Q_hD_4$ 仍与传播后的四次力直接配对，两项尚无各自的空间表达式。
- 按原文在两因子间做一次收缩，再对两个纯四次行做 6 型、18 型收缩。
- [实际配对与位移和](GROWING_CUMULANTS.md#r9-上端点四阶投影和两类收缩)保留两类原射线、同一个冻结位置、双线性符号及每格点归一化。
- 对上端点只需在传播后的四阶测试中验证投影等式。没有把投影写成全多项式的逐点等式，也没有假定有限周期板的长时衰减。
- 代回后，(78) 的两项都已化为同一位移的显式乘积之和。还需分别取尺寸极限并证明 (79)。②至⑥及⑥.1至⑥.7均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5505 项任务），核对 13 个锁定 Git 依赖，通过 639 个物理命题检查和 1 个端面算例。新增检查展开实际上端点的投影系数、6 型和 18 型收缩的反波数与每格点体积、短时积分及两类原输入的带号和极限。首次完整检查中，算例辅助定义缺少 noncomputable 标记。补上后两处完整检查均通过。主检出内核重放本轮 11 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1872 项输入摘要均为 `725eb7473cf540fcdbd281d296dd9b882a74d8c3c2429361c14fe28f8b5702ae`，1868 个包对象摘要均为 `79c9d1102f7ddcff21010cf8a5347147aa0a281226d505d011870f45a8e6fd6b`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `589ce17fdf87fade872688409b243e4ac60f7f54eaa15ad5a3f6764d14050942`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1856 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6356 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 71 项执行 `#print axioms`，输出摘要为 `24091e6513d7156f450c6b3f59aba6c5953c7de8dd28fd522d94b2c754b622c6`，合并逐项摘要为 `378bae4565114c1c95da5a42387013a057b227ed0d988a07b429404d7552caf7`。两处均重新联合审计全部 6427 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R9 两个配对各自的无限体极限

- 目标是按 R9 (78)–(80) 证明 R13 (115) 所用的强替换。
- 原关口是有限板上已有两种位移和，但只识别了带号组合的极限。(79) 要分别估计两项。
- 对四条线使用同一位移。先用有限平移及平方和比较取尺寸极限，再在冻结位置撤去输入近似。固定区间积分依次通过这两层极限。
- [代回端面和反射波包](../../lean/SlabHeat3D/BareVolumeRead.lean)后，两个配对共用选在测试之前的满测位置集。保留每格点归一化、反波数和上端点正号。
- 现有控制可依赖短时长度。一般 $L^2$ 测试、无限时间衰减及碰撞形式仍待证。
- (78) 的积分式已在无限体中对每个多项式测试成立，可逐项进入 (79)。②至⑥及⑥.1至⑥.7均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5514 项任务），核对 13 个锁定 Git 依赖，通过 642 个物理命题检查和 1 个端面算例。新增检查展开同位移四系数之和，核对两类原输入的分别极限、固定区间积分、零端点和带号恒等式。主检出内核重放本轮 9 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1881 项输入摘要均为 `2c628558e0481968d1fabf996293162e7cba2a6d1b32e79c495214c7bba964c3`，1877 个包对象摘要均为 `6bff7af67e4543f5b6eb4271a01840003f5e18b1be4259d292a039155fa6fd8f`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `ab59d23202f4b47e62fac8ef866e95f2d60393d27369d32fb7f062d1817471c6`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1867 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6427 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 39 项执行 `#print axioms`，输出摘要为 `241d5d920315fed53032b56b596edc29924a2f146ddad572f586e0ff88532c43`，合并逐项摘要为 `93a18e1f1ccb15fc8d70ab090e9f315fc10af59b7d0d5d00cf44e24963e671ee`。两处均重新联合审计全部 6466 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R9 两个衰减界和半轴积分误差

- 目标是 R13 (115) 所需的 R9 (80)，须有对单位球测试一致的误差。
- 原关口是 (78) 已在无限体中逐项成立，但只能控制固定时间区间。
- 对实际位置线的两个时间符号应用 R4 (35)，按 R9 分配 6 型和 18 型的最大元与平方和。
- [(79) 的两个界](../../lean/SlabHeat3D/BarePairDecay.lean)均适用于任意 $L^2$ 波数切片。钉扎参数固定后，常数与时间、位置和两个输入无关。
- [代回两类原射线](../../lean/SlabHeat3D/BareRayTail.lean)时仍对多项式测试积分。没有对有限周期板使用无限时间衰减。
- 代回后，长端点和积分尾都已付清。还须识别半轴项为碰撞形式，推广测试并取对偶。②至⑥及⑥.1至⑥.7均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5526 项任务），核对 13 个锁定 Git 依赖，通过 646 个物理命题检查和 1 个端面算例。新增检查展开位置线的两份逆频率、无限格点衰减、任意两输入的 Haar 范数和两类原射线的半轴积分误差。主检出内核重放本轮 12 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1893 项输入摘要均为 `49460170e12946f2233d6bf4bd23fe966b3dd5b21f494a463ce9edcbdc713ad6`，1889 个包对象摘要均为 `9f169506e83c95c1aad6121e4e0f46bdb5df310aa7189643d91c0c0f2e3d095f`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `f5cdea19f86b5a097d61d5867027f9c5756f03d9b1ca7339857ae3ae80b78fc0`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1876 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6466 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 39 项执行 `#print axioms`，输出摘要为 `5c667ee038d9e459bd3579dc7a88cff8aa83befbcde19ff3057003d3ef850ec0`，合并逐项摘要为 `146690284e2cbb3e62ae79c23d23861ed7205c7661e28adfc923da00b2691091`。两处均重新联合审计全部 6505 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R9 碰撞形式和对角强估计

- 目标是 R13 (115) 在冻结后对端面和反射波包共同调用的 R9 (80)。
- 原关口是 (79) 已控制长端点和积分尾，半轴力配对尚未识别，积分误差只对多项式测试成立。
- 按 R9 重用 R6 的四腿对称化、正宽余弦积分和正则面撤宽。无 $\Theta$ 时两槽符号相反，半轴项系数为 $+9\pi/16$。
- 由单腿边际界证明原形式有界。以 (79) 和该有界性撤去 Fejér 输入近似，按原归一化构造[有界碰撞算子](../../lean/SlabHeat3D/BareCollisionOperator.lean)，再取测试单位球对偶。
- [强估计](../../lean/SlabHeat3D/BareStrongRead.lean)对每个固定截断和几乎每个位置成立，常数先于截断及两种输入选择。没有假设共同覆盖所有实截断的满测集。
- 代回后，R13 (115) 所需的冻结对角极限已识别为 $-A_3 f$。位置和逐板接合、非对角极化、镜像与频率积分仍待证。②至⑥及⑥.1至⑥.7均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5547 项任务），核对 13 个锁定 Git 依赖，通过 649 个物理命题检查和 1 个端面算例。新增检查展开正号四腿余弦公式、半轴积分的正则面归一化，以及同一个有界算子在全部波数测试上的识别和对两类原射线的 (80)。主检出内核重放本轮 21 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1914 项输入摘要均为 `f82f5ff992281fa9df13007fd5b7eacf3e94b98580b23644ad594ed66ded39be`，1910 个包对象摘要均为 `d9cea9771048d69fc0e759516e8de739b3eb670de4910bb31924bf4254a8f5b0`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `d6bb189d8893b403dac5c559595bb41f035185e2edbaacfe75de8b0815a73bc6`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1888 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6505 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 77 项执行 `#print axioms`，输出摘要为 `22e0efd761d6ad36475a9b6d88df0f76d65cab919f215c9e8e08dca5d5a86683`，合并逐项摘要为 `13a9a4e296abd7529aa49e0e989ab8c36f0b819308eab1b8ce3a1e200e3d6370`。两处均重新联合审计全部 6582 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R13 (115) 第二项的逐板对角替换与第三项的冻结方程

- 目标是将同一个预定 $A_3$ 用于原端面和反射波包的真实温差源配对。
- 原关口是 R9 (80) 只在波数切片上验证。R13 需要联合符号和原板配对。
- [位置积分](../../lean/SlabHeat3D/BarePositionRead.lean)保留同一常数和所有实短窗。联合代表逐位置等于原碰撞算子。
- [逐板代入](../../lean/SlabHeat3D/BareDiagonalReturn.lean)沿用原冻结矩阵和整个 $Bn$ 上的真实源，先取尺寸极限，再撤矩阵近似，最后撤短窗。
- [交换方程](../../lean/SlabHeat3D/BareFrozenCommutator.lean)已在同一近似的镜像奇符号上验证。尚须把逐板余项接到实际漂移，用真实详细平衡消去它。
- 代回 (115) 已分出负号对角项，固定频率下剩余配对仍显式保留。镜像、常数投影和频率支配未完成。②至⑥及⑥.1至⑥.7均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5558 项任务），核对 13 个锁定 Git 依赖，通过 652 个物理命题检查和 1 个端面算例。新增检查展开位置积分的同一常数、两种实际输入的逐板余项、截断顺序及冻结交换方程和分母下界。主检出内核重放本轮 11 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1925 项输入摘要均为 `dd09df7b8f0e39fccac4b91bb41cc2e48bea7ddaec8c514b8385bdeb52e52a30`，1921 个包对象摘要均为 `60d5517f824d51ac448cce57b6414e8f98e8789acd4406589d2f0c2850ccbbf4`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `17821984d98c73741b8e00391422c0a07d15d498764ed89bcfbe589f579fc2d6`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1909 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6582 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 39 项执行 `#print axioms`，输出摘要为 `0675178aac40b9b2d48fafa99453e8bfa3065c8cf994c3a81b09d2ee42e1a5bd`，合并逐项摘要为 `5d907f7005a6d4a7e904f920b22db8ea29305b9aa3457c67736df66ab058c62a`。两处均重新联合审计全部 6621 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R13 (115) 第三项的板漂移、时间端点和相位

- 目标是为 (116) 保留两类原射线、整个真实温差源时段与同一 $A_3$。
- 原关口是冻结交换方程只在符号上成立。逐板配对尚有 $E_{n,j}$。
- [逐板证明](../../lean/SlabHeat3D/PolarRemainderDrift.lean)将同一余项的对称镜像奇部逼近为 $C_n^TQ_n+Q_n C_n$，计入两块根矩阵与端阻尼。
- [原式调用](../../lean/SlabHeat3D/PolarWickBalance.lean)采用 R13 温差源版本的详细平衡，两个端点保留 $V^{-1}$。[端点和相位估计](../../lean/SlabHeat3D/PolarEndpointBound.lean)允许先固定近似再令尺寸增长。
- 只用了固定频率和每个固定近似自身的矩阵界。仍须用 (65)、(102) 控制非线性差，处理常数投影和频率积分。
- [代回两类短段](../../lean/SlabHeat3D/PolarPhysicalBalance.lean)后，负号对角项之外仅剩负号非线性差和任意小的误差。完整 (115) 尚未验证。②至⑥及⑥.1至⑥.7均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5578 项任务），核对 13 个锁定 Git 依赖，通过 655 个物理命题检查和 1 个端面算例。新增检查分别展开真实详细平衡的端点归一化和两种输入的逐板结论，保留固定近似、短窗次序及非线性项的符号。主检出分两组内核重放本轮 20 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1945 项输入摘要均为 `3732dc5e0219164b99642ca0320b09f6c9fa5e1bee269cbc550738f864c60364`，1941 个包对象摘要均为 `0623d26811656497ad3c0b61b441074af51327394914233275015a95a366e816`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `77feda293215c5ba004b5d1242acf0d923ab6f12016022aeb58e2813f0202c26`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1920 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6621 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 62 项执行 `#print axioms`，输出摘要为 `2e806ffc237043c21572a96c7fa2554e6cef4ec7d01c5df47006ffc3d69d8bc0`，合并逐项摘要为 `dc36a4d817e73287bee3f45d4e1c69a61439b6bdd04d1cb8d9541220bb36ca4c`。两处均重新联合审计全部 6683 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R8 (65) 在 R13 (115) 的实际调用

- 目标是消去两个原短段配对中的 $\epsilon[\mathcal B U_Q,S_\eta]$。
- 本轮关口是固定镜像奇近似下的 $\|\mathcal B U_Q\|_*\le C_{\nu,Q}$。常数须与板尺寸和小耦合无关。
- 按 R8 第二节从 R7 辅助梯度流的协方差界导出方差估计，追踪实际力的方向导数和中心。
- [真实力估计](../../lean/SlabHeat3D/TrueForcePower.lean)与 R12 (102) 共同给出 $O_{\nu,Q,B}(\epsilon)$，无需近似序列上的统一算子界。
- 只取真实 Gibbs 和原能量坐标，未调用相关随机方向次式。
- [代回两类输入](../../lean/SlabHeat3D/TrueForceRays.lean)并撤去短窗后，固定频率的四次输入返回只余负号碰撞项和趋零误差。尚须完成频率积分和原常数投影消去。②至⑥及⑥.1至⑥.7均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5589 项任务），核对 13 个锁定 Git 依赖，通过 658 个物理命题检查和 1 个端面算例。新增检查展开真实 Gibbs 的体积归一化、两类输入的全时钟配对及逐位置波数算子。主检出内核重放本轮 11 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1956 项输入摘要均为 `c30e4df80b32ea624e7e1f79a2565ad59555573e0286536d669b1a5425056627`，1952 个包对象摘要均为 `0864072418f0908b779357a11175b724d24cb55023e0bfb05dc7c76db64652a9`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `64a352130daf8b3042695f75067e42f5176186a40ce4c22de5ab07bcc1e8b640`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1940 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6683 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 30 项执行 `#print axioms`，输出摘要为 `fe4e6d8e6cd63d4e18bd0250570550ae91ab3570049ebbf6ffd5c3f86a59f962`，合并逐项摘要为 `26e142300d1d97f9880ab42aa08bb9166cdc5874d2d0564c62ccd9b1d7ab58d9`。两处均重新联合审计全部 6713 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R13 (115) 的频率积分

- 目标是按 (115) 识别两类输入的完整二次投影，供 (116)、(117) 调用。
- 原关口是四次输入已逐频率识别，尚须在原权下积分并接上二次输入。
- 按原文先证明碰撞读数的可测性和逐板一致界，再作积分支配。
- 端面保留移动权，反射波包使用 Schwartz 权，误差须趋零。
- 不假设频率上一致收敛，不更改原源、碰撞算子或穿越时钟。
- 代回结果是两类原输入均已满足 (115)。在 (112) 中尚须消去谐常数投影，识别其余配对并作 (116)、(117) 所需的核计算。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5597 项任务），核对 13 个锁定 Git 依赖，通过 660 个物理命题检查和 1 个端面算例。新增检查展开两类输入的完整投影、真实 Gibbs 配对、逐位置波数算子和两侧频率积分。主检出内核重放本轮 8 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1964 项输入摘要均为 `9786b56a9178380cf095ce2b77000d5fbaf464222fb038f80b2b9d523e29c174`，1960 个包对象摘要均为 `eb72b69e3965276d3dc834e9907e3301dd85ebfbe11b97be3f3b74e54ee36ed7`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `eb2a1dc3435acc62aadc0800cbfe212545516a322a8c3c3f5cfb7fedda521e96`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1951 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6713 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 23 项执行 `#print axioms`，输出摘要为 `1d68d35cc40c9fdfe1e1b44a57a278fd785a1e7263a7a6d740d603eb64d61e50`，合并逐项摘要为 `877c48f999b0ee2a7c3bd4aaaec15938827c969e54833326ddccd8ce66b85a2c`。两处均重新联合审计全部 6736 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R13 原返回的谐常数投影

- 目标是把 (112) 的完整返回分解到 (115) 和 (110) 所需的配对。
- 原关口是 (115) 已证，仍须按 §4 末句消去谐常数投影。
- 本轮在原板上追踪交换两面的作用，保留两次力、谐传播和原时钟。
- 两类 (111) 输入都要在谐参考律下验证，供 (116)、(117) 调用。
- 不扩大到无调用的测试，不以真实 Gibbs 中的中心化代替谐投影。
- 代回后，两类原积分均已只含 (110) 的四、六次配对与负号碰撞项。把后者识别为响应核的步骤待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5613 项任务），核对 13 个锁定 Git 依赖，通过 663 个物理命题检查和 1 个端面算例。新增检查展开原六次标签、四次投影的正交条件、真实 Gibbs 配对和两类积分的外系数。主检出分两组内核重放本轮 16 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1980 项输入摘要均为 `390e53bca8829465bcdd805322a151b9643cb5922c1fb87542831c1e51054e26`，1976 个包对象摘要均为 `1392e42143c7651854a9f06f91a5cbf1e79c120446b409ca51b9c836ce53cb6e`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `caaa20f3ba6a9c813f2742703735619dbcf859eee703b2241c27a1f4d938df8b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1959 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6736 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 29 项执行 `#print axioms`，输出摘要为 `d1346b502cf7a2828f6fa930e68a75e52ed105c03db27a547765a4996f6debab`，合并逐项摘要为 `a1dfbb1bb47d182b2cca9bc115abc2e1b6f66aacc3265239aedcf62b2fdaad5f`。两处均重新联合审计全部 6765 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R12 真实响应与时间增量

- 目标是将 R13 (116)、(117) 的碰撞读数接到同一个真实响应。
- 原关口是 (112) 已分解，碰撞项仍按频率读取真实源。
- 按 R12 (102)、(103)、(106)、(107) 在原区间控制增量，再用 Riesz 表示。
- 保留复双线性约定、位置归一化和微观上限 $nb/\ell$，核计算仍须接合。
- 不假设真实响应满足有效方程或时间导数有尺寸一致界。
- 代回后，两个实际负号碰撞项均由同一个 $dh_n$ 读取。波包核的换序和分部积分已证。还缺实际 $A_3 V_0$ 代入、伴随和端面三角核，详见[原式对照](GROWING_CUMULANTS.md#r12-真实响应与时间增量)。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5630 项任务），核对 13 个锁定 Git 依赖，通过 667 个物理命题检查和 1 个端面算例。新增检查展开 (106)、(107) 的真实 Gibbs 配对、时钟、体积、范数导数，核对波包双时间公式和两类原积分。主检出分两组内核重放本轮 17 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 1997 项输入摘要均为 `e3ecdadc75c3ed703932d66fa23f3745bae49891169f95073db84da80ed4895b`，1993 个包对象摘要均为 `318f7865a0a3c96c7b5060e1a199ac137966e848f1eef70d309c35d25b7d411a`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `c0a01de1ad5757050b81aee18af8f4ab8465aec6179160aec6fee638a514e759`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1975 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6765 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 50 项执行 `#print axioms`，输出摘要为 `db808c60b65f9c0589ef081b49784092cd02c0ac8be4bf21b7af2436aae22a2c`，合并逐项摘要为 `058e47aaeca2261b653256173af2444b6c85a70754efa1b4f5fac8a6a3f041cd`。两处均重新联合审计全部 6815 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① 从原反射射线到波包时间积分

- 目标是按 R13 (113) 将实际传播符号代回 (116)。
- 原关口是时间核已证，尚未识别核中随时间变化的联合符号。
- 在原联合空间读取反射射线，逐位置作用原碰撞算子，再代回两次时间积分。
- 下游要用原波包及原权，保留反射和相位，尚需对称空间、伴随和归一化。
- 不改变碰撞算子，不假设逐位置作用与时间积分可交换。
- 代回后，已将实际 $A_3 V_0(\ell a)g$ 接入核，完成 $A_3$ 移槽、外系数替换和总时间积分。还须识别原输运伴随并限制到对称空间。详见[原式对照](GROWING_CUMULANTS.md#r13-原反射射线代入弱方程)。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5646 项任务），核对 13 个锁定 Git 依赖，通过 671 个物理命题检查和 1 个端面算例。新增检查展开反射段、逐位置碰撞、双线性移槽和总时间形式的原波包积分。新增引用锁定 mathlib 的可分测度与 Polish 空间模块，两处所用源码均与锁定提交相符，编译对象逐字节相同。主检出分两组内核重放本轮 15 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2012 项输入摘要均为 `0a2316676fb98cf56cc91ca7aa98283148e60ee4c74f3bb2c441feabe5e23996`，2008 个包对象摘要均为 `7e941302871da2dbb402916b26c221876ac793bc38118ae5524028960ba82b40`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `c6ce9f4224ca5a2a5a47faf367236ca239ca313e53b652600c5b2512ad0dd719`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 1992 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6815 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 44 项执行 `#print axioms`，输出摘要为 `98fd78c6b75a112ababcbbbdbffff24c0a6f3ac330c5e94403c3ae1e8e27b688`，合并逐项摘要为 `6661f11d1e7a7155dd37506136dcf3dff366768ed74f3a321bfef6e06279cddc`。两处均重新联合审计全部 6859 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① 原反射输运的伴随

- 目标是将 (116) 的正向终点读数移到真实响应槽。
- 原关口是已经得到正向射线时间卷积，尚须识别反向齐次输运。
- 沿 R1 与 R13 的同一镜面特征线做变量替换，保留全部反射能量权。
- 下游在联合空间用 (116)，仍须核对对称闭包和响应投影。
- 只忽略已证零测的退化射线与时刻，不假设反射输运保测或满足伴随关系。
- 代回 (116)，已在全空间把 $V_0$ 从测试移到响应并得到 $(\phi,(I+\mathcal K)h_n-h_0)$。原对称投影、(117) 和两类返回的估计仍待证。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5661 项任务），核对 13 个锁定 Git 依赖，通过 676 个物理命题检查和 1 个端面算例。新增检查展开原能量权、双线性移槽、零碰撞和时间卷积，核对 (116) 的时空配对与原微观返回。主检出分两组内核重放本轮 15 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2027 项输入摘要均为 `d0b87c27d9e46ae203570dab64100c72fd36994bec9c05c5f7d0e500b65ec26c`，2023 个包对象摘要均为 `fad679805a36b871a2356d3fe7dd5fea87eb634d96078efe2871d636013b6d93`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `7a0200e6c25d406fe02696614507b849d7c4a213fee6432d5c2467898e4fd191`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2007 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6859 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 54 项执行 `#print axioms`，输出摘要为 `7707000acf9c4ce9deae35f6d3f6a25bf0faf6c8fbac285aa760ff419378355d`，合并逐项摘要为 `b03fc420a8034d5477303d470eea1a8d929c94395279be55b7a85dccf7f68b51`。两处均重新联合审计全部 6913 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① 原反射对称与响应投影

- 目标是按 R13 的测试空间读取 (116)。
- 原关口是全空间已证，尚需识别对称作用与响应投影。
- 从原镜像和两次横向反射对射线、撞击与碰撞的作用推导。
- 下游 (117) 至 (119) 用同一对称空间内的端面权、伴随测试和响应。
- 保留原测度与全部反射权，不把算子对称性加入假设。
- 代回后，(116) 在原 $\mathscr Y$ 中成立，卷积内外均可只读投影后的响应。下一项为 (117) 端面核。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5674 项任务），核对 13 个锁定 Git 依赖，通过 680 个物理命题检查和 1 个端面算例。新增检查分别展开三种反射、原共振测度、光滑测试闭包、(107) 和 (116) 中卷积内的响应投影及微观返回。主检出分两组内核重放本轮 13 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2040 项输入摘要均为 `5ab922ca7fc5335775f3ffc1aaccc89be48894bc56d6cf43186b9f7ac02b1a1d`，2036 个包对象摘要均为 `b7257a809d09e9aa382dda555f3843c1977193b4ff1cea0d8bd12fb1c04ed01e`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `2057e497f33d79ec26097cb4a8c21908bb77bcac2f4491681c1980a90ee58d05`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2022 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6913 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 62 项执行 `#print axioms`，输出摘要为 `0c24259d3a25d934cf792c2a336479f0aaeb189fac72d6f9c38d55b1faa5ae06`，合并逐项摘要为 `0241721cd37e988a3bae4370e806457f89a88255049602ca5afe75bd05d1fdd0`。两处均重新联合审计全部 6975 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① 端面三角核与真实响应

- 目标为 R13 (117)，下游在 (119) 合并两种真实返回。
- 原关口是端面频率式仍含二次响应导数。
- 按 R12 §6 第三项先积频率，再按三角核的指示函数分解读取响应。
- 需保留正向撞击累积、原负号、面积系数和权重替换误差。
- 固定板可用连续导数，尺寸极限只使用 (107) 的统一界。
- 代回后，(117) 的二次项为 $(p,h_n)_{\mathscr Y}+o(1)$，原四、六次返回的系数不变。下一项为 (118) 的时空算子及其逆。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5689 项任务），核对 13 个锁定 Git 依赖，通过 684 个物理命题检查和 1 个端面算例。新增检查展开固定板三角核、原正向累计撞击、换元后的端面权和 (117) 的时空及微观积分。主检出分两组内核重放本轮 15 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2055 项输入摘要均为 `06372d36a9f5d79064d67edd6a0fcf001b588888dc357c40ec3fa2b63b8de912`，2051 个包对象摘要均为 `d00176239ee1e03dfb60cffa6817fc37c5766f35f3a9d994d8688d911ba8bede`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `cdd159b125302f453003eee3d1488f808d5440c66e14a37d5fe29dc8e5428142`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2035 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 6975 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 55 项执行 `#print axioms`，输出摘要为 `f74a13edc0d1d3004019caacaab3dbcd678e6a65c0366a7be0766830f6282f64`，合并逐项摘要为 `84668f8503447aeed4a2b5f26cf6b2fb383285a2ffca98650db437412c96a8e9`。两处均重新联合审计全部 7030 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R13 (118) 的时空作用

- 目标为原穿越时间净热，沿 (119) 接 (116) 与 (117)。
- 原关口是 (118) 在整个时空二次可积空间上的作用与逆。
- 动作是按原文处理截断时间平移及传播收缩，保留先后次序。
- 下游要用同一响应与端面权配对，仍需识别驱动目标并逼近伴随测试。
- 边界是固定正厚度和时间窗，不另设真实响应的极限。
- 代回后已得 $(\phi_*,(I+\mathcal K)h_n-h_0)=(p,h_n)-(p,h_1)$。右侧最后一项尚须接 R1 (11)，左侧仍须用固定测试逼近才能代入真实返回。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5705 项任务），核对 13 个锁定 Git 依赖，通过 690 个物理命题检查和 1 个端面算例。新增检查展开 (118) 的两方向积分、配对、任意次幂界、交错逆与代回 (116)、(117) 的消去恒等式。主检出分两组内核重放本轮 16 个模块。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2071 项输入摘要均为 `105e56db6a1d95cf874765230ce5404dfc63780fc8968cc9700d147593671364`，2067 个包对象摘要均为 `c54fff3a67b72e9ff72036df56f2e404b22d05ef3872bb1afb487f852e7533b9`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `687ebd3aea8434217f0136aa1601728d8f848bbb0acfc7592dc6c59c01efdb44`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2050 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7030 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 53 项执行 `#print axioms`，输出摘要为 `e4a32ed5a4aa7afb4e63727a8599da00acbca81590244916c4c7ac7d3f80fa5e`，合并逐项摘要为 `d29d2dc131926afd181d88fb705e8bc43b38252dd964ee165167082fa7c25a3d`。两处均重新联合审计全部 7083 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R1 (11) 的积分 Green 公式

- 目标为穿越时间净热，在 (119) 中识别预定的浴读数。
- 原关口是从出射边界积分回到反演后的零碰撞场。
- 动作是沿原反射特征线换元，核对速度、面符号和各次撞击的反射权。
- 下游在 (11) 对碰撞源使用时间积分，再按 (117) 的窗读取。
- 边界是原单位参数、正厚度和有限时间，不对一般二次可积初值假定逐点边界迹。
- 代回后，$(\phi_*,(I+\mathcal K)h_n-h_0)$ 已等于 $(p,h_n)-\langle\bar J_0-\bar J_1\rangle_{\rm win}$。未把极限测试直接代入微观返回。(119) 仍缺固定测试逼近、误差控制与合并。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5725 项任务），核对 13 个锁定 Git 依赖，通过 697 个物理命题检查和 1 个端面算例。新增检查展开出射 Green 公式、共同碰撞源与特征线、R1 (11) 的两种浴读数、原中窗及代回 (118) 的恒等式。中断前的内核重放未取得完整退出状态，恢复后主检出分两组重新重放本轮 20 个模块，均通过。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2091 项输入摘要均为 `33d4dc138aca54a726fde0c721a05f8dada8850bfe9ea4528ad1c6357f6f4c63`，2087 个包对象摘要均为 `f8dc1dd18ac09c06f3d8f2244ff86396c77c529790554fd031ae44ff433001c8`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `87625891b235c26c33f7cf581db07220cd290e939a461ebe05efaa6cbb4655f7`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2066 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7083 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 68 项执行 `#print axioms`，输出摘要为 `6ab6550a1162f45dcaa512fec1a426ad709ba58a4bc78ca9231a5158f68328cb`，合并逐项摘要为 `f7751da6fb642f9ee0225b954631e99859710238cbc6417e2a5f4522b928c2ec`。两处均重新联合审计全部 7151 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R13 (119) 的固定测试与返回合并

- 目标为原中窗与预定浴读数的差，保留真实四、六次返回。
- 原关口是 (118) 的伴随测试只在时空二次可积，(116) 仅适用于固定积测试。
- 动作是用原对称空间中的光滑积测试有限和逼近，核对 (107) 给出的尺寸一致界。
- 下游在 (119) 要把 (116)、(117) 的同号返回放入同一个输入，保留按原面积归一后出现的层数比 $n/N$。
- 先对固定有限和取尺寸上极限，再撤去逼近。不能假设返回在测试范数下一致有界。
- 代回后，扣除同一输入的完整返回，误差的尺寸上极限随测试逼近趋零。下一项是 R14 (128) 所需的四阶消去。详见[逐式核对](GROWING_CUMULANTS.md#r13-固定测试与同号返回)。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5736 项任务），核对 13 个锁定 Git 依赖，通过 702 个物理命题检查和 1 个端面算例。新增检查展开光滑与对称条件、尺寸一致替换界、合并输入、原频率和包含两层极限的 (119)。主检出通过本轮 10 个模块的内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2101 项输入摘要均为 `59bec9b8afdae1268fa3395d310694af740e151bcec8a67d71630e72ee7c197a`，2097 个包对象摘要均为 `e169fbf9de6669db250f65c0035390a10e7dec63b5ea023727fd2247be37f0fc`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `fbbdbf6be4133138592590e64720cef0caa5d494b4ce56ef946b3badee799901`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2086 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7151 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 45 项执行 `#print axioms`，输出摘要为 `c7ebf9e8f9d908fd22ece6a51fd0fb79d357822b72bec451ef877d8da56a6cb4`，合并逐项摘要为 `5471e0aef0974faea43766bb463cb7e3502425a3a68e653640886ca0c239bb9e`。两处均重新联合审计全部 7196 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 (120) 所用的 R11 第三节体积估计

- 目标是 (119) 中的真实返回，先处理 R14 (128) 的四阶项。
- 原关口是 (120) 中中心化后连通偶度图的带号求和，除以体积后要保持尺寸一致。
- 动作是按 R11 第三节沿 Euler 回路乘矩阵，保存并核对重复标签，以起点取迹。
- 下游须对 (120) 的分拆逐项使用，含内部二点、跨组块和再作用一次力后的图。
- 保留复权、逆向转置、自环和重边。仅有矩阵算子范数界时不能逐元取绝对值后求和。
- 代回后，每个满足原图条件及边估计的项已获一次体积界和两态差的小量。仍须从真实中心化配对生成这些项并检验条件。详见[逐式核对](GROWING_CUMULANTS.md#r14-连通偶度图与相对位移)。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5755 项任务），核对 13 个锁定 Git 依赖，通过 706 个物理命题检查和 1 个端面算例。新增检查展开图的度数与连通性、原站点求和、法向位移、真实律与谐律的坐标累积量及单图比较条件。主检出通过本轮 19 个模块的内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2120 项输入摘要均为 `ac256ec555863038a5463e1e64aac371a2c327d3027e54f544908f2e3c3a0b68`，2116 个包对象摘要均为 `44fb236f245eb66af5bfa422376a79de8caaa33f6b8cf98b6f4395b759635877`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `9bd0f33bf18e067ad62b71723699c7244bcbcc6fc39fa36d950adaf80532ce96`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2096 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7196 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 87 项执行 `#print axioms`，输出摘要为 `accc5e9f095696fdb5682a28c5460157d4fa27d6b308de1dc84cbac9ad9a77f1`，合并逐项摘要为 `57c1cbed390279dec4f1b0cd3a251573adc2d518561492d76bdefe050e64e0be`。两处均重新联合审计全部 7283 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 (120) 中两个固定 Wick 图的中心化配对

- 目标是从 (119) 的真实返回按 (128) 消去四阶。短时平均 (121) 需要比较两个时间的协方差。
- 原关口是从两个原 Wick 测试及其各自的真实均值推出统一界。上轮只处理一个已给定的连通图。
- 按 R11 第二节比较两组有标号生成函数，保留至少一个跨槽块。按第三节将每个分拆的带号和接入 Euler 体积界。
- 在 R10 (84) 复用自洽分部与插值所得的二点差，原坐标四种分量块均保留二次小量，收缩后满足图比较所需的一次小量。
- 输入是 R14 的两个固定图及其原逐点权、矩阵和未配行界。常数允许依赖固定图。R21 §2 中随尺寸增长的次数仍用原统一预算。
- 代回后，全部分拆之和已有尺寸一致的真实中心化界和两态差界。下一处调用是把[谐 Wick 传播](../../lean/SlabHeat3D/ConditionalWick.lean)从能量坐标接到这里的物理行，核对两段时间的共同界，再处理力作用与总均值。见[逐式记录](GROWING_CUMULANTS.md#r14-中心化分拆与协方差)。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5775 项任务），核对 13 个锁定 Git 依赖，通过 711 个物理命题检查和 1 个端面算例。新增检查展开跨槽条件、两组谐 Wick 因子的真实均值、原坐标二点差和图求和。最后一个检查将两个常数放在尺寸、耦合和两个输入之前量化。主检出通过本轮 20 个模块的内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2140 项输入摘要均为 `a85b589b34ca9bd57f488385f786be8496738055ec3b0d24d02758956cc6be1d`，2136 个包对象摘要均为 `5dd7625dc7fb6167373708b96825f394eeb8c1e7af057ca87ab51d8acf5d104d`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `9509210f37a4f72dc375a9118587b8beb4e5c34613ea54380b68aced26459dff`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2115 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7283 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 106 项执行 `#print axioms`，输出摘要为 `b5ed3978133d2f168deacdb39fcc9ec28543dacbfc98ee46d3887260a104582e`，合并逐项摘要为 `65cb736f901253e0e72050751ba51c7752ed5b408642ed698bb0f22c1cd11054`。两处均重新联合审计全部 7389 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 (120) 的两段谐传播和总和去均值

- 目标是沿原文从 (119) 接到四阶消去 (128)。[短时平均 (121)](../rounds/ROUND14_FOURTH_RETURN.md#L41-L57) 同时用到两时间比较和生成元误差界。
- 原关口是将已证的静态中心化比较用于 $P_t^H Z,P_{t'}^H Z$，两段时间独立，且可能只有总和镜像奇。
- 已从浴路径积分证明所有未配行右乘 $E(t)$，并用整块算子界统一控制。逐对展开有限和后分别在两种律下中心化，最后对总和去均值。
- (121) 中用谐均方替换真实均方所需的逐时协方差差界已齐。生成元 $L_H=L-\epsilon B$ 的误差还要用力项范数。时间平均本身待接。
- 本步允许任意固定图及其固定有限和。常数可依赖图、$\nu$ 和输入界。随尺寸增长的阶数仍按 R21 §2 的统一预算处理。
- 代回 [(120)](GROWING_CUMULANTS.md#r14-两时间传播与镜像去均值)，第二式和第一式首项已证。$B P_t^H Z$ 的奇性已证，范数尚缺带微分边的谐收缩图估计。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5785 项任务），核对 13 个锁定 Git 依赖，通过 714 个物理命题检查和 1 个端面算例。新增检查展开原浴平均和物理演化基列、两种律各自的均值、原范数平方根下的体积因子，并核对力作用后总和的奇性。主检出通过本轮 10 个模块的内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2150 项输入摘要均为 `23ddbb265150ae7a11bdaf6364d5304273ff63ae8f54ad7102a3e62260213b6f`，2146 个包对象摘要均为 `835caa70e985566e0dfa8ce93a7a178bd4c11ffa27ce454c8fb6b861c3499f71`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `7d0efcae3e6b96dd41a089074919e0608ac3121c90703887acf97a2ef1a13f9f`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2135 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7389 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 37 项执行 `#print axioms`，输出摘要为 `22da1fdc15f3cf86d986d3591b3a04e808537a3bd56b81991ad1343f4b0e40f1`，合并逐项摘要为 `5959fa9b5b0572d785aa4ae503bb5a1c240e2c142272eae6487c1a2b6d090322`。两处均重新联合审计全部 7426 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 (120) 的力项

- 目标是按 R14 从 (119) 的真实返回消去四阶项，保留原中窗、频率和极限次序。
- 原关口是第一式中 $\|B P_t^H Z\|_*\le C$。此前已证另一范数和第二式，且 $B$ 保持总和镜像奇。
- 按[原文末段](../rounds/ROUND14_FOURTH_RETURN.md#L39)保留每个动量微分标号。将新增位置腿与原剩余腿作谐收缩，证明所得图连通、偶度且整块矩阵有共同界。
- [(121) 的生成元误差](../rounds/ROUND14_FOURTH_RETURN.md#L51-L53)要用 $\epsilon B$。本轮直接控制未乘 $\epsilon$ 的原算子。两时间比较还供同处的均方替换，固定区间支配见 [R14 第三节末](../rounds/ROUND14_FOURTH_RETURN.md#L82)。
- 允许任意固定图和固定有限和。常数可依赖固定指标、$\nu$ 与输入界。随板尺寸增长的次数保留 R21 §2 原预算。
- 代回后 [(120) 两式已齐](GROWING_CUMULANTS.md#r14-力项与完整的-120)。还须把 (120) 用在真实源上，完成 (121) 的时间平均、余腿求和和谐色散估计。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5800 项任务），核对 13 个锁定 Git 依赖，通过 717 个物理命题检查和 1 个端面算例。新增检查直接核对三条全收缩后微分边的端点和动量列、原力符号与四类收缩重数，以及同一个常数下 (120) 的两个原不等式。主检出通过本轮 15 个模块的内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2165 项输入摘要均为 `4a514c6c3d3b89d67ad13d204de6f7868a5cd7c0c577b892ce93ba4c1c3c1ab6`，2161 个包对象摘要均为 `fcb966625423ac1c54c5aeb5328ccf73d608c36cbe2310261193c1dacfac3354`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `38ba022114f6140af0680df1dc76a74549d392f0f43a4e52cf0abc63c91a7809`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2145 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7426 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 78 项执行 `#print axioms`，输出摘要为 `2aa65f58c06941e1944d7a3b7f486bf1e7d458a2fbe0f1fef0583c2bc4d9a095`，合并逐项摘要为 `120939d395927468e347a0e62cc9115616f2f489724d2cff2bee2deefd6dac4b`。两处均重新联合审计全部 7504 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

发布前移除 [ForceGraphBounds](../../lean/SlabHeat3D/ForceGraphBounds.lean#L25) 的一个行尾空格。两处重新构建后，全部包对象逐字节不变，检查与审计程序也未变，沿用同一批对象的命题检查、公理审计和内核重放结果。上列输入摘要对应移除空格后的源码。

### ① R14 (121) 的短时平均和无偏移位置情形

- 目标仍是从 (119) 消去真实四阶返回，按原文接到穿越时间极限。
- 原关口是 [R14 第二节](../rounds/ROUND14_FOURTH_RETURN.md#L41-L57) 的 $[Z,S_\eta]$。已有 (120)，尚需平均替换和指定三腿的时间增益。
- [逐式证明](GROWING_CUMULANTS.md#r14-短时平均与无偏移三条位置腿)给出生成元误差、两律均方差、余腿体积界、平稳路径正交投影及最后的对称化。
- [第三节](../rounds/ROUND14_FOURTH_RETURN.md#L59-L82) 中 (122) 可直接用无偏移界，仍须接原系数与极限。(124) 的有限平移近似另需固定偏移和分量。
- 只使用固定有限图和原文的尺寸、时间、小耦合范围。三条指定腿列在最前，余腿任意。没有逐阶扩大 R21 的结论。
- 代回后，[无偏移位置情形](../../lean/SlabHeat3D/PositionSourceBound.lean)已得到 (121) 的全部三项。尚未消去原 $D_{42}$ 或 $D_{44}$。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5819 项任务），核对 13 个锁定 Git 依赖，通过 720 个物理命题检查和 1 个端面算例。新增检查核对同名余腿平方和、实际平均与两律均方、由小耦合阈值推出 Hartree 条件后的原振荡积分、动量反转和体积归一化。主检出通过本轮 19 个模块的内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2184 项输入摘要均为 `033763e97ed7fdfcbaa178ee3bd57768959088f206453326e00eeae1cd4a587e`，2180 个包对象摘要均为 `fc4d4e74a89155c53f59b68133be80af4ce944c203ecbabb40c7854da9f29194`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `8f3e7dac17b656a9dc40cd6db2785df643ccf4f0d712ade44aca756e658d38dd`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2160 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7504 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 74 项执行 `#print axioms`，输出摘要为 `cd549f7cb423a624821e5c776c50f4d48789cd571c4626d1e1afbfac28445bba`，合并逐项摘要为 `8a5488db0a966324d3cd76244dc60004c39c9fe78abbbebac77151f9b38b3559`。两处均重新联合审计全部 7578 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 (122) 的两类原输入

- 目标是按纸面从 (119) 的真实返回消去四次投影，再处理六次返回。
- 原关口是[R14 第三节首段](../rounds/ROUND14_FOURTH_RETURN.md#L59-L69)。已有 (121) 无偏移位置界，须识别实际 $D_{42}$、证明原积分的极限并保留两种频率权。
- [原系数与镜像](GROWING_CUMULANTS.md#r14-二次输入的四次输出)已核对。使用 $m_F$ 原尺度，零值单独处理。先固定 $\eta,R$ 取尺寸极限，再放大 $R$，最后在频率上用支配收敛。
- [原读数差](../../lean/SlabHeat3D/Return42Removal.lean)恰等于该时间积分。[两类原输入](../../lean/SlabHeat3D/Return42Inputs.lean)的带权绝对积分均趋零，供 [R14 (128)](../rounds/ROUND14_FOURTH_RETURN.md#L126-L133) 的固定有限和使用。
- 保留真实振荡源、动量反转、原体积和端面移动密度。仅在 Hartree 根定义域外用零补齐序列，已证充分大时逐板逐频率与原式相同。
- 代回后 (122) 已齐。余下四次输入仍含 $D_{44}$ 和 $D_{64}$。尚未证明 (123)–(128) 的完整消去。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5833 项任务），核对 13 个锁定 Git 依赖，通过 724 个物理命题检查和 1 个端面算例。新增检查展开带正号的六倍系数、原高阶读数差和两类输入的原时间积分，分别核对逐频率极限与带权绝对积分消失。主检出通过本轮 14 个模块的内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2198 项输入摘要均为 `41b694cb67c8927ef8f2d09dcd84e9fedaf8bb894ba9674a8a7339ea809088bf`，2194 个包对象摘要均为 `34cf271f5ac2d6453da70d8167c7cbe84d9823e168b2c2265f5721c1715801ca`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `041480fb8a29bafb6796da072b9f270afee2a4d162577b8734e9f34f73486417`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2179 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7578 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 46 项执行 `#print axioms`，输出摘要为 `557f4395b77a00d18f1cc305af98cacdca8586380865149b809290b9a49bea3e`，合并逐项摘要为 `2781f576705391014c7fa5318a34671b687d005c188899d89995672da134834c`。两处均重新联合审计全部 7624 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 (123) 的四次投影

- 目标是按原文由 (119) 经 (128) 消去四次返回，再接六次返回与 R21 §2 的增长阶估计。
- 本轮关口是 [R14 (123)](../rounds/ROUND14_FOURTH_RETURN.md#L71-L76)。扣除 (122) 后，原四次输入仍同时贡献四次和六次输出。
- 已核对[物理行与输入负号](../../lean/SlabHeat3D/Return44Rows.lean)、[有序单收缩系数](../../lean/SlabHeat3D/Return44Graph.lean)和[对任意四次测试的正交性](../../lean/SlabHeat3D/Return44Normal.lean)。
- [时钟积分](../../lean/SlabHeat3D/Return44Clock.lean)与[原式分解](../../lean/SlabHeat3D/Return44Projection.lean)给 (124)、(127) 同一个 $D_{44}$，并给 R15 保留原六次张量。两段时间的误差仍须分别估计。
- 谐协方差只进入 Wick 收缩和投影。读数保留真实平衡、动量反转和原终时。图的连通性、偶度与给定行界下的矩阵界已证，有限平移逼近及其误差尚未验证。
- 代回 (119) 已无匿名四次系数。尚缺 (124)–(128) 的极限和后续六次返回。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5838 项任务），核对 13 个锁定 Git 依赖，通过 728 个物理命题检查和 1 个端面算例。新增检查将 (123) 展开到物理列，核对任意四次测试、扣除二次投影后的积分及 (119) 的真实源读数。主检出通过本轮 5 个模块的内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2203 项输入摘要均为 `ea6f73b99600f2ce0d2afd72c9210acc603a08226a84b659b609679786a6676a`，2199 个包对象摘要均为 `67355e2ef785d7a894d6166a291a67aadf7ab002d9498841f11a65059b996831`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `f97c3cdd88eb8336a0edfc47e9ac687d7a141c07c6a3a3c16a2229b19e902097`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2193 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7624 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 29 项执行 `#print axioms`，输出摘要为 `563464f077808a07f2b7726efaf3181c9203c84680f3160b20c24a9df00360d8`，合并逐项摘要为 `36051298f38782e9f6cd95ef9f102fc26ae734d95763ce96035160b4b2218d90`。两处均重新联合审计全部 7653 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 (123) 后的矩阵误差

- 目标是按原文由 (119) 经 (124)、(128) 消去四次返回，保留真实源。
- 本轮关口是 [R14 (123) 后](../rounds/ROUND14_FOURTH_RETURN.md#L76-L82) 的归一化矩阵误差，须对尺寸一致。
- 从 $C_{il}=p_{il}h_{il}$ 及两组堆叠行推导完整张量的误差。
- [矩阵界](../../lean/SlabHeat3D/Return44Matrix.lean)与[镜像奇部的真实均方比较](../../lean/SlabHeat3D/Return44Difference.lean)给固定外段的误差。长外段只复用行堆叠界，还需 (125) 的真实内部收缩。
- 保留全部有序标签、两条边、原体积和源终时。按 [R6 (51)](../rounds/ROUND6_FIRST_COLLISION.md#L94-L102) 和 [R13 (113)](../rounds/ROUND13_WEAK_TRANSPORT.md#L52-L59) 在尺寸极限前选定平移，先固定频率和外时刻。
- [两类原输入](../../lean/SlabHeat3D/Return44Inputs.lean)的谐均方、真实均方及源读数逼近误差均可任意小。已证固定区间支配。尚缺固定平移项经 (121) 的消去，(124) 待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建（5850 项任务），核对 13 个锁定 Git 依赖，通过 734 个物理命题检查和 1 个端面算例。新增检查核对完整张量误差、零时协方差、谐与真实均方误差、端面读数中的量词次序、体内近似和固定区间支配。主检出通过本轮 12 个模块的内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2215 项输入摘要均为 `0501e15ed7f05e98a7188f634836c435f0a77efa39ae868f5a3317963aaca300`，2211 个包对象摘要均为 `52b3b34a8e6267e9afe8785004e5b3965ad441a30f944cdc472acbabe2323e19`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `41d666dd6eec653b3aae44b393b3768bae72fe739480c23a243da898ac0a2adb`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有 2198 个独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7653 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 76 项执行 `#print axioms`，输出摘要为 `55ce72fe11aee33952b215a492ef0b157bdcd6279b96c601ec2c61e791c33d2b`，合并逐项摘要为 `cbac693d611d723fe9cf0552e56cb242b127c5dba2f3c32e244529d0a4e2a5c5`。两处均重新联合审计全部 7729 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 (123) 后的固定偏移与接缝

- 目标仍是按原证明从真实稳态 Fourier 结论倒推到 R100 (2502)，保留⑥.7开放。
- 本轮关口是 [R14 (123) 后](../rounds/ROUND14_FOURTH_RETURN.md#L76-L82) 从有限平移矩阵到 (121) 的共同基点图。
- [逐项展开](../../lean/SlabHeat3D/Return44Expand.lean)保留两条边的同一对指标。删去接缝行后，[每条腿的整数偏移](../../lean/SlabHeat3D/Return44LocalGraph.lean)与板尺寸无关。
- [原读数误差](../../lean/SlabHeat3D/Return44LocalError.lean)在固定外时刻、频率和容差下趋于容差以内。用于 (124) 的 [支配收敛](../../lean/SlabHeat3D/Return44FixedWindow.lean)已接好，仍需 (121) 的混合分量谐均方界。
- 只取纸面使用的两类输入，先选近似再取尺寸极限。图界可依赖所选近似，固定外段的支配来自原输入。详见[公式对照](GROWING_CUMULANTS.md#r14-固定偏移和周期接缝)。
- 代回 (123) 后，接缝和有限偏移展开不再是待证步骤。(124) 的两条定理均显式依赖 Mean44。尚未无条件证明 (124)，也未处理长外段。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 739 个物理命题检查和 1 个端面算例。新增检查覆盖按体积归一的接缝误差、实际偏移、两类输入的逼近及显式保留谐均方前提的固定区间极限。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2225 项输入摘要均为 `25b0628b7d49a7d72b30c3be2c8e145db1ed2d13072e300b2debb8ff952e2dab`，2221 个包对象摘要均为 `5dc04bf8344746f3003bd3407d837e9befbb8e5342280bea19a453f96d79f648`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `6680e9c01a6ca846308f01c226b9f0c9e0e0f7ea4e3902abefe94fcf81003501`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7729 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 60 项执行 `#print axioms`，输出摘要为 `0062bc8e7ff7105952165696d901f8113fae24dee0b0a97251b6efc206f264e1`，合并逐项摘要为 `f3bf1c995ac913510fd0a1c98eddce484d5d1a0d7a11810c07ca9839ff149048`。两处均重新联合审计全部 7789 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。Mean44 是待证的显式定理前提。

### ① R14 (121) 混合分量和 (124)

- 目标仍是沿三维原纸面证明形式化到 R100 (2502)，保留⑥.7累计漂移开放。
- 本轮关口是 [R14 (121) 最后一段](../rounds/ROUND14_FOURTH_RETURN.md#L55-L57)在 (123) 两类原输入中的应用。
- 依原文用向后差分、两时协方差、逐腿投影、行列平方和与余腿 Euler 界，证明固定偏移图族的谐均方至多 $D/R$。详见[推导和来源](GROWING_CUMULANTS.md#r14-混合协方差与固定外段消去)。
- 该界消去 [Mean44](../../lean/SlabHeat3D/Return44LocalMean.lean) 前提。该文件和上轮记录中“待证”描述的是当时状态。现由 [r14_mean44](../../lean/SlabHeat3D/Return44Mean.lean) 给出证明。
- 仅处理 (123) 调用的腿型，保留固定频率、固定外截止和真实源终时 $Bn$。未作随截止增长的一致断言。
- [两类 (124)](../../lean/SlabHeat3D/Return44BoundedInterval.lean)及其在原四次投影中的固定区间部分均已证。下一项是 (125)，四阶总消去 (128) 待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 745 个物理命题检查和 1 个端面算例。新增检查直接核对四个协方差块的符号、动量衰减指数、谐均方界的量词、两类原积分和截断投影，均无需另设 Mean44 假设。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2238 项输入摘要均为 `de6c4b8855310896042193603f5e695d4632121d70b8b7c14f14b52ca67e3fe8`，2234 个包对象摘要均为 `a56e9d32734387576ca7abecd5066c8d443a12633a0e1eb1eb5b90fd484dcd4c`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `b11a29978073fcbd04f637f76ee054695503382fb0b01bfccd9e6ede241d570d`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7789 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 76 项执行 `#print axioms`，输出摘要为 `b6fa0d388df15705568ec74bff82cd87572716e08369a62ad527915a1f9867e8`，合并逐项摘要为 `ce14dc2eb2a4949c15c4736c13accf436f1f62c27939d8bf9e8e723a0222143d`。两处均重新联合审计全部 7865 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 长外段的两腿收缩

- 目标仍是沿原证明验证至 R100 (2502) 的归约，保留⑥.7开放。
- 本轮关口是 [R14 §4](../rounds/ROUND14_FOURTH_RETURN.md#L84-L117)。上轮只完成固定外时段 (124)，需要控制余下的真实内部收缩。
- [跨点四种配对](../../lean/SlabHeat3D/Return44CrossLimit.lean)在端面和镜像奇体内两类输入中均已证明趋零。原长外段的谐投影均方也已有界。常数与尺寸门槛均在频率和外截止之前选取。
- [两类同点项](../../lean/SlabHeat3D/Return44Parts.lean)已将交换顺序合并。第二类的 (126) 与分部等式已代回含真实二点差的积分，保留两个端点、相位导数及漂移对角。详见[公式对照](GROWING_CUMULANTS.md#r14-长外段的两腿收缩)。
- 仍须支付分部的端点和相位界，辨认归一化位置差的体内符号，按 (93)–(96) 消去两类同点对角，另给频率支配。之后才能通过 (103) 控制真实均方并合并频率。
- (125) 尚缺两种同点配对，(127) 与 (128) 均未闭合。②至⑤及⑥.1至⑥.7未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 753 个物理命题检查和 1 个端面算例。新增检查直接核对真实二点差、长外段与截断投影之差、两类原输入的跨点极限、同点交换项、(126) 的符号、漂移转置和分部后的原积分。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2253 项输入摘要均为 `bc02bc5834392cf0a0109804c0818304392b9cc7ccedea0b282346159c9aab90`，2249 个包对象摘要均为 `5c0ee234f9cc62d6f9399ea429e3ed363801a165db690965e2b0afac54206249`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `05c0d446f3e188893d377a33afdd8a8512cc5df1b1ffdc0940a90799b05bcde9`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7865 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 68 项执行 `#print axioms`，输出摘要为 `ce607a88cc3be782c68cfd4b348469eab3e2e075da0750a6bcf59b49e179b2be`，合并逐项摘要为 `5bc6126867c1a6782fb1e2b623f890ad0ef1dedc6e840c3c3de1958467d80f54`。两处均重新联合审计全部 7933 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① 从 (95) 到 (125) 的静态输入

- 目标仍是沿原稳态证明验证至 R100 (2502) 的归约，保留⑥.7。
- 本轮关口为 R14 (125) 两类同点项中的同一真实二点差。
- 按 [R7 (58)](../rounds/ROUND7_STATIC_GIBBS.md#L36-L49) 两次插入，算出谐端导数，先求和再积分控制余项，得到 [R11 (95)](../rounds/ROUND11_TWO_TIMES.md#L147-L158)。
- 用 [R10 (84) 后的分部式](../rounds/ROUND10_LONG_STATIC.md#L41-L51) 识别四块。位置块供 [R14 §4](../rounds/ROUND14_FOURTH_RETURN.md#L94-L116) 取对角和乘物理漂移，尚需按体积归一化比较裸周期矩阵。
- 本步保留原自洽协方差与逐元立方，未把体内乘子、极化交换或时间消去当作假设。
- 已证 $H_*=\Delta/\epsilon^2$ 的位置主项和一致算子余项，其余三块精确为零。两类同点项尚未消去。(125)、(127)、(128) 均待证。②至⑤及⑥.1至⑥.7未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 756 个物理命题检查和 1 个端面算例。新增检查直接核对原 Gibbs 积分、逐元立方、(95) 的符号、四个物理块与除以 ε² 的位置展开。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2259 项输入摘要均为 `75a3eb540a1f6886829bdddabf83b7b1c0ebe88e194984f3229ec7b0b95c787f`，2255 个包对象摘要均为 `83e39800f243a896f007aba01a2214a6769177daa67f0e84259674a8b5421156`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `f4a34304a002410c62b997a2872859a886e0dbb3572d05cc00ef4cc5c6d595f8`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7933 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 19 项执行 `#print axioms`，输出摘要为 `ed2d2beb03628c31b8c8e0a218d19bb8b57a15eba443aa1f3e020690eb554656`，合并逐项摘要为 `59099fb924e754948381424979bb27a2e20b742cbe8469233a633d61522ae93e`。两处均重新联合审计全部 7952 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① 从裸周期比较到 (125) 的位置对角替换

- 目标仍为原稳态证明中通向 R100 (2502) 的归约，保留⑥.7。
- 原关口为 [R14 §4](../rounds/ROUND14_FOURTH_RETURN.md#L97-L116) 两类同点收缩中的真实位置块，特别是第一类的 $d_l^*$。
- 按 [R11 (95) 后的原文](../rounds/ROUND11_TWO_TIMES.md#L147-L165)，完成开板至裸周期的归一化 HS 比较、逐元立方、有限位移 Neumann 展开和一致尾界。
- 已把同一个实常数代回两条位置腿收缩的原有序张量。误差对给定输入界下的全部非负时间一致。第二类还需把位置块逼近送入 (126) 分部后的漂移矩阵。
- 保留全部尺寸序列、原 Gibbs 测度、两种微分位置及体积归一化。对角常数无需另算数值。尚未验证完整实偶符号及相反极化的波包分离。
- (125) 第一类现在只需处理常数对角下的交换和及其时间积分。第二类、(127)、(128) 仍开放。②至⑤及⑥.1至⑥.7未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 760 个物理命题检查和 1 个端面算例。新增检查核对原开板二点差、裸周期逆及逐元立方、有限路径误差、先于尺寸序列选定的共同实常数，以及原有序四阶张量的位置腿替换。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2273 项输入摘要均为 `7d45ae56f6f05c3a61c0a5e648461929f34d1ee5adcc09f54c72dafbbe3e5fcd`，2269 个包对象摘要均为 `99557a09be12b8512a1ffa489671f94d24d40b7b1a717b62390e64f2ea05bfd8`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `67948316250aecb9c356d58d4c25930b05192b28a6c4816b95c5e73883ac9c50`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 7952 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 53 项执行 `#print axioms`，输出摘要为 `4256a67a23acf1f350c76be96ba65cfec91e5ed4a7a730bc18cf148e009b7c1a`，合并逐项摘要为 `1a4e3387f07cfa03ecb907e7803235d225fb944a3fe16c07c100221e4a967e4e`。两处均重新联合审计全部 8005 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R11 (93)–(96) 固定有限平移时的抵消

- 目标是按原稳态证明形式化至 R100 (2502) 的归约，⑥.7 保持开放。
- 本轮关口是 [R14 (125)](../rounds/ROUND14_FOURTH_RETURN.md#L97-L116) 两类同点项共用的 [反向波包步骤](../rounds/ROUND11_TWO_TIMES.md#L139-L169)。
- 已证交换极化、开板反射后的位置集中、两条折回射线的分离和帧平均。
- 第一类在位置对角替换后调用，第二类对 (126) 分部后的内部漂移矩阵调用。两者仍须构造实际交换符号并撤去归一化 HS 近似。
- 真实传播、两极化计数、体积和全部允许序列均保留。时间例外集对任意对角权共用，可依赖固定近似。撤近似时只需可数逼近列。
- [固定有限平移的 (94) 与 (96)](../../lean/SlabHeat3D/Opposite44Translations.lean) 已证。真实矩阵、均方与时间估计、端点、相位和频率支配仍待接入。(125) 尚未闭合。②至⑤及⑥.1至⑥.7未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 763 个物理命题检查和 1 个端面算例。新增检查分别核对复数帧恒等式、带权迹中的转置与伴随，以及真实开板传播下沿原尺寸序列的固定有限平移结论。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2287 项输入摘要均为 `4a799a7d7d12acc68d224da98c54587e0841cfc991dd05ea7276e6f254dded8f`，2283 个包对象摘要均为 `f2c2a256626a7d2fc83afce535797c91ec7409340ffdada86e6faa9d75fc57dd`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `a2db4e1ad3fd3ab9d451b4999bf78de1b030e9236b198294d13e703b96bc9d1f`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8005 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 44 项执行 `#print axioms`，输出摘要为 `115899a7853e8fd8faad5971535df521afc403bf91978a9937702cfa9e79a2f0`，合并逐项摘要为 `d843aaed6d28e72a1f0fe36d9e4eb33856db5dc599f703a1f79e9442c19fb806`。两处均重新联合审计全部 8049 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 (125) 两条位置腿的真实收缩

- 目标仍为按原稳态证明验证通向 R100 (2502) 的全部实际依赖，⑥.7 开放。
- 本轮关口是 [R14 §4](../rounds/ROUND14_FOURTH_RETURN.md#L97-L108) 合并微分位置后，两条 $e_l$ 与真实二点差 $\Delta$ 收缩的长外段。
- 已识别真实能量矩阵，按 [R11 (93)–(96)](../rounds/ROUND11_TWO_TIMES.md#L129-L169) 撤去三处近似，取得两种对角的均方消去，放回剩余行并按宏观时间积分。
- [两种物理输入](../../lean/SlabHeat3D/Transfer44Position.lean)均已接入。所得极限和统一界供 (103)、(127) 调用。还须汇合同一有序张量中两条余腿的收缩。
- 真实 $\Delta$、两种交换次序、系数 9、相位、$\sqrt V$ 归一化和 $n\epsilon^2$ 均保留。极限固定 $\eta,L$，大小界的尺寸门槛先于 $\eta,L$ 选定。
- (125) 六个带标签配对中的四个跨点和一对位置腿已证。两条余腿的同点收缩、(127)、(128) 未闭合。②至⑤及⑥.1至⑥.7未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 768 个物理命题检查和 1 个端面算例。新增检查核对交换和的真实能量矩阵、原槽位及相位、时间换元因子，以及两类物理输入的频率一致界和固定频率极限。首次整包构建因整理源码时漏掉尺寸变量声明而失败。已恢复声明并在两份检出中验证修正后的源码。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2305 项输入摘要均为 `68bb670588119cfba15b7d0999bf7ef6cea4338b39149e3b9602ee764694d87e`，2301 个包对象摘要均为 `48feae5998bf049926b2586c5f45e0b5ffb01d16a3c9d875eb473a9e6ff84a72`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `2f24f9eeb488ac8b99294b4f6768d19a9e612dc34d67364f7da69ebf16c126fa`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8049 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 62 项执行 `#print axioms`，输出摘要为 `2f2cfb8fdcca7ec16a18b86e89e5277e3c9ba0345ee4d618dbcdcad4f74cee21`，合并逐项摘要为 `091c139924ff35c109852f3bb8fbef46d32db9cf9caecf51d5e039e8a681abb5`。两处均重新联合审计全部 8111 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 (126) 最后一对的分部误差与漂移矩阵

- 目标仍为沿原稳态证明验证至 R100 (2502) 的归约，⑥.7 开放。
- 本轮关口为 [R14 (125)](../rounds/ROUND14_FOURTH_RETURN.md#L86-L119) 的 $y_i,z_i$ 收缩。
- [按 (126) 分部](../../lean/SlabHeat3D/Parts44Ends.lean)控制端点和相位，另从分部前原式取得频率支配。
- [原有序张量](../../lean/SlabHeat3D/Parts44Physical.lean)与仅保留漂移积分的差已证在原尺度下趋零，两类 Hessian 均已代入。此步供 (103)、(127) 调用。
- [有限板两块](../../lean/SlabHeat3D/Parts44Drift.lean)保留各自乘法顺序。未假设有限板可交换，未改频率或取极限次序。
- 代回后只剩[两组 (93) 型漂移对角](../../lean/SlabHeat3D/Parts44Diagonal.lean)的共同乘子近似、均方消去和时间积分。最后一对及完整 (125) 仍待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 774 个物理命题检查和 1 个端面算例。新增检查直接按原有序槽位核对频率界、端点和相位误差、两个漂移块的顺序、原尺度因子与两类输入的量词。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2315 项输入摘要均为 `aadd06080726b97b34c2c4ed168d0f5d78009eedd18bebdb8ec25475a7a8da1e`，2311 个包对象摘要均为 `615a71cf92a41c33adcff0a5ff0d69b800c5a0f71a99747ca472f73b52ff94e0`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `e3eef8eb72c1a296f1119405ce11dbdec03ee7a3a36c8f9b6951e189d7d7de9d`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8111 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 37 项执行 `#print axioms`，输出摘要为 `5c7737a3adadbe3930d3c71e4ce711f7de7961678db7fed41a251ae9f283501b`，合并逐项摘要为 `359fe444246677c35e7d1a1fda7ffe6a76bfad88e528058b21665989f1418034`。两处均重新联合审计全部 8148 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 (125) 六个配对的极限和频率支配

- 目标仍为沿原稳态证明验证至 R100 (2502) 的归约，⑥.7 开放。
- 本轮关口是 [R14 (126)](../rounds/ROUND14_FOURTH_RETURN.md#L109-L119) 分部后两个漂移积分的消去，供 (125) 调用。
- [共同平移近似](../../lean/SlabHeat3D/Mixed44Exchange.lean)保留两个有限板乘法次序，按 (93)–(96) 撤近似并对宏观时间作支配收敛。
- [最后一对](../../lean/SlabHeat3D/Mixed44Tail.lean)已接入原端面与体内 Hessian。对固定 $\eta,L$ 取尺寸极限，频率支配另从分部前原式取得。
- 有限平移只需实现纸面体内乘子在两个混合块相同、交换极化这一性质。未另证极限符号的独立显式公式，未假定真实矩阵可交换。
- [六个配对](../../lean/SlabHeat3D/Mixed44Six.lean)均已证，(125) 可以代入 (103) 第二式。真实方差到 (127) 和频率积分到 (128) 仍待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 779 个物理命题检查和 1 个端面算例。新增检查展开有序张量的六种收缩，核对原时间因子、各精度的极化交换和两种物理输入的量词。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2326 项输入摘要均为 `2b6b105e28d602e5d8e7bd451c5bec24f7dd46f0fdaa7bedd883156dad61a4cf`，2322 个包对象摘要均为 `b956c15358cc1355f011ea41f0568dc1b07fcbb151b29f0f09d4f757619d6aa0`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `0f2b6642a17638eb2616e7b3ed17121e384f8a1ae1d3ca18589ef98b0b6a91a8`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8148 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 42 项执行 `#print axioms`，输出摘要为 `4e63d104d7b327d537faa4c31d556e9ee39c67048757316bb68a9159b58ed7d9`，合并逐项摘要为 `903e5a3a4297e3bd1095cb79bcaa2fc207ead359607dc9764a556465990c173f`。两处均重新联合审计全部 8190 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R12 (103) 第二式与 R14 (127)

- 目标仍是从原稳态结论沿纸面证明验证至 R100 (2502) 归约，保留⑥.7。
- 本轮补 (125) 到 (127) 所缺的真实 Gibbs 四次方差界。
- 中心化后先缩六个内部二点对，跨槽部分调用 R21 §2 的累积量行列和与 Schur 界。镜像奇性使长外段的真实均值为零。
- (127) 与固定区间 (124) 共同给出全时配对极限，供 (128) 调用。温差源始终取 $Bn$，仅外层积分在 $L$ 处分开。
- 只取 (103) 第二式在此处需要的强度。没有假定对增长的 $L$ 或合并测试编号 $m$ 一致收敛。
- 端面和体内波包的 $D_{44}$ 项已有固定频率零极限及统一界。合并第四投影与原权积分仍待验证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 783 个物理命题检查和 1 个端面算例。新增检查核对真实中心化范数、原长外段时间积分、两类输入的上极限、频率支配与零极限。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2338 项输入摘要均为 `f1a69b227591d47a44b01ae84be70caa6feacdff4d55abe5be0fb69d31a9bb0a`，2334 个包对象摘要均为 `3a301add765cbd04c2e24abfa893116cea67a93b534eba3b11ea3ea041fdc0c7`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `fba44dc454295d38060cc3cd90d952b536bf2dcf31d74cc789db3ef7f77fb1f4`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8190 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 40 项执行 `#print axioms`，输出摘要为 `440d36ccbddbc24fdf04999622ab0b7ae018ee268443d73a5e5602b1d17c2947`，合并逐项摘要为 `1bbfdcfc2a0fbdadbd4360ec0266b8c3afc02e39d93731984e122f4966938153`。两处均重新联合审计全部 8230 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R14 (128) 与原中窗中的六阶余项

- 目标仍是沿原稳态证明验证至 R100 (2502) 的归约，保留⑥.7。
- 本轮关口是 (119) 中整个第四投影的消去。此前只有两类输入各自在固定频率下的结论和支配估计。
- 先核对原力的第四投影正交条件，再由唯一性得到线性。用 (122)、(127) 和原频率权作支配收敛。
- [合并测试](../../lean/SlabHeat3D/FourthTotal.lean)保留两个加号项、$n/N$ 与 $\epsilon^2N$。每个测试固定后取尺寸极限，供 [R21 (190)](../rounds/ROUND21_MACRO_DENSITY.md#L133-L146) 调用。
- 六阶余项仍以谐测度定义 Wick 多项式，温差源在真实 Gibbs 下读取。两种测度的替换还缺 (154)。没有假设对测试编号一致的小量。
- [(128) 已代回 (119)](../../lean/SlabHeat3D/SixthMiddleLimit.lean)，中窗中不再有第四投影。六阶读数的消失仍待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 786 个物理命题检查和 1 个端面算例。新增检查展开原第四投影的正交条件、合并权、面积因子及代回后含全时六阶读数的双重极限。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2347 项输入摘要均为 `0e364251b86d8424b539163580787edafab9d4e1c15239f795d3fc50ec696dd4`，2343 个包对象摘要均为 `03dce956e7f5a40020ccabffd107d05f9dbb41050fac64b771cc8e2c6756bd87`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `1efcb8b2f30ab4b178ff187e2f7cbe8521279748669bb6fec009485dcf858e85`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8230 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 31 项执行 `#print axioms`，输出摘要为 `647177802368c501dfecc80261b043df7185070177984615b324315a91d23b34`，合并逐项摘要为 `bbb30cfc078b68cf6f5ae3532c61b080a651b0f257bad1870979e72fc82f7b78`。两处均重新联合审计全部 8261 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R17 (148) 与原中窗中的带号修正

- 目标仍是沿原稳态证明验证至 R100 (2502) 的归约，保留⑥.7。
- 本轮关口是把 (119)、(128) 留下的谐六阶返回接到 R21 (181) 所读的真实六阶张量。
- 用带标签的矩生成函数比值展开，证明 (148) 的两种低阶系数及镜像消常数。原张量可取 (146) 的公共下截点，真实源时间保持 $T$。
- 代回原合并输入，验证时间与频率交换和修正和的可积性。原误差中显式保留 (154) 左侧，频率权在合并输入中。
- 当前系数按能量坐标书写。接物理位置分部时尚需转换收缩，并支付 R17 的四次、二次修正。未从可积性推断消失。
- [中窗极限](../../lean/SlabHeat3D/MiddleExpansion.lean)已写成真实六阶时间积分加带号修正积分。仍缺 (154)、宏观重标度接合以及宏观积分的消去。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 791 个物理命题检查和 1 个端面算例。新增检查核对外腿选择数、四标签块的三种配对、原截段张量、完整真实源以及保留修正的中窗双重极限。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2359 项输入摘要均为 `52ae8046df479d09cd548de3337db0379d2b518074197fb4648113a4754f6ef6`，2355 个包对象摘要均为 `d4a61cbd180dd802e7e8464eadb6c5822387fe2e2b0753f16e9c42f6755562d5`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `8e461aabde8db6983cd3e36b732b2803c0737cea23638e91e7213752ba84d251`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8261 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 41 项执行 `#print axioms`，输出摘要为 `114ce60fe2130c218d5b359e9df42402fd7b7c3acac833f13a4e347c63cd0fee`，合并逐项摘要为 `ec9470b99ded4f6da54e89c845dd8017efb944c9eae402ca5f3aeeebd23129bc`。两处均重新联合审计全部 8302 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R17 (149)–(150) 的同点项

- 目标仍为沿原稳态证明验证至 R100 (2502) 的归约。⑥.7 保持开放。
- 本轮关口是 (148) 的二次项中，一个真实四点块同时读取三个同点位置和一条传播行的情形。直接对时间取绝对值会留下增长项。
- 按 (84) 的位置分部得到 [对称矩阵和余项](../../lean/SlabHeat3D/CoincidentWard.lean)，再按 (150) 合并两种微分腿选择，得到同一个带负号的时间导数。
- (151) 需要该导数除以 $\epsilon$ 后的空间平方平均趋零。(152) 对它作分部积分。现有逐点界给一致支配，仍缺该平均极限和生成元接合。
- 限于 (130) 的这类收缩。保留标签、有限板上的矩阵次序和原有增长阶预算。未假设任何低阶项消失。
- 代回后，[能量行上十二项的和](../../lean/SlabHeat3D/CoincidentReturn.lean) 已写成六对导数和有向余项。仍需对整个截段张量逐类计数、积分并与真实源配对。[原中窗](../../lean/SlabHeat3D/MiddleExpansion.lean) 中的带号修正仍在。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 796 个物理命题检查和 1 个端面算例。新增检查核对四位置重合、动量列、两项算子界、剩余两行读同一向量时的标签交换，以及原函数与导数的一致界。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2368 项输入摘要均为 `12594426ed939fe528af0781d110e103e0056735b02b71b88694c3ce1081c87a`，2364 个包对象摘要均为 `5b110ccb8efc383ec1990ea6c6ef2a760e7ba094ec30a15db93e0cb8ec859376`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `cb8b1c6d701de787087005b3cfd058dbb6e77826ae5c76dae78ae02f262f8692`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8302 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 35 项执行 `#print axioms`，输出摘要为 `8213d0929351d6fb66d8e25f0e1471270df5aeb7521244bdfb96776077013e07`，合并逐项摘要为 `c995659a09e8a8968168380d5af6ff93547772c9a0a972bb3b74c0c1727fd771`。两处均重新联合审计全部 8337 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R17 (151) 的空间平方平均

- 目标是 (154) 中真实源对带号修正的配对消失，供 (188) 接 (190)。
- 本轮须在 (150) 的真实导数上证明 (151)，不预设任何消失速率。
- 已将两侧能量矩阵还原为 (125) 的交换极化比较和对角误差，再用 (94)–(96)。[逐式对照](GROWING_CUMULANTS.md#r17-空间平方平均)列出输入及归一化。
- (152) 随后要用这个积分界控制 $L_H Q$。还缺分部、端点、余项，以及从全对称化中汇总各类收缩。
- 测试列固定。小量只逐频率成立，支配界对频率和非负下截点一致。
- 代回 (148) 后，带两条剩余行的同点导数项已有所需归一化 Hilbert–Schmidt 小量。完整二次修正及其真实源配对仍待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 801 个物理命题检查和 1 个端面算例。新增检查覆盖端面与镜像奇输入，并在组合输入上展开原体积平均、频率一致界和带移动下限的原积分。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2382 项输入摘要均为 `c4cf71da2f84482267d01f8080b54e4c7aa556b2129807ae470eff2a621df735`，2378 个包对象摘要均为 `88bfd291f7490dc813265ffd422ce191c663924a98e0b73080ed7bb26f3a4e56`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `e7f396f032d642bca03ff4baa7b557abd6c23a88e81c8726e141c7978596ad04`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8337 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 45 项执行 `#print axioms`，输出摘要为 `d94fcbdb93e8f3b2aceb9bba8e6152ba09fa1b0b61c7ab298fc5589e7d72001f`，合并逐项摘要为 `e6c45483a1a9d3a2d84f63849985ee4a65eead827e0cb33d1d485b7b9c6ddf7a`。两处均重新联合审计全部 8382 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R17 (152) 中的同点类

- 目标是 (153)–(154) 的原源配对，供 (188) 接 (190)。
- 本轮处理 [R17 §4](../rounds/ROUND17_RIGHT_SOURCE.md#L81-L120) 中由 (150) 产生的二次项。必须保留全部标签、原时间截段、镜像奇部和两个端点。
- 已按 (152) 对原行分部，逐项换到能量坐标，按真实详细平衡得到逐频率恒等式。[公式和 Lean 对照](GROWING_CUMULANTS.md#r17-同点项的生成元分部)给出依赖。
- 在 (154) 中，$Q$ 的算子界用于端面秩和四次扰动，$L_H Q$ 的归一化 Hilbert–Schmidt 小量用于二次扰动。两种扰动和原权末端消去尚待代回。
- 此处从 (130) 选出的十二项开始。仍需证明 (148) 的完整分拆恰给这组重数，并支付其余各类收缩。
- 本轮已消除同点类的分部、换中心、范数与生成元小量前提。完整 (152) 以及 (153)–(154) 仍待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 809 个物理命题检查和 1 个端面算例。新增检查展开十二个选择、漂移方向、两端符号、换中心、范数界、真实源相位和原输入的固定频率极限。检查草稿的矩阵参数曾导致类型核对超时，显式绑定后通过。另将八个新增检查临时命名并显式带入所用前提，逐项核对公理，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2401 项输入摘要均为 `4cf996a3c760f687f04dce0492eb881cae25314d6e84ed2fd226a71c3c2e8a61`，2397 个包对象摘要均为 `43a8c7e64313d67545b3c3a1e9f5d2813a15c8609b90e252d993cff4542873ea`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `17ea53aa5ab7c0d2fa7295ac6571575c941419cdd9d1cdddeca5a704054ce8f4`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8382 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 71 项执行 `#print axioms`，输出摘要为 `f93f1b8c58a1804667496803c5d42e1b22755bfcc3c554f25e345194812d7680`，合并逐项摘要为 `bdec5b87e4780af77c21cc783f12d72a6f38d531c569cb460ad71ec7fdb15509`。两处均重新联合审计全部 8453 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① 从 R17 (148) 的六槽和接到 (152)

- 目标是按 (153)–(154) 消去原配对，供 (188) 接 (190)。
- 本轮须从完整截段识别前轮处理的同点项。若先按槽位分类再撤去对称化，单类不具有所需的置换不变性。
- 已证明[全部保留标签求和后的置换不变性](../../lean/SlabHeat3D/Cut148Orbit.lean)，据此在 (130) 的原槽位拆出三类四点块和两对 $\Delta$ 的收缩。
- [真实源等式](../../lean/SlabHeat3D/Cut148Source.lean)把同点类代入 (152) 的分部结果，保留原体积、相位、端点、扰动和各项误差。详见[公式对照](GROWING_CUMULANTS.md#r17-从完整截段识别同点项)。
- 只在求值后的真实多项式上撤去对称平均。没有断言有序张量逐项对称，也没有使用不同次数在真实态下正交。
- 本轮消除了 (148) 到同点类的识别和重数前提。剩余三类二次误差、四次项和源的极限仍须估计。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 813 个物理命题检查和 1 个端面算例。新增检查展开原截段、同点重数、各类余项和体积归一化后的真实端点。检查草稿曾报告占位警告，显式写出矩阵类型并调整实例搜索容量后消失。四个检查另行命名后逐项审计，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2413 项输入摘要均为 `60da632e31c659a6c2b735ac60e433ef0c6d14a10845a47b1a9bddd0161f4b42`，2409 个包对象摘要均为 `b50fda0a00fc800e423b09f43f6e620c8c98fea735c787ca88aefd93afcc12ab`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `41d85696d027669b707efa62600e8e1d2c049cea1246ced55a5da4fe4421d030`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8453 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 50 项执行 `#print axioms`，输出摘要为 `b34c6e94ca1e01752c13f1ca0f02899e1221d71e309284baa17511570a23dfea`，合并逐项摘要为 `d366e76d055ed2eb989a36bfd1381f6b53f348b1db4dbcceaa63730b7103942f`。两处均重新联合审计全部 8503 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R17 §3 的两对协方差差

- 目标是用 (154) 消去 (119) 真实中窗中的低次修正，供 (188) 接 (190)。
- 原关口是 (148) 的双 $\Delta$ 项。每对都须付 $O(\epsilon^2)$，平方图只能产生一次体积因子。
- 依 [R15 (133)](../rounds/ROUND15_SIXTH_WINDOW.md#L67-L71) 连接共轭图，用 Euler 界处理任意选腿和重复坐标，再沿原截段积分。[证明对照](GROWING_CUMULANTS.md#r17-两对协方差差的收缩)列出各步。
- [真实源](../../lean/SlabHeat3D/Double148Read.lean)用该项的均方根界。[组合输入](../../lean/SlabHeat3D/Double148Total.lean)保留端面频率权、波包权和 $n/(n+1)$，每个固定列表先取尺寸极限。
- 保留原时间次序。只消去两对 $\Delta$ 的收缩。其余各项之和的可积性由原积分相减得到，未假定每项单独可积或消失。
- [中窗结论](../../lean/SlabHeat3D/Double148Middle.lean)已去掉双 $\Delta$。下一步仍在①，处理四点块读两条或三条传播行的情形。②至⑥未变，⑥.7 仍是纸面问题。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 818 个物理命题检查和 1 个端面算例。新增检查覆盖任意选腿后的连通偶图、原体积下的系数和真实 Gibbs 界、逐频率带号分拆、移动下限下带原前因子的极限及去掉双 Δ 后的中窗极限。五个检查另行命名并逐项核对公理，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2435 项输入摘要均为 `4ee9ac8b3ec10ac22b5693762a8f734aa80bb9ee836c31606eb18940fa1cd83f`，2431 个包对象摘要均为 `338ce6981a73a1bbd37aedf8b05244e2870112d005bce5eaa05738f69dc15dcd`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `584c795344bb78f461ef4fdff7d059379f6676799ad7d39fad68c28c2f3546b4`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8503 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 84 项执行 `#print axioms`，输出摘要为 `e9fa5d49e56424d34d8807c0796ccf33284fee627dfcef491b9d1525c218a9a9`，合并逐项摘要为 `57a566103314a6aa997f58426e8c38874e5fabe927d78232489b42957ea4bffe`。两处均重新联合审计全部 8587 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。


## ① R17 §3 的两类混合四点收缩

- 目标仍是原板 (119) 经 (154) 接 R21 (190)，保留固定测试、尺寸上极限、撤去测试的次序。
- 本轮关口是 (148) 中读两条或三条 $i$ 腿的四点连通块，供 (152) 的小误差及 (154)。
- [原文和逐步对照](GROWING_CUMULANTS.md#r17-两类混合四点收缩)给出相对位移求和、实际传播行衰减、逐元积和对角读取。
- [两类系数和真实范数](../../lean/SlabHeat3D/Four148Bound.lean#L19)已在原归一化下得到 $O(\epsilon)$。[组合输入](../../lean/SlabHeat3D/Four148Total.lean)保留端面权、波包权和 $n/(n+1)$。
- [中窗极限](../../lean/SlabHeat3D/Four148Middle.lean#L99)仅使用余项之和的可积性。R17 (153) 针对另一个右槽，未在此证明，也未用它替代 (154)。
- (119) 中两类混合项已消去。低次余项从四次与三类四点项缩到四次与同点二次项。完整 (154) 尚未证明。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 822 个物理命题检查和 1 个端面算例。新增检查覆盖对中心一致的四点位移权、常数独立于尺寸和频率的两类范数界、移动下限下带原前因子的组合输入极限、仅余四次与同点二次修正的中窗极限。四个检查另行命名并逐项核对公理，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2453 项输入摘要均为 `a46a9e8a6441c9455d65e5312a9f7a8646e6bc7575fc68de7f8a25da89a9eae1`，2449 个包对象摘要均为 `de1e61065292bbd52d51a0b56370284f91e5104049a05ad1d072a3b69ceef629`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `947bc0da161d717b4683257e9dbeb442a6aabc6c7ee3e2a151cf69b52ee9504e`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8587 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 71 项执行 `#print axioms`，输出摘要为 `df89d7ea842f344e4638cc448c5b8563cf675b3d090b28bddc29f45afd68238b`，合并逐项摘要为 `5395aed23ea37423b66e6d2b87203659bacbae08526e55d09b496555d26e36e9`。两处均重新联合审计全部 8658 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。


## ① R17 §2 的单对收缩与两条同点腿

- 目标是按原纸面证明由 (119)、(128)、(154) 接 R21 (190)。
- 本轮关口为 (148) 中一对 $\Delta$ 读取两条 $l$ 腿时对真实源的配对。
- [标签分拆](../../lean/SlabHeat3D/Quartic148Classes.lean#L27)保留全部重数。[原文对照](GROWING_CUMULANTS.md#r17-四次修正中的两条同点腿)说明怎样把 (131) 的第一次积分代回。
- [原归一化界](../../lean/SlabHeat3D/Quartic148Bound.lean#L31)和[带权消去](../../lean/SlabHeat3D/Quartic148Limit.lean#L40)用于 (119) 的端面与波包组合。系数和真实均方根均为 $O(\epsilon^2\sqrt T)$。
- 尚未取得跨 $i,l$ 和两条 $i$ 腿各自的带权估计。组合输入引理中对这两类所需的前提仍待证明。
- [原式回代](../../lean/SlabHeat3D/Quartic148Middle.lean#L82)后，低次读数剩下这两类和同点二次项的带号和。完整 (154) 待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 826 个物理命题检查和 1 个端面算例。新增检查覆盖原四次系数的三类分拆、在尺寸和频率之前固定常数的两条 $l$ 腿归一化界、移动下限下带原前因子的组合输入极限、保留另两类与同点二次项的中窗极限。四个检查另行命名并逐项核对公理，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2465 项输入摘要均为 `ad9ac63f359ab392acc676993339554d1684db7d998ea704147c7c7b0dcc9089`，2461 个包对象摘要均为 `3018d6c09ecf9aa570c91bf9fcb5855d8529685212dc91571b5901dac8baf396`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `1de7c0a06b65d109c3418cc86b95fd61f0a55b85f49318e6772e8a9122e08bb2`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8658 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 48 项执行 `#print axioms`，输出摘要为 `caafcf9092048f011f39d48a2c988e97440688177854984bd22cbcd11cda5fd7`，合并逐项摘要为 `1d3cb34562c3a01e80a7411b5dcc89481af9b95743f0f217d13e8e71c97500a5`。两处均重新联合审计全部 8706 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。


## ① R17 §2 的跨点四次收缩

- 当前目标是将 (119)、(128)、(154) 按纸面证明接到 R21 (190)。
- 本轮处理 (148) 中 $\Delta$ 读取一条 $i$ 腿和一条 $l$ 腿时的真实源积分。
- [原文与逐步对照](GROWING_CUMULANTS.md#r17-跨点四次收缩)从物理坐标的绝对行列和得到两条边逐元积的衰减，再接回四条自由腿。
- [跨点界](../../lean/SlabHeat3D/Cross148Bound.lean#L23)与[带权极限](../../lean/SlabHeat3D/Cross148Limit.lean#L18)已用于原端面与波包输入，保留 $\epsilon^2(n+1)$ 和 $n/(n+1)$。
- 跨点项的积分衰减来自两条不同的原标签。两条 $i$ 腿不能直接照用此界，仍须按 (121) 处理。
- [回代 (119)](../../lean/SlabHeat3D/Cross148Middle.lean#L89)后，低次频率积分由三项缩为两项。完整 (154) 待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 830 个物理命题检查和 1 个端面算例。新增检查覆盖物理协方差差的绝对行列和、在尺寸和频率之前固定常数的跨点归一化界、移动下限下带原前因子的组合输入极限、仅保留两条 $i$ 腿与同点二次修正的中窗极限。四个检查另行命名并逐项核对公理，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2475 项输入摘要均为 `57b017c4113976dfccf283268e61c9b5e138dba9a1f9d3be73bc8b11e2ab6d45`，2471 个包对象摘要均为 `8c52dfa55cf4ab6a402f0c7d8b18443cb0222866e7e0624fe142a404e7f4d6f0`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `7bf1bb7bd54c97260fd0e5c339f3f5d5ce07b37eec8342c8d8f025eb3d252eb4`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8706 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 32 项执行 `#print axioms`，输出摘要为 `4e3bf7952e0b0d305319cee2464b985bdb6096c7fb168b0538bdc8be6081fdb2`，合并逐项摘要为 `1617841f085cc76c7f4effde90228d024c2c1dac1532b1d6082e88cf1b58f082`。两处均重新联合审计全部 8738 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。


## ① R17 §2 的最后一类四次收缩

- 当前目标是把 (119)、(128)、(154) 接到 R21 (190)。
- 本轮处理 (148) 中 $\Delta$ 读取两条 $i$ 腿时的真实源积分。
- [原文与证明对照](GROWING_CUMULANTS.md#r17-两条-i-腿的四次收缩)给出行矩阵的算子界、镜像奇性、换回谐 Wick 的误差和 (121) 的应用。
- [原组合输入](../../lean/SlabHeat3D/Inner148Total.lean#L90)保留端面密度、波包系数和 $n/(n+1)$。对每个固定列表先取尺寸极限。
- 积分行矩阵只需有界。趋零来自额外的协方差差及谐四次式与真实源的配对。此步没有消去同点二次项。
- [回代 (119)](../../lean/SlabHeat3D/Inner148Middle.lean#L86)保留 $\epsilon^2(n+1)$、六阶时间积分和同点二次项的符号。完整 (154) 待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 835 个物理命题检查和 1 个端面算例。新增检查覆盖原标签分拆与行矩阵界、换回谐 Wick 的配对误差、统一常数和逐频率界、带原前因子的组合输入极限、只剩同点二次修正的中窗极限。五个检查另行命名并逐项核对公理，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2492 项输入摘要均为 `11f4005693f4e642c341bdffb45a8373f8dda969282d1b2635534d3fa322cff5`，2488 个包对象摘要均为 `ba14925f37487418308ec30f497981c88074f5efa266cbc90c108098bafe5c17`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `4dfa14395e54d8c44f0696f6ff0c94392e9f122a57cc0b1dffc4a954b4559f7d`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8738 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 62 项执行 `#print axioms`，输出摘要为 `e98f6a77aa603aa2edf96ef41c94dfece69a7e07a9bd42ee7fb3266c972952d1`，合并逐项摘要为 `650c80a2de0b8c864842494178a86b5d7308e2d86c05fb5eb08fb6d78bcbc4c7`。两处均重新联合审计全部 8800 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。


## ① R17 (152) 接 (154) 的两个源端点

- 当前目标是把 (119)、(128)、(154) 接到 R21 (190)。
- 本轮处理真实详细平衡产生的 $[Q,e^{i\xi T}P_T\sigma-\sigma]$，固定原板、原浴与 $T=Bn$。
- [逐步对照](GROWING_CUMULANTS.md#r17-同点二次项的两个端点)给出原标签的线性、非负时间平移、末端相消与初端秩界。
- [末端定理](../../lean/SlabHeat3D/End152Total.lean#L33)与[初端极限](../../lean/SlabHeat3D/End152Limit.lean#L30)均用于原端面密度与波包列表，保留 $n/(n+1)$ 和 $\epsilon^2(n+1)$。
- 末端在频率积分后逐板为零。初端对每个固定列表在尺寸极限消失。$E_2$ 自身包含的分部端点仍保留。
- [回代 (119)](../../lean/SlabHeat3D/End152Middle.lean#L84)留下六阶时间积分及 $[E_2,S_\eta]-\epsilon[BQ,S_\eta]$ 的积分，先取尺寸上极限，再撤去列表。完整 (154) 待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 840 个物理命题检查和 1 个端面算例。首次整包构建发现整理局部记号时残留的一行，修正后两份检出均通过。新增检查覆盖真实末端逐板相消、带号动量对角和及端面秩界、逐板配对符号、初端乘原前因子的极限和回代后的中窗极限。五个检查另行命名并逐项核对公理，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2504 项输入摘要均为 `e804620477234457bfcddebf50f6b44179712c1a8d246affbde82633c9da5968`，2500 个包对象摘要均为 `fadb36ccc308b155f125ef0ca42ff3c2470cffffdc76a25ce5257c864f191b00`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `f02f716b9e859928de616b07a29b50c3c113a043da0047bc78d9b085402cdf3a`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8800 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 39 项执行 `#print axioms`，输出摘要为 `1e7fc7594afa783d8ca36547de43938ddc12c9ead348bff32f84578ed43ae239`，合并逐项摘要为 `2714a0e8ba17dbc0abbfa27f5b09a2d80c85d29e761c80f5b6bcb36e67fa9d91`。两处均重新联合审计全部 8839 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。


## ① R17 (154) 的误差和扰动四次部分

- 当前目标是把 (119)、(128)、(154) 接到 R21 (190)。
- 本轮处理同点修正中的 $[E_2,S_\eta]$ 及 $-\epsilon[BQ,S_\eta]$ 的四次 Wick 部分。
- [原文与机器证明对照](GROWING_CUMULANTS.md#r17-误差和扰动的四次部分)从 (152) 控制完整误差，从 (120)–(121) 控制三条同点位置腿与一条有界行的谐 Wick 测试。
- [同一组原权](../../lean/SlabHeat3D/Error152Total.lean#L89)分别用于两项，保留端面密度、波包系数、$n/(n+1)$ 与 $\epsilon^2(n+1)$。每个固定列表先取尺寸极限。
- 对角二次项的逐频率小量还需要 (151) 与谐伴随恒等式。四次项的估计没有给出该小量。
- [回代 (119)](../../lean/SlabHeat3D/Force152Middle.lean#L88)只留下六阶时间积分和 $-\epsilon[(BQ)_2,S_\eta]$ 的积分。完整 (154) 待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 846 个物理命题检查和 1 个端面算例。新增检查覆盖完整误差界、四次张量和行估计、分拆符号、两个分别带原前因子的极限及回代后的中窗公式。六个检查另行命名并逐项核对公理，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2515 项输入摘要均为 `0da7d31498737142692cbebc8fd8741b5d0cbcd8c3ee12520302b05f95f18976`，2511 个包对象摘要均为 `99e347099b6eaee719b020801dfccdc0e097d37dadc53cf83d3e4b21f2ab7e8d`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `4a2ba2005b8be22ca68b9b5f6bec014faa52a6220602e6f61587ff13248c280b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8839 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 42 项执行 `#print axioms`，输出摘要为 `e107d3e2db5d471e26854752cb899423c32e8d00c9007aaad17be5bc43588297`，合并逐项摘要为 `6d70aceeabb0be6ca38be5f1632f0e6a71faddd3875a754bead0ac69682e992b`。两处均重新联合审计全部 8881 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。


## ① R17 (154) 的真实源配对

- 目标是 [R21 (190)](../rounds/ROUND21_MACRO_DENSITY.md#L137-L146) 中的原中窗等式。
- 本轮处理 [R17 (154) 前的二次对角项](../rounds/ROUND17_RIGHT_SOURCE.md#L117-L120)。上轮已消去其余低次项。
- 用[谐伴随恒等式](../../lean/SlabHeat3D/Low152Adjoint.lean#L21)和[归一化矩阵估计](../../lean/SlabHeat3D/Low152Size.lean#L35)把对角均方根接到 (151)。[真实源](../../lean/SlabHeat3D/Low152Power.lean#L61)使用原 Gibbs 协方差。
- [固定频率极限和支配收敛](../../lean/SlabHeat3D/Low152Limit.lean#L23)用于同一组原权。[带号合并](../../lean/SlabHeat3D/Right154Limit.lean#L57)所需的可积性由已有换序给出。
- 只取本路径所用的左端 $U=0$。不主张谐右槽 (153)、任意移动切口或真实六阶积分已消失。
- [原式回代](../../lean/SlabHeat3D/Right154Middle.lean#L37)给出每个规定列表的 (154) 和去掉全部低次修正的 (119)。还须对真实六阶积分应用 (188)。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 852 个物理命题检查和 1 个端面算例。新增检查覆盖谐伴随负号与因子二、物理体积归一化、真实协方差估计、生成元源界、固定频率极限、展开原权后的带号消去及中窗回代。六个检查另行命名并逐项核对公理，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2525 项输入摘要均为 `21187855f60466474cd976338932da37a5507db96fa794c16bce673f58443bfc`，2521 个包对象摘要均为 `325850a658e734ee80db14caab29f8d83bf35362e8b5f4644c2f5b76e9d25568`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `c92690264ebb07acdf5c2f93f160739ffedbb432e1c693b6b5548ed22b72873c`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8881 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 24 项执行 `#print axioms`，输出摘要为 `cd0fb9b67ae19a453da33e25f9c4472326d14c606634e8fc1c09a8aec3ed9418`，合并逐项摘要为 `ed3d588fcbeabc0782d48ab00ab4eb9d79317d7b0a43e17a7c51cc5d9e663b18`。两处均重新联合审计全部 8905 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。


## ① R21 (188) 与 (190)

- 目标是 R24 (227) 的原净热。上轮已把中窗误差归到真实六阶时间积分。
- 本轮按 [R21 §§5–6](../rounds/ROUND21_MACRO_DENSITY.md#L110-L146) 处理同一组列表的短段、长段与重标度。
- [逐板权重和带标签读数](../../lean/SlabHeat3D/Macro190Input.lean)接到已有增长阶估计。每个固定列表可有自己的常数和趋零序列。
- [原式与证明对照](GROWING_CUMULANTS.md#r21-合并输入的宏观密度和中窗公式)保留 $n/N$、$\epsilon^2N$、真 Gibbs 配对与先尺寸后列表的次序。
- [原六阶配对](../../lean/SlabHeat3D/Macro190Source.lean#L32)已与微观时间积分逐板对齐。长段宏观积分与它相差趋零。尚未证明该配对本身趋零。
- [回代 (190)](../../lean/SlabHeat3D/Macro190Middle.lean#L60)还给出固定列表的最终误差界。下一步是 (186) 接 (200)。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 856 个物理命题检查和 1 个端面算例。新增检查展开原端面权、波包和、截点与前因子，核对 (187)、(188)、(190) 的尺寸上极限有界性与极限次序，以及通往 (200) 的真实六阶配对。四个检查另行命名并逐项核对公理，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2536 项输入摘要均为 `5d06cd1b456aa47efb92ee49cbcd79c1a1b06bb2e3d8ccd35ba36785f7dbc636`，2532 个包对象摘要均为 `6499631a34d42f8006f9ce48d301b176e983c530ccc27a32014472c0591f7854`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `45c14bbcb052450298e2e40d700f3641fda186e9cbf1605701e4f7289fccf4c4`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8905 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 27 项执行 `#print axioms`，输出摘要为 `b5c5a397fa1e4e47e63681e38179697a9eb55acbc7f84358f5d24d6d9441e942`，合并逐项摘要为 `adb767ac3a4a67938970b01b3c11deea1938313f2e2d4c4892ea4456461723c7`。两处均重新联合审计全部 8932 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 (200) 的带号截断和 (191)

- 目标仍是 R24 (227) 所需的原中窗净热。保留 R21 (190) 的列表次序和前因子。
- 本轮关口是 [R22 §6](../rounds/ROUND22_LOCAL_CONTACTS.md#L126-L149) 在同一原输入上撤去高层，以及固定层消去所需的 [§1](../rounds/ROUND22_LOCAL_CONTACTS.md#L15-L24)。
- [按 (186) 截断](../../lean/SlabHeat3D/Tail200Limit.lean#L47)，再按 (191) 对每次升阶[保留标签并重组](../../lean/SlabHeat3D/Layer191Normalize.lean#L56)。
- [逐标签的可积支配](../../lean/SlabHeat3D/Layer191Physical.lean#L34)供固定层配对使用。仍需 (193) 的偏移读取与 (192) 的混合消失。
- 只控制原带号差，未逐频率删尾，未用谐源替代真实源。固定层估计无需对增长层数一致。
- [代回 (190)](../../lean/SlabHeat3D/Tail200Limit.lean#L61) 后只需按原次序消去保留层。将它们改写为 (199) 仍待 (194)–(198)。[详细对照](GROWING_CUMULANTS.md#r22-带号截断和固定层标签)。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 860 个物理命题检查和 1 个端面算例。新增检查展开原端面权、波包和、初始 Appell 修正、逐层平均与真实余项，核对两重极限、上极限有界性、(191) 的幂次和逐标签可积上界。四个检查另行命名并逐项核对公理，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2551 项输入摘要均为 `0bfe3db8ebeb3a831e00f5cf8b42548e32edec7986ede414d862ef0539d7a3cd`，2547 个包对象摘要均为 `dbaad93878de92cd394fe7d81974d1467066b2004a01cec34866cf5bd2428720`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `7aa1871d1a0373be2ae0b42bf115b5416b980e181948355cd39f8a1bd5dc77f0`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8932 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 32 项执行 `#print axioms`，输出摘要为 `51f2fd46150397ac30c7a2e371916ccf93f751f300e79813b7eb843862e4ac17`，合并逐项摘要为 `8d1a286a2e068cb39943962740b73bb675f70a6ffbc441a42750dd9ddeec711f`。两处均重新联合审计全部 8964 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 (193) 与 (192) 的两旧腿情形

- 目标仍为 (190) 中真实宏观积分的消去，通往 R24 (227)。上轮已按 (186) 截断到固定层。
- 本轮处理 [R22 §2](../rounds/ROUND22_LOCAL_CONTACTS.md#L26-L45) 所需的偏移读取和额外时长。
- 按 (177) 的两种情形分别保留延时衰减和上一层的平方积分，代入[真实输入与原时长](../../lean/SlabHeat3D/Read193Physical.lean#L34)。
- [(197) 的下降读取](../rounds/ROUND22_LOCAL_CONTACTS.md#L108-L117)可用两旧腿消失。含新腿时可先删晚时段。尚缺一新一旧的固定时间局部化和 (198) 所用的零时读取。
- 仅在行范数估计中延拓平移，物理配对限制回开板。界按固定层和固定列表给出。详见[对照](GROWING_CUMULANTS.md#r22-偏移读取和两条旧腿)。
- (192) 现只剩一新一旧的有界时间部分。两新腿的同组返回仍须保留。尚未证明 (200) 或宏观积分消失。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 865 个物理命题检查和 1 个端面算例。新增检查核对开板偏移的物理行、两个衰减因子的极限、(119) 原权与时长、(192) 的两旧腿极限和晚时截断。五项检查另行命名，在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2566 项输入摘要均为 `6d9eca7461eaa04149877209a85a1c0237f48f53e565a5cfdf319b34dee27c88`，2562 个包对象摘要均为 `f49f1781427a1714a7d7c937e259c5b488f5333f0ca88144987e9aa8481a4bdf`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `046e75be2243dac6515e2f314bb5b692c576e38f9d205211e505cb95833c75a1`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 8964 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 56 项执行 `#print axioms`，输出摘要为 `dd4818776c790dd0a2a3ef73ce271792a43766d6a43b3ca049ed3b68fb3adef6`，合并逐项摘要为 `e6c6477786700cc1e228fe7f95db49f60dac1b5512f8764ec65fe35829d553e7`。两处均重新联合审计全部 9020 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 第二节的有限距离矩阵

- 目标仍是把 (192) 和升阶处的三腿读取接到 (197)–(198)，再回到 (200)。
- 本轮关口是 (193) 后一新一旧证明所需的统一算子范数逼近。
- 依原文用 pinning、局部刚度和连续谱演算，保留开板距离，先选误差和多项式。
- [出生时的两种实际读取](../../lean/SlabHeat3D/Read192Birth.lean#L53)已用上逆和逆平方根。正平方根待接固定时间的生成元。
- 本轮止于单体矩阵。行张量积、上一层偏移、三腿与支配积分仍需证明。
- 回代后，零时两矩阵已有尺寸一致的有限距离近似。①仍未完成 (192)，②至⑥未变，⑥.7 仍是纸面缺口。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 869 个物理命题检查和 1 个端面算例。新增检查核对两个根和逆的多项式支撑及误差、零时新腿原式和两种读取对任意向量的平方和界。四项检查另行命名，在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2570 项输入摘要均为 `4329008cecc91ec6bc58bd0118b5d16a9ca5203a007fc69c43feae17d3ea276d`，2566 个包对象摘要均为 `ccdc8a937d8b0efcc22f054d68b649903c4ce2c851199df2ee1bd77364e3c62f`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `911817dd883939c60b66244cbb1b4dbd72556d4c26d82ff7376981bee66741ae`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9020 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 10 项执行 `#print axioms`，输出摘要为 `c11fc95a05bd00d5c1620e74da34c279cf1da13a3cb49d6dc37f628a651dd8e3`，合并逐项摘要为 `d2e251f24a82d09adbd162328152a6ff0654732f9b725e7c7b56706ccd4d194d`。两处均重新联合审计全部 9030 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 固定时间传播和升阶读取

- 目标仍是按原文把 (192) 和升阶处三腿读取接到 (197)–(198) 及 (200)。
- 本轮关口是 (193) 后固定时间的两点矩阵、旧腿初时行和替换误差。
- 从开板平方根逼近出发，按矩阵指数级数控制真实转置传播，保留两端摩擦。
- [实际升阶读取](../../lean/SlabHeat3D/Read192Replace.lean#L54)已使用两行近似和未标记腿收缩。旧行可以按位置、动量展开。
- 本轮止于有限距离项。仍需把位移配对接回上一层，撤近似、积分和处理三腿读取。
- 代回体积归一化后，误差至多是任意给定精度乘上一层归一化长度。①仍未完成 (192)，②至⑥未变，⑥.7 仍是纸面缺口。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 873 个物理命题检查和 1 个端面算例。新增检查核对原系数流与矩阵指数、固定时间传播对任意向量的误差、初时位置和动量展开、原开板偏移与体积归一化下的升阶替换。四项检查另行命名，在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2581 项输入摘要均为 `3f3e25d03ec2fe235c7383a4b66a78154fb72f361bb819fc3a4186e679abf295`，2577 个包对象摘要均为 `c8d3a862dc00592dbc3e6704fc730302f2c83c12ae993d9590e2e95d1f5e078f`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `ed9d81cbdcd37ada465f1c1161fb1b151f14b4765472f3841ad4f0879a96136c`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9030 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 35 项执行 `#print axioms`，输出摘要为 `53aac1699ff856b0d96481e926202467d0347c8b2c83217aee54a31049b77cde`，合并逐项摘要为 `448da06a72eb3c9e2d39affaddf84d5ee329b9bdd8c63f9b1f06342c1343e252`。两处均重新联合审计全部 9065 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 含旧腿的两腿读取

- 目标是沿 R22 (200) 到 R25 和 R100 (2502)，保留⑥.7开放。
- 原关口是 (192) 的一新一旧项在有界时间段上仍未消去。
- 已把有限距离矩阵逐位移接回上一层 (193)，再撤近似并支配积分。
- (196) 可排除含旧腿的指定对，(197) 可选出这样的一对。读第三腿、送回动量行和 (198) 所需的零时断言仍待证。
- 只对固定层、固定频率、固定测试列表作此极限。增长层尾沿用 (186) 的带号控制。
- [原式 (192)](../../lean/SlabHeat3D/Read192Physical.lean#L51) 的两种含旧腿情形已合并。①仍缺 (194)–(198) 到 (200) 的接合和后续步骤，②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 875 个物理命题检查和 1 个端面算例。新增检查核对固定时刻从上一层读取到本层的误差界，并展开真实测试输入和开板截取，核对 (192) 的层数、标签、偏移和体积归一化。两项检查另行命名，在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2595 项输入摘要均为 `a90be9d9f4071f44eec26eaea43885a238b1a993ad8ecc8a77000fec0a5fdda2`，2591 个包对象摘要均为 `15b2fa487064d46494781c089769492299dc2d878c56fe3ca93bd00524107aca`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `81655cdec2813ea6c77e45d2ba19c47d3e13ed023cd2be9dd8a30216b7d8c76e`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9065 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 33 项执行 `#print axioms`，输出摘要为 `ee8f56ada5eed900690a276d620735c3a42cfcb7bee32029f16a3a8c5092449e`，合并逐项摘要为 `25f350c57753ce2763f6671b421a85d2b0e78b1d91659a91dc2220899705e7c2`。两处均重新联合审计全部 9098 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 三腿读取中含旧腿的项

- 目标仍为从真实净热到 R100 (2502) 的原归约，⑥.7 开放。
- 关口是 (197) 的第三腿与动量返回，以及 (198) 在升阶处的三腿读取与位置返回。
- 从含旧腿的指定对出发，用两次有界行作用完成三腿读取与返回。零时另追踪两条旧腿穿过升阶的读数。
- 已把 (192)、(191) 的路径和与原层幂代入 [(197) 的下降项](../../lean/SlabHeat3D/Return197Keep.lean#L28)及 [(198) 的一阶系数](../../lean/SlabHeat3D/Return197Keep.lean#L63)。
- 固定频率和固定层，尚未识别最新三腿的两种矩阵、真实正交投影误差和频率积分。保留 (186) 的带号截断次序。
- 两处均可删去全部含旧腿项。[剩余置换的重数](../../lean/SlabHeat3D/Return197Factor.lean#L26)已化为 $6$，升阶负号仍在张量内。①其余步骤待证，②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 882 个物理命题检查和 1 个端面算例。新增检查展开三次同点读取，分别核对动量返回与位置返回，并检查 (197) 的层归一化和 (198) 的 $-6\binom63$ 系数。同时检查剩余置换和的系数 $6$ 及代回原层后的两条极限。七项检查另行命名，在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2609 项输入摘要均为 `44dd20645df91559cab773575de90b945c8ce198de5b3f770dac3aff757f8401`，2605 个包对象摘要均为 `c91613851dc0b01e5fdb86fd79a85f52fee9f94956fbb1d56ca2f6126d10a464`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `40099bd199d5523e4b021a7650387f8e9b639f4caa50518273e532906aa042af`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9098 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 41 项执行 `#print axioms`，输出摘要为 `475dfccd9ea68948cdbc45bb24bfe119ecb5ef5e6d4e3d5c7c5c47e18ca00196`，合并逐项摘要为 `e071e7737b8357b7f4f38cf30377da318bae78f9a58ca9a67331ddb6a2196434`。两处均重新联合审计全部 9139 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 返回矩阵与固定层积分

- 目标仍为真实稳态 Fourier 结论所需的 R100 (2502) 归约。⑥.7 保持开放。
- 本轮关口是 R22 (197) 的完整传播和 (198) 的位置返回，两项都进入 (199)。
- [最新三腿的同点读取](../../lean/SlabHeat3D/Matrix197Cube.lean#L14)给协方差逐元立方。对全部微分位置求和后，保留升阶负号及其余各腿的同时间传播。
- [带权层积分](../../lean/SlabHeat3D/Matrix197Integral.lean#L36)代回 (197)，[零时读取](../../lean/SlabHeat3D/Matrix197Paths.lean#L44)代回 (198) 的系数。另证 R23 (203) 所需的开板核界。
- 固定测试列表、频率和层数。仍需真实投影和生成元估计、频率支配及与真实源的配对。
- [(197) 左端](../../lean/SlabHeat3D/Matrix197Physical.lean#L27)除以 $(\sqrt n)^{l-1}$ 后趋零。[(198) 的系数](../../lean/SlabHeat3D/Matrix197Physical.lean#L54)已化为正号位置返回。②至⑥均未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 889 个物理命题检查和 1 个端面算例。新增检查展开两个返回矩阵、逐位置传播与零时恒等作用，核对 (197) 的下降乘数和层幂、(198) 的正号系数及开板核界。七项检查另行命名，在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2617 项输入摘要均为 `581756b32e7ed6bb38b424b20b5a6450bd0138f263100a290a0c96b10474a742`，2613 个包对象摘要均为 `dabf3eefaf9844e173da372312eb99c1826dd67550a641a8c2aee804c6ecd81f`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `c36effa176a57994378702055d4a0b6a3f5bf8219f7d0b4c276cb401dae09262`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9139 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 21 项执行 `#print axioms`，输出摘要为 `42514185cc7e35caba01aeffe318fc3c23cd3898f091f060c3a8a9ca07d1dbfd`，合并逐项摘要为 `557126d8450c35fcf82edc4256d2f6930475ad0ee44d88558e6c09fb83a1072f`。两处均重新联合审计全部 9160 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 真实六阶投影

- 目标仍为原板真实净热到 R100 (2502) 的纸面归约。⑥.7 开放。
- 本轮关口是 [R22 (198)](../rounds/ROUND22_LOCAL_CONTACTS.md#L117-L123) 从三腿系数到真实正交投影。
- 用四点累积量和剩余谐配对选出三对一插入。在 R21 的整块估计中一次处理全部低次，保留真实 Gram 逆和体积归一化。
- [投影余项](../../lean/SlabHeat3D/Cross198Projection.lean#L53)与上轮位置返回合并，给出 (199) 的正号首项。仍须在 (200) 中与原源配对。
- 固定 (119) 测试列表。已证逐频极限和与板尺寸无关的可积支配，未对增长列表取一致极限。
- [(198) 原式](../../lean/SlabHeat3D/Cross198Physical.lean#L40)及[支配](../../lean/SlabHeat3D/Cross198Dom.lean#L35)已验证。①其余缺口见上表。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 894 个物理命题检查和 1 个端面算例。新增检查核对低次一阶消去、六到四阶乘权、真实投影误差、展开 Gibbs 积分与体积后的 (198) 和可积频率支配。五项检查另行命名，在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2636 项输入摘要均为 `79070881528cc7fbbb825038a4e11526bb08da4a8f3bd0f9660145be01277ec0`，2632 个包对象摘要均为 `c1b1648f276ee5d4b34e70ec9736f925c2465e53fe8f12ad9c53f4f3a08779ff`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `69fa68c0e8f9295b5313500b34c832912ae3bfc2dcce25297ab4d11186d9f663`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9160 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 56 项执行 `#print axioms`，输出摘要为 `fae649431c2e0318a5d6c458dd803a0c268ac1e53955ecc996fc8bf3650a5edf`，合并逐项摘要为 `baef3033107d74f088798346a47a9f126ca28b6513f0229f5bac0066a19dd531`。两处均重新联合审计全部 9216 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 真实下降

- 目标为原稳态 Fourier 主结论所需的 R100 (2502) 归约。⑥.7 保持开放。
- 本轮只推进①中 [R22 (195)](../rounds/ROUND22_LOCAL_CONTACTS.md#L73-L82) 的真实下降。
- 从 R20 伴随式证明[反演正号](../../lean/SlabHeat3D/Down195Sign.lean#L49)，分别控制[两侧 Gram](../../lean/SlabHeat3D/Down195Gram.lean#L51)，按 (191)、(193) 在零偏移重组全部标签。
- [所得算子](../../lean/SlabHeat3D/Down195Board.lean#L37)与 (197) 相同，供 (199) 下降项使用。尚须把层权和真实源配对放回 (200)。
- 固定 (119) 列表和层数，使用原递减窗和完整输入。增长尾继续由 (186) 整体支付。
- [(195) 的余项](../../lean/SlabHeat3D/Down195Physical.lean#L28)已为带可积支配的二阶小量。(194)、(196) 和完整接合待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 897 个物理命题检查和 1 个端面算例。新增检查展开反演后的正号和乘数、真实同阶投影的 Gibbs 等式、(195) 的层权和体积归一化。三项检查另行命名，在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2644 项输入摘要均为 `395c91d5e6342d2b4659bb4548043cbf0029968cf7967c8abd0ef249a81c3642`，2640 个包对象摘要均为 `b62c1592a433dcbd85bc7c284f7c6309fa73e22b40837177875b9235723b54c0`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `c519b9d8fc6ebf967f7baa53f5be0d9035d74fc4594147fe5d448a6d293de040`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9216 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 21 项执行 `#print axioms`，输出摘要为 `6c7589eba52ca213fe0ee72586abbff6c6a3eb33cdf6db00c320b1cbce2b5340`，合并逐项摘要为 `15a4b6ce9c37d246a8f4752d8347ad069c6ddc12ce0f1ce07f75bdad61e16f4a`。两处均重新联合审计全部 9237 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 分离读取与跨槽分拆

- 目标仍为原稳态 Fourier 证明至 R100 (2502) 的归约，⑥.7 开放。
- 本轮推进 [R22 (194)](../rounds/ROUND22_LOCAL_CONTACTS.md#L46-L72) 的分离输入、同阶与低次跨槽选腿，以及末段的一阶乘积。
- 从 (193) 保留两条读取行的平移，先固定矩阵逼近距离，再取尺寸极限。共同格点和自由腿均在原平方和中。
- 用于 (194) 的真实 Gram 方程。已消去 $3\epsilon(E-I)Z$，其中 $Z=\mathsf P_j V_l/3$。仍须把跨槽判别接到扣除一阶后的位移求和。
- 每层和 (119) 列表固定。可积上界不随板尺寸变化。这里的 $Z=o(1)$ 尚不足以直接消去 (196) 中带 $\sqrt n$ 的真实配对。
- [(194) 的分离步骤](../../lean/SlabHeat3D/Sep194Separated.lean#L44)和[一阶乘积](../../lean/SlabHeat3D/Sep194Gram.lean#L29)已验证。单个二点修正、其余块、正交投影和梯度差仍待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 903 个物理命题检查和 1 个端面算例。新增检查核对能量和物理坐标、真实转置漂移、归一化后的偏移读取、同一真实 Gram 上的一阶乘积、跨槽选腿和 Gibbs 积分的分拆。转置漂移的展开检查初次直接化简超时。显式给出次数、展开单腿作用并逐项代入后通过，保留原命题和计算限额。六项检查另行命名，在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2660 项输入摘要均为 `ceb1f8c07406aa012b6051668ac2fb61a4addb0529453bf6434fdd998cf420c9`，2656 个包对象摘要均为 `4525120f124ffffef5f64a58199186f950645ecf14860321fc11838315e3b679`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `b340b4c36ffde4afa9dbec15d1462e175c6864ec70ab506cf0eae4b136e870f0`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9237 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 35 项执行 `#print axioms`，输出摘要为 `5de3734124b4ea32fdbc81bb3633db944f657fc3993c4bc1e7a87665849fec26`，合并逐项摘要为 `a1399189c2a0472188dbad115482401fe04bc0afa29fa422782e454018ebb9a7`。两处均重新联合审计全部 9272 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 全二点配对与求导腿

- 目标为原稳态 Fourier 结论至 R100 (2502) 的归约。⑥.7 保持开放。
- 本轮处理 [R22 (194)](../rounds/ROUND22_LOCAL_CONTACTS.md#L46-L72) 第一条和第三条中全二点块的贡献。
- 从真实能量坐标的跨槽分拆数出全部配对，抵消 $j!$。在求导后剩余的 $j-1$ 条腿上使用相同归一化。
- 将 (175) 的梯度项减去同阶 Gram 作用于谐漂移的项。全二点部分给出所需的 $\epsilon^2\mathsf M_jV_l$，将用于 (199)。
- 对任意次数做张量估计，在 (194) 所需的每个固定层取尺寸极限。可积支配允许依赖层和测试列表。没有对增长层取统一极限。
- [真实固定层估计](../../lean/SlabHeat3D/Pair194Physical.lean#L26)已核验。多点块、低次投影与完整梯度仍未接到逆 Gram。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 908 个物理命题检查和 1 个端面算例。新增检查展开了真实 Appell 积分、跨槽条件、阶乘归一化、能量协方差界、求导切片以及原层上带负号的矩阵乘积。直接展开跨槽条件时两种可判定实例不定义相等。已逐个分拆证明过滤集合相等，保持原陈述。五项检查另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2670 项输入摘要均为 `5561fcb50ec8c44f897cfe36fc8aac0a98ce9ee38cfe25aed44e7e2b672fbdce`，2666 个包对象摘要均为 `3f608a2b7ae9d66e05f16ce9b57755219f5563bcfa5e0911ade11ef8a860b390`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `77ef3d7c28c1ec1d0ff41a5416a6615e9828f19de4f360d3bb1dc2bf4e2df175`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9272 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 36 项执行 `#print axioms`，输出摘要为 `e3b471915097508c6661ae58511c64f9dfeec269080f29dfa4ccb4f9c6a018c1`，合并逐项摘要为 `a7373ae6050def0ade1c092c7b68b425f86bcfb16e556036a7e275e82adfccd8`。两处均重新联合审计全部 9308 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 多点块和纯 Appell Gram

- 目标仍是原稳态 Fourier 结论至 R100 (2502) 的归约。⑥.7 保持开放。
- 本轮关口为 [R22 (194)](../rounds/ROUND22_LOCAL_CONTACTS.md#L46-L72) 的纯同阶 Gram 和到各低次的跨 Gram。
- 依 (58) 保留两次变分的插入点绝对和，再从同一跨槽块抽出指定输入腿的距离衰减。用 (193) 的分离读取估计有限距离部分。
- 用于第二条的低次投影方程和末段左乘真实 Gram。还要按原阶乘权合成低次列，并在第三条保留求导腿及投影梯度。
- 先固定层和测试列表，给定精度后固定距离再取尺寸极限。所有次数共用一个分拆论证，固定层的包络可以依赖次数。
- [纯同阶 Gram](../../lean/SlabHeat3D/Multi194Result.lean#L26)和[全部单个低次输出](../../lean/SlabHeat3D/Multi194Result.lean#L60)已验证。正交化、梯度和逆 Gram 接合仍未闭合。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 913 个物理命题检查和 1 个端面算例。新增检查直接展开原 Gibbs 积分、同阶阶乘和两腿作用，分别核对同阶与低次原层结论、两项有限板恒等式和远距离矩阵界。五项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2691 项输入摘要均为 `ddc353d77bbadb94b462a895cf9f2bc21fedd78760b7bc559eb810ee4be33eb9`，2687 个包对象摘要均为 `69a920898cc712f98523df4601b423021c65504d07747da145c491335ef569ce`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `81992a3a536b1d364670835c3682ecabdeeb903575b4f20b35ea3fe1cfcead82`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9308 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 64 项执行 `#print axioms`，输出摘要为 `0437980361fa1ae6c969237621bd34752eace01a840c63e02172a1b441e54cf3`，合并逐项摘要为 `e15826f69912c4912fe612939be242ca361ea49b10eb28a9413efc9f760fd82b`。两处均重新联合审计全部 9372 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 低次正交投影

- 当前目标为原稳态 Fourier 结论至 R100 (2502) 的归约，⑥.7 仍开放。
- 本轮关口为 [R22 (194) 第二条](../rounds/ROUND22_LOCAL_CONTACTS.md#L66)及其在 (175) 左侧的使用。
- 按原阶乘权合并所有低次，用同一个低次 Gram 逆求真实投影，保留梯度的全部分量。
- [实际调用](../../lean/SlabHeat3D/Proj194Result.lean#L30)在谐漂移上的正交 Gram。第三条仍缺保留求导指标的多点与低次交叉。
- 只取原固定层及谐漂移，保留尺寸、体积归一化和可积频率支配。R21 的增长阶整块估计原样使用。
- [代回结果](GROWING_CUMULANTS.md#r22-低次正交投影)消去了正交 Gram 修正，留下全二点项与负号质量项的比较。尚不能由此单独推出 (194)。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 915 个物理命题检查和 1 个端面算例。新增检查展开投影和梯度的体积归一化 Gibbs 平方积分、同阶阶乘以及负号质量项，核对同一 Gram 上的代回式。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2699 项输入摘要均为 `56fb999d9deddb8ece1b2eeff939e408e5abcca5594863466251117a61c34efb`，2695 个包对象摘要均为 `c9073fd5f963e67ca8e6df357f4ed62a566963b46b77db8d97477164a5ccd1e1`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `730bd752de2d3ed83bb04d5cd1b7bcba68c35d336d5674371f3b7bba15f51701`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9372 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 11 项执行 `#print axioms`，输出摘要为 `9acc6e9d8ba61d744140c0d52c7354dd502d3b3bb6021453f5b0d719d61197da`，合并逐项摘要为 `339a6096a2d695c4ad351c69531356e5d912f4555084264e999fa5d8c4a11f8d`。两处均重新联合审计全部 9383 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R22 同阶生成元展开

- 当前目标为原稳态 Fourier 结论至 R100 (2502) 的归约，⑥.7 仍开放。
- 本轮关口为 [R22 (194) 第三条及末段](../rounds/ROUND22_LOCAL_CONTACTS.md#L67-L71)。
- 把求导指标留在读取平方和内。对两个方向分别用低次正交性，再代回完整 Gibbs 分部配对。
- (175) 的同一 Gram 及其逆给出 (194)，供 (196) 和 (199)–(200) 使用。真实源配对尚未接入。
- 原固定层与测试列表下保留可积支配。高层尾沿用 (186)，移动正宽仍待②处理。
- [完整固定层同阶式](../../lean/SlabHeat3D/Slice194Result.lean#L30)已证，二阶项为负的同腿乘积。[详细对照](GROWING_CUMULANTS.md#r22-同阶生成元展开)。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 918 个物理命题检查和 1 个端面算例。新增检查展开主梯度向低次的投影、真实生成元分部配对及 (194)。最后一项直接核对原层归一化、正交投影方程、能量坐标二点矩阵、两腿作用、同腿负号及体积范数。三项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2718 项输入摘要均为 `92984077d59b1d8f481b7f91b07e91a94ad097f62626c407b5f83bdb7bffaa56`，2714 个包对象摘要均为 `1908bff9b8a70efd60880fc6c719121369b8ba5823b60e9097d1200754af2c21`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `0a442cc3cd7fbe32c7c9e3d585df4950b5fafa8c2fda28d3fc20beb26f2998cf`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9383 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 46 项执行 `#print axioms`，输出摘要为 `3299496b98f3efa32c6ba127b3a27fea9d41bff25522e0b45177f260d6b529b4`，合并逐项摘要为 `eac18451237ead597897aaa734223351e03463d48e9924791d6e8ffcdffa33b0`。两处均重新联合审计全部 9429 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R22 (196) 固定偏移与一次平均

- 目标为 R100 (2502) 以前所选依赖。②至⑥未变，⑥.7纸面开放。
- 本轮处理 [R22 §4](../rounds/ROUND22_LOCAL_CONTACTS.md#L84-L95) 在真实源中的固定偏移配对。
- 已证[一次替换](../../lean/SlabHeat3D/Avg196Source.lean#L28)、[谐平均衰减](../../lean/SlabHeat3D/Avg196Triple.lean#L50)及[带权极限](../../lean/SlabHeat3D/Avg196Physical.lean#L95)。
- [R22 (199)](../rounds/ROUND22_LOCAL_CONTACTS.md#L126-L147) 需要放大后的原层。仍缺原层到带权固定偏移和的算子逼近、余腿平方和、撤限及频率支配。
- 只处理两条同点送回位置腿和第三条物理腿。余腿无逐点局域性要求，固定频率先取尺寸极限再放大平均长度。
- 代回 (196) 后，具有上述表示的各项已可消去，完整左端尚待接入。详见[推导](GROWING_CUMULANTS.md#r22-固定偏移的真实源配对)。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 920 个物理命题检查和 1 个端面算例。新增两项分别展开固定时长替换的三项费用，以及含两条同点位置腿、第三条移位物理腿、复权和体积归一化余腿平方和的真实配对极限。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2722 项输入摘要均为 `f1e6b785a8d72143bb55ee4aa1238d6f9ad200508ffe69f4eedb2f823d116f85`，2718 个包对象摘要均为 `0e329dfbee1ab5e7d578fda65d110dcbd253f1421b7f8877b701a2a5cb1748c4`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `22cc68be02af73e527b7c3f34613e47adc7555d6575adef24e7a250c7b5a2d3b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9429 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 9 项执行 `#print axioms`，输出摘要为 `496b5dfa98f287b7e00a9abcabbaec4f8d29b7aaebd88641aea7de4e0ed54970`，合并逐项摘要为 `49cfc370133156b7e6c19db0801e7a29589fc7db80eb3c45b5f86a5fbad4ab18`。两处均重新联合审计全部 9438 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R22 (196) 整式与原层频率积分

- 目标为 R100 (2502) 以前所选依赖。②至⑥未变，⑥.7 纸面开放。
- 关口为 [R22 §4](../rounds/ROUND22_LOCAL_CONTACTS.md#L84-L95) 放大后原层的真实响应。
- 已从[整块误差](../../lean/SlabHeat3D/Near196Error.lean#L38)接到固定偏移极限，撤近似和时间截断，重组出[完整 (196)](../../lean/SlabHeat3D/Near196Physical.lean#L29)。
- [原系数的带号积分](../../lean/SlabHeat3D/Near196Integral.lean#L27)供 (178) 到 (199) 的固定层相减。其余误差与带号尾仍待合并。
- 只对固定测试列表、固定层使用极限，时间匹配用于积分。保留真实源、二阶一体项与原撤限次序。
- (200) 被积差中的同阶一阶项已可消去。见[本轮回代](GROWING_CUMULANTS.md#r22-同阶一阶项的真实响应)。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 922 个物理命题检查和 1 个端面算例。新增两项直接展开 (196) 的归一化层和原系数下的带号频率积分。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2742 项输入摘要均为 `0451df89fb948bbb3f7e1a69e69c16e6329171ee97639bbd388e7ab4bcdab946`，2738 个包对象摘要均为 `82718f67d15d3b020174d3741b7f923271504a23699211fc4759caf5a19edef2`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `2f6951866280fdcf047d75a0ef4b0ffe623a413db3408979a01d0117d2ab3c5e`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9438 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 61 项执行 `#print axioms`，输出摘要为 `f2f05f9aa7cf8cb7450dca96fa329189840b97f95cd2ca45ec1e371545134843`，合并逐项摘要为 `301d01509a7a7d6facca0e6c384d7405aeca456cad031d73b8941983a42140ea`。两处均重新联合审计全部 9499 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R22 (199) 与 (200)

- 目标为原稳态结论通往 R100 (2502) 之前的必要依赖。②至⑥未变，⑥.7 纸面开放。
- 本轮关口为 [R22 §6](../rounds/ROUND22_LOCAL_CONTACTS.md#L126-L149) 在完整测试输入下的带号配对。
- 已证[逐层相减](../../lean/SlabHeat3D/Join199Layer.lean#L42)、[真实保留配对的可积性](../../lean/SlabHeat3D/Join199Integrable.lean#L56)和[积分差极限](../../lean/SlabHeat3D/Join199Physical.lean#L28)。
- (210) 取 $L_0=L+1$ 调用。短时单腿替换、端面带质量、极化及末层费用仍待证。
- 固定测试列表，先取尺寸上极限，再撤层截断。末端相位在频率积分后消失，保留平均与全程真实传播。
- 代回 (190) 后仍需消去 (199) 的保留读数。见[各项的符号、归一化与撤限](GROWING_CUMULANTS.md#r22-保留层与真实源的配对)。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 924 个物理命题检查和 1 个端面算例。新增两项分别展开 (199) 的完整有限和及 (200) 的真实 Appell 起点、带号积分和极限次序。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2759 项输入摘要均为 `9920b21b0bcf34745f55e792a7b5e72141780c4b12e0dfa57649db21086d6665`，2755 个包对象摘要均为 `14758da4ff9d7998868aed84a3c5c3e71cb2b0f0d07b391107b1016db52e5205`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `b7ac22b9851db969dda4cfd1fa5d76f28cb87cf690e345351365f3d0aad9b053`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9499 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 45 项执行 `#print axioms`，输出摘要为 `8a29811d6856874dd93869b1f256f17f35a5a9b0d698164483ef0bebf9283537`，合并逐项摘要为 `eabd55dfd83725b8ee7c935e660e01156d05cdff50d8fbc814f5135df93ccac1`。两处均重新联合审计全部 9544 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。


## ① R23 (201) 与固定有界时间推论

- 目标仍为沿所选纸面证明核验至 R100 (2502)，⑥.7 的带号积分保持开放。
- 本轮关口是从 R22 (200) 保留配对进入 R23，取得 (202) 和 (207) 所需的两端近似不变性。
- 已证[张量估计](../../lean/SlabHeat3D/Invar201Tensor.lean#L31)、[有序张量上的真实源估计](../../lean/SlabHeat3D/Invar201Dual.lean#L46)和[实际板序列上的共同阈值](../../lean/SlabHeat3D/Invar201Sequence.lean#L26)。
- (202) 还缺单腿收缩的正算子比较。(207) 还缺端面带控制、体内符号和交换子替换。
- 固定任意正层，先分开输入，再恢复原时钟权。短时趋零固定频率，尚未交换时间截尾与尺寸极限。
- 代回 (199) 后已有两端界，保留配对本身尚未消去。见[原式与适用范围](GROWING_CUMULANTS.md#r23-张量与真实源的近似不变性)。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 926 个物理命题检查和 1 个端面算例。新增两项分别检查 (201) 在分开输入和合并输入上的原式，展开真实源、对称化、体积范数和尺寸因子。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2767 项输入摘要均为 `fc7c41604ced3696a644aa4b3262f77045c36dddbb62d1bc110a1efa1d77db6c`，2763 个包对象摘要均为 `dcbe138722c9a1dca73431a12cd3e910c414295cca4b27784338278d501f6026`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `0281d47808b51c814c4acd9f8e35bf3724d5151c415e0c8599076ecd3402b2cf`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9544 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 21 项执行 `#print axioms`，输出摘要为 `cccef9587c2e09008ed71a53dc5e89b59bcbc65313098a92eb3b1fa7f77b24b4`，合并逐项摘要为 `83dba8d2b787ffa4405e71b508971b93fdea6b3acdf703633ad35042e80c4a21`。两处均重新联合审计全部 9565 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。


## ① R23 (202) 与 (203) 回代

- 目标仍为沿原稳态证明核验至 R100 (2502)，保留⑥.7 开放。
- 原关口是把 (199) 中本层静态项和下一层下降合成 (203)，供 (207) 与 (210) 调用。
- 已证[单腿替换](../../lean/SlabHeat3D/Leg202Physical.lean#L26)、[静态展开](../../lean/SlabHeat3D/Local203Static.lean#L31)及[积分截尾](../../lean/SlabHeat3D/Local203Integral.lean#L46)。
- [固定层真实源配对](../../lean/SlabHeat3D/Local203Physical.lean#L29)已接回原频率权。还缺 (204) 端带、体内替换与极化、所需损失率及辅助传播估计和末层处理。
- 只在 (197) 的返回核中替换短时传播。固定层先取尺寸极限，未交换层截断。原矩阵上限和乘法顺序保留。
- 代回 (199) 后，每个固定层的上述两项可用局部矩阵逐腿和代替，积分误差趋零。[详见原式](GROWING_CUMULANTS.md#r23-单腿伴随与局部矩阵)。②至⑥未变。

**本地验证。** 首次汇总时清理局部记号误删了转置前的漂移矩阵缩写，构建失败。已在两处直接写出原漂移矩阵并重新验证。两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 928 个物理命题检查和 1 个端面算例。新增两项分别展开 (202) 的指定腿作用和 (203) 代入 (199) 的带号积分，核对原时窗、矩阵次序、首层和后续层。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2786 项输入摘要均为 `43acde7445d9ca8a1dc3d3fbba29fc191415156169f163503557279c957fb3e5`，2782 个包对象摘要均为 `a4faf4c64e2e2b6cc2f5aeabee1d4909665d89b92a4ad4839aa7d0a2373153a3`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `63a5b5627508c47aea81e8df62bc4d26fb8c84634959730cf023d1db26ca146b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9565 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 65 项执行 `#print axioms`，输出摘要为 `31a330fb579be3259da5fa306a578523f6f6e877875724f3483847a8216a3571`，合并逐项摘要为 `8569cde8417bf5a8b0729b5e9a940cdd7681b7c3a44cf88c40d91ebc4c5216af`。两处均重新联合审计全部 9630 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。


## ① R23 (204) 固定端面带

- 目标仍为核验原稳态证明至 R100 (2502)，保留⑥.7 开放。
- 原关口是 (205) 和 (207) 用到的固定宽度端面带小量。
- 已按原文从单腿耗散、差分和法向递推得到两种分量的结论。见[逐步对照](GROWING_CUMULANTS.md#r23-固定端面带)。
- (205) 还需短时体内替换与两侧尾界，(207) 还需先作用乘子后的替换和配对消去。
- 固定层、固定频率、固定带宽。保留所有自由指标，未引入全板一致可观测性假设。
- 代回原输入后，(204) 在任意指定腿上成立，包括原时钟权合并项。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 930 个物理命题检查和 1 个端面算例。新增两项按法向距离直接展开 (204) 的投影，分别核对分离输入与带时钟权的总输入。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2800 项输入摘要均为 `38ef5f9f53f1fbb97d1c94ea6569f409314d183e1c538d933811f88f4de6d5d6`，2796 个包对象摘要均为 `af3459c258dafaddbb85d6a51d6511b939cb45728d31b8dd2162bd13ca3505ca`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `ba79d9420b1e60be4cbb1d72561808206bea0d50197a9c80475541ab85caf4dc`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9630 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 54 项执行 `#print axioms`，输出摘要为 `4cfc95d6b9b23901c3a4d0a8004236d63e83955d763ab636fb8e4957306793fd`，合并逐项摘要为 `1508dbfacbcbcb9f486bacdfb73b63344d3ad99897939870a04210e60ef16883`。两处均重新联合审计全部 9684 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。


## ① R23 (205) 从开板到短时周期矩阵

- 目标仍为核验原稳态证明至 R100 (2502)，保留⑥.7 开放。
- 原关口是在真实 $V_l$ 上把 (203) 换成 (205) 的体内符号，供 (207)、(210) 使用。
- 已证共同矩阵逼近、远离端面的列匹配、近面误差及[开板到短时周期板的比较](../../lean/SlabHeat3D/Bulk205Board.lean#L32)。
- [有限网格公式](../../lean/SlabHeat3D/Bulk205Symbol.lean#L42)给出下一步要比较的立方和。还缺无限晶格采样、尾界及先作用乘子后的漂移替换。
- 先固定截断再取尺寸极限，保留原开板积分上限和全部自由指标。没有替换真实源或穿越时间传播。
- 已代回两个分离输入和合并输入。[(205) 仍部分开放](GROWING_CUMULANTS.md#r23-短时周期比较)。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 932 个物理命题检查和 1 个端面算例。新增两项分别展开开板与周期板的积分端点、转置次序，以及有限网格余弦系数、体积因子与立方后的 Fourier 作用。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2821 项输入摘要均为 `3e66a596c62c70896ee6c9cd11bf402f0d115bffe5f77064832cfb5bcea09f9f`，2817 个包对象摘要均为 `d4aa55b5c2a7d869b3877fc04acc3072f2351807910833456137758f29e12765`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `e5845046c2cf983c49257c72d5d4697c2f3371747a7b95b3742589a380ad50f0`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9684 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 82 项执行 `#print axioms`，输出摘要为 `2ecf3b72f52439560cd7360e75e2a33598ae13a29e8512ff4209a91fdf408c74`，合并逐项摘要为 `76faae828062f8e4a7d0b6311c92f8355926e76136452aee10f88c69470e8025`。两处均重新联合审计全部 9766 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R23 (205) 撤去截断

- 目标仍是从原板稳态通向 R100 (2502) 前的实际依赖，⑥.7 保持开放。
- 本轮关口是固定层和频率下，原开板局部矩阵能否换成连续符号的直接采样。
- 依 [R23 §3](../rounds/ROUND23_ONE_LEG.md#L65-L83) 验证无限晶格实偶立方和、色散尾界、固定偏移周期化及网格算子误差。
- (206)–(207) 要在同一腿先作用 $Z$。还需极化分块、加宽面带后的漂移替换和真实配对中的消去。
- 紧时间比较先固定 $T$ 再增大尺寸。未对有限周期板主张长时衰减，未将逐频率小量推广到整个频率积分。
- [完整 (205)](GROWING_CUMULANTS.md#r23-无限晶格替换) 已代回两种输入及原权合并，最终式中只剩尺寸极限。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 934 个物理命题检查和 1 个端面算例。新增两项分别展开原合并输入上的开板积分端点及乘积次序，以及无限晶格的 Haar 正负号、立方次序和两行采样作用。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2835 项输入摘要均为 `540a021a71c5edd51c812189458c8cbc3caae0afe17edb90ab0a246859c86024`，2831 个包对象摘要均为 `96df1fd38472c8440afe41008f4c3a40f7fb81b0060ff0fb637bd0531f92b7f3`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `1198f125dc1cc8e9f8021e94a7fa07e043a20b2e5c5304d67f04b4f52e9cff30`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9766 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 45 项执行 `#print axioms`，输出摘要为 `83a42c44a2ffc5581b232cd2558bc168f242483977c805328fc0e09a734d8677`，合并逐项摘要为 `490e475b9c7174009baeeeca3690d297e192399bd1f13611f08ed2bbee8a5420`。两处均重新联合审计全部 9811 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R23 (206)–(207) 与 (210) 的固定层

- 目标是原板稳态到 R100 (2502) 的所需依赖，⑥.7 保持开放。
- 本轮关口是 (205) 后先作用乘子的次序、极化消去及其在 (210) 的实际用途。
- 按 [R23 §4](../rounds/ROUND23_ONE_LEG.md#L85-L103) 识别 $D$、构造 $Z$，用固定宽度的三角多项式加宽 (204)，再用 (201) 两端。
- [R23 §6](../rounds/ROUND23_ONE_LEG.md#L127-L146) 调用的每个保留层已经接通，尚缺最上一层的平均及静态项界、求和与撤截断。
- 小量只在真实配对中使用。固定频率时使用 (201) 次界，可积支配只用首界。未改变长时开板传播。
- [固定层积分误差](GROWING_CUMULANTS.md#r23-极化分块与固定层回代)已趋零，含初始四阶项与下一层下降。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 936 个物理命题检查和 1 个端面算例。新增两项分别展开(206) 原相位及两项系数、(210) 每一固定保留层的初始或静态项、下一层下降及全部作用腿。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2850 项输入摘要均为 `61506b9522330c97ab3c39b24d67031c6ead9330463bae29b1056fbed94af671`，2846 个包对象摘要均为 `2e1794d5143a79a6bc65d449d4dcede8d3fbaca5e016de69d4d93e9389e1c0a5`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `63c621b23f76af9d4edb2b7a268d762ffb84e7b6a9ed60f3d6544f0ac42cd729`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9811 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 52 项执行 `#print axioms`，输出摘要为 `0da91ebb8b6eabfc038ebd64a827c1bd7adabd7fb7f559d2f0f4983aa552ac3a`，合并逐项摘要为 `f3b1749d78cc6b17d21b93c9a68e26e99829e4d86969e9dd41d443e1d4b36a4c`。两处均重新联合审计全部 9863 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R23 (210) 的迭代极限

- 目标仍为原板稳态到 R100 (2502) 的必要依赖，⑥.7 纸面开放。
- 本轮关口是从 (200) 和逐层替换得到原合并测试的 (210)。
- 取 $L_0=L+1$，保留最后一次下降，用 (183)、(184)、(173) 和 (185) 前的求和界支付末层两项。
- [R24](../rounds/ROUND24_DRESSED.md#L250) 直接调用这个极限，还需 (211) 消去固定层的两种读数。
- 先固定测试和截断，带号积分后取尺寸上极限，最后撤去截断。未交换极限，未假定真实半群具有 (209) 的衰减率。
- [原式 (210)](GROWING_CUMULANTS.md#r23-撤去层截断) 已通过 Lean。下一步回到 R24 所需的 (208)–(209)。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 938 个物理命题检查和 1 个端面算例。新增两项分别展开末层平均与静态项的积分估计，以及 (210) 的两个求和范围、全部作用腿和迭代极限。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2859 项输入摘要均为 `eeacc06366312aa44919400cb9c0b801f5c85a08713a78815da935757d9726ef`，2855 个包对象摘要均为 `c6c20e0975dd14d73bc4e553f92c214cc926e9f99516c10f29dc9202a35f6bec`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `61c2946b4abaa8a5022642f329cf7af640202934a145c6840c053f3ae51bbf33`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9863 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 19 项执行 `#print axioms`，输出摘要为 `b7945abeff48cc3ef4672107728f7061ada408c3eda74bae4b58c5171dc2550f`，合并逐项摘要为 `b0d94bc6743a9384da5cb417fc5f43c564bdea79be76efaba6acef542a5672c6`。两处均重新联合审计全部 9882 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R23 (208) 与对角损失

- 目标是原板稳态到 R100 (2502) 所需的依赖，⑥.7 仍开放。
- 本轮关口是识别 (206) 实部与预定共振测度的关系。
- 按 [R23 §5](../rounds/ROUND23_ONE_LEG.md#L105-L118) 加半轴阻尼、展开八项、合并三种共振并按 R6 撤宽。
- [R24](../rounds/ROUND24_DRESSED.md#L18) 使用同一个单腿损失，尤其是 (223) 的系数。还需正下界和辅助传播估计。
- 先证明任意连续测试等式，再得到测度等式。逐点只断言连续代表非负。对角项的计算保留全部交叉项在完整算子中的位置。
- [(208) 与对角损失](GROWING_CUMULANTS.md#r23-损失边际)已通过 Lean。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 940 个物理命题检查和 1 个端面算例。新增两项分别展开 (208) 中两种极化的测度等式和预定形式四个对角平方项的原分母与系数。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2872 项输入摘要均为 `d518dcffae50edaa15621b3a2c1b2af4a43aa23022f32c3ec7a5281d5783cd2d`，2868 个包对象摘要均为 `11d0aa2a01d4a8e56258d30c304431ff35c5bda172d9eedade85e7dfaa55fefb`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `fc77febe36c7ad82d3aac108715df01d5ae69eeb20749a7191dc0396d1ec6c7b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9882 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 36 项执行 `#print axioms`，输出摘要为 `d7eb914e163a67046e9860ee8a5d38321759f04e6d3b5033581de55341a25204`，合并逐项摘要为 `981742e968fcac23da5fe803abe31b9a4ebe46a8e77974470cdc73489b8b792c`。两处均重新联合审计全部 9918 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R23 交换共振与⑤对角损失

- 目标仍是原稳态到 R100 (2502) 的所需依赖。⑥.7 仍开放。
- 本轮关口为 [R23 (208) 后](../rounds/ROUND23_ONE_LEG.md#L118)的严格正最小值。
- 按原文在交换共振点选内部非零偏导，用局部余面积、连续性和紧性。
- [R27 (251)](../rounds/ROUND27_KINETIC_DC.md#L15-L24) 调用此下界。还需控制交叉项及识别零空间。
- [R24 (223)–(224)](../rounds/ROUND24_DRESSED.md#L199-L224) 不要求 (209)。撤回上轮的这项排程，回到 (211) 的多项式逼近。
- [两种极化共用正最小值](GROWING_CUMULANTS.md#r23-单腿损失的正最小值)已验证。①新增证明，⑤新增该输入，②③④⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 942 个物理命题检查和 1 个端面算例。新增两项分别检查交换点的内部偏导和两种极化共用的严格正最小值。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2881 项输入摘要均为 `143de502b9ee12a2130fc64a8651ea66246507183a5fa09c9fcef4dc711cddd0`，2877 个包对象摘要均为 `7675d3edfed1d5dacc9aea25bf6311c022273b220ae7d70691357a4fed3fb343`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `fa51137a17f0ca3e71873d9fa2bb5ca59d3786f54a180984f5625c23e6dcacb5`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9918 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 14 项执行 `#print axioms`，输出摘要为 `b42f490063cc4bf4c0ff013b2004aa1434e9bd56c7cfcab04a2c1fe7dec8de2e`，合并逐项摘要为 `0cbc465fb6c95380a6ce9fa41e0b5eed7da6bda05278922376d82323debaa61c`。两处均重新联合审计全部 9932 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 (211) 的实际输入

- 目标仍为原稳态到 R100 (2502) 的必要依赖，⑥.7 纸面开放。
- 本轮关口为 [R24 §1](../rounds/ROUND24_DRESSED.md#L15-L27) 中可选的单腿乘子、纯相位末段和 (210) 两个系数。
- 在三个余弦确定的紧像上按原式逼近两份实函数，代回裸周期和开板多项式。
- [(211) 的实际输入](../../lean/SlabHeat3D/Poly211Physical.lean#L36)已得到张量和真实配对误差界。[(214)](../rounds/ROUND24_DRESSED.md#L55-L74) 还需独立选取多项式并接入三角系统。
- 两个末段都保留全腿求和和原归一化。仅固定层，误差阈值可依赖频率。没有推出辅助传播的耗散或真实配对消失。
- 代回 (210) 后，两项均已识别为 (211) 的输入乘固定层有界系数。详见[原式与边界](GROWING_CUMULANTS.md#r24-固定层输入的多项式替换)。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 944 个物理命题检查和 1 个端面算例。新增两项分别检查裸周期板上的实多项式算子范数逼近，以及两种输入、两种末段权和全部腿在原配对中的替换误差。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2893 项输入摘要均为 `ba9b4647fcc14cdcd24920beba886e0a82407fd747a0347b9b43fc73fc976ffe`，2889 个包对象摘要均为 `ccd64040a41e0917205f73b09b038975b12c41e64a90319a2fcf467716c8a6cd`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `10eb89559ae79ad37798aa816188e06e73eac2c237b0114a96c40a59a34c9be5`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9932 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 42 项执行 `#print axioms`，输出摘要为 `62ca8dac70e0c85b1e4db7454c0b8349270023b153ce5281b78360153089e208`，合并逐项摘要为 `8a6d4cf09591a3834f1551567dea144761677c6eeb05b47c29e6e0ec977a0d9b`。两处均重新联合审计全部 9974 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 在 (212) 后的时间换权

- 目标仍为原稳态结论所需的 (2502) 以前各步。⑥.7 纸面开放。
- 本轮关口是 (210) 所需的 (211)，原相位在区间两端不消失。
- 已证[时间逼近与真实配对误差](GROWING_CUMULANTS.md#r24-原相位的时间逼近)，保留动量反演、体积和有限板系数。
- 下游 (221) 使用的分阶等价类已与原函数代表对齐。固定光滑测试的趋零仍需 (213) 及后续三角系统估计。
- 固定层、空间多项式和频率后选时间权。未假定端点的 $H^1$ 逼近或对所有频率共用同一个时间权。
- 代回 (211) 后，两种原配对与对应光滑测试之差均可任意小。(211) 本身未闭合，②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 946 个物理命题检查和 1 个端面算例。新增两项分别检查展开动量反演与体积后的有限板时间换权界，以及两种输入、两种末段权和全部腿共用固定光滑测试时的原配对误差。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2898 项输入摘要均为 `84d91d280f91467edf5be24c378c1b8264bd3f097dca5a3ebc4d968e3eec9a51`，2894 个包对象摘要均为 `b75458fe27f4ce2a2f0828dff9aab9e6b585e7937a2f8b75a4989782c1a309ea`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `31b1df456817e51769cb9ddab2670306b5177ef10060c6d2eec44889b462a1a6`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9974 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 8 项执行 `#print axioms`，输出摘要为 `01d8e5620d0eb35e69338119ca789c5dbfdf3030bce5e999af434183ea345c79`，合并逐项摘要为 `5e66031481aafe2e2e775d5dbab9b734022b2b15861509552e537bc884bee19b`。两处均重新联合审计全部 9982 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 同阶漂移的弱估计

- 目标仍为原稳态 Fourier 结论所需、直至 (2502) 归约的全部依赖。⑥.7 保留纸面开放。
- 本轮关口是 (211) 光滑测试消失所需的 (213) 第一式。
- 已证[实际同阶作用的配对趋零](../../lean/SlabHeat3D/Weak213Limit.lean#L24)。原分阶预算同时覆盖升阶，时间分部允许平方可积速度和两个非零端点。
- 下游用于 (213) 第二式的平均差及 (220) 的交换子。尚需分别给出代入系数的归一时间界。
- 仅逐固定层取极限，未推出漂移本身的强范数趋零。上轮换权说明中的体积已校正为 $V=(n+1)M^2$，Lean 一直使用 [slabVolume](../../lean/SlabHeat3D/ClockPair.lean#L18)。
- 代回后，[第一式](GENERATOR_PARTS.md#r24-同阶漂移配对趋零)已闭合。三腿平均及 (211) 仍待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 948 个物理命题检查和 1 个端面算例。新增两项分别检查一般时间速度下保留两个端点的分部公式，以及展开每条腿和时间假设后的 (213) 第一式。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2906 项输入摘要均为 `875485d7432d9b95027972ee0b8b08291bff37569d36c72ee728db67e57ab5a1`，2902 个包对象摘要均为 `ff4e7edadf401c5f11ed13ce8d22dafcd7f4e457beb736a4cc9d9d34f6113c8d`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `81c6976aa16e1df9bbc0651f8cad855641f39175e0188dbc382a91692ce0e838`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 9982 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 30 项执行 `#print axioms`，输出摘要为 `89ad4234d1892d8e09aa31be0f20c2b33e045660078ae30ac6f96fc7cba9b924`，合并逐项摘要为 `fd370683d11a225d20aeb8c0e3037882db87b6819342830b092aaf755a32d252`。两处均重新联合审计全部 10012 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 三条指定腿的弱估计

- 目标仍是原稳态 Fourier 证明直到 (2502) 归约的实际依赖。⑥.7 保持开放。
- 本轮处理 (213) 第二式在 (218) 第三式中用到的三腿结构。
- 已按 (167) 平均，用 (213) 第一式控制差，保留按基点的平方和与一阶时间导数。
- 已按 (196) 和 (121) 处理偏移、分量与端面。下游还需 (214) 起的实际系数界及外层时间积分。
- 仅对固定阶、两条返回位置腿同址的调用取极限。撤去空间截断时固定传播时间。
- 代回后，[两次新腿读取的原配对](../../lean/SlabHeat3D/Triple213Physical.lean#L28)在上述时间界下趋零。(218)、(211) 仍未闭合。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 950 个物理命题检查和 1 个端面算例。新增两项分别检查展开三条指定腿及体积归一平方和后的 (213) 第二式，以及撤去空间截断后含两次读取和第三条传播行的原配对。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2914 项输入摘要均为 `478a8c3163eda5fee38744110a8a64cbec7c3230191d21ce32caa98d7d25663e`，2910 个包对象摘要均为 `f2059f41300e4e30e5b1dd93f317f00669c046a689516565702314b3323b194a`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `1263822ab6f7935bccf05945e5eb1fb4dbe541dfbcb865ff5d70c444eefde1a3`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10012 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 23 项执行 `#print axioms`，输出摘要为 `9b56aa7635bebdb4e2290ea751f74aaf015de82913186e937073ad347a17724f`，合并逐项摘要为 `0de11adcb19a86815c0a9d9494193431a2a4b7853f8d61bbd3771ccd74646129`。两处均重新联合审计全部 10035 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 实际辅助传播

- 目标仍为原稳态 Fourier 证明直到 (2502) 归约的实际依赖，⑥.7 保持开放。
- 本轮关口是 (211) 光滑配对所需的 (214) 实际有限层三角解。
- 已接入独立的 $P$、原始次数和阻尼、真实升阶、零初值及任意阶时间导数，证明开板传播分解与 (216)。
- 下游 (215) 需增长阶读取界，(218) 需用它控制平移、时间积分和尾部。
- 只对每个有限前缀构造解。多项式固定后才用其范数界，未加入开板耗散假设。
- 代回 [(221)](../../lean/SlabHeat3D/Tower214Physical.lean#L24) 后已得到原输入的有限层等式。末层误差和 (211) 仍待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 952 个物理命题检查和 1 个端面算例。新增两项分别检查展开阻尼和真实升阶后的任意阶时间导数方程，以及展开全部腿的 (216) 微观积分式。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2924 项输入摘要均为 `155c8137c736f6163c193fa0c077eafad81d013dde29ab9e3cd2a1e8cc4cc5b6`，2920 个包对象摘要均为 `4709e3c139d87f4ce9173c71fa5739240fb2469bce8f5c18bbb917c27f0f4db9`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `d05127ce9d6162c43389230724c52ace49e0ce42eaf03e50507b536dee4e7412`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10035 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 34 项执行 `#print axioms`，输出摘要为 `e7a976b29afcff1322b7f40abb53d90e4e8732c390e312a0d0cec6fe04781b1c`，合并逐项摘要为 `961c9863b3d0a5e7413ba2256472bfdad42c2ea1b549f6fc4a1eb4a19192db93`。两处均重新联合审计全部 10069 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 局部矩阵与偏移

- 目标仍是所选稳态 Fourier 证明到 (2502) 归约的真实依赖，⑥.7 保持开放。
- 本轮处理 [R24 (215)](../rounds/ROUND24_DRESSED.md#L83-L106) 中读取外侧的局部矩阵。
- 已由共同正谱区间和有限作用距离证明两个幂的指数衰减，再按原文求整块加权行列和，逐腿展开偏移。见[原文对照](ENERGY_SLOT_TOWER.md#r24-局部矩阵与两腿偏移)。
- (216) 读取旧腿时可保留 $t+h$。还须沿历史分配时间，并对三条同点腿使用 (167)。
- 固定多项式和 $\epsilon^2t$ 的上界。常数对板尺寸一致，未把升阶与额外传播交换。
- [两腿估计](../../lean/SlabHeat3D/Local215Physical.lean#L13)已保留体积归一及任意未读腿数。实际 $Z_k$ 的两条 (215) 界仍待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 954 个物理命题检查和 1 个端面算例。新增两项分别检查真实矩阵的指数加权行列和，以及展开体积归一后的两腿读取估计。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2937 项输入摘要均为 `3e37118320569ddca316a74d4e436d691bdf02f373e02d36c2ad3756f9b515cb`，2933 个包对象摘要均为 `7e2e118159951c69424b318978225bed08e801d8fd97ca3655598f41d7ec9cf8`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `9b685c4cebcdd724deaf809350986795e499d13fc61ede172d9fc7afce3ca852`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10069 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 40 项执行 `#print axioms`，输出摘要为 `e29ccb529a84c686932d38761480b52821f8bfd29d0fea4ba053a9308291ecfa`，合并逐项摘要为 `8a032cad906229124b2cd544f537b0bbe3325e3eadf78aeaf05d47d8373a4d07`。两处均重新联合审计全部 10109 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 增长阶全范数

- 目标仍是原稳态 Fourier 证明到 (2502) 归约的必要依赖，⑥.7 保持开放。
- 本轮关口是 [R24 (215) 第一式](../rounds/ROUND24_DRESSED.md#L83-L99)，须保留全部阻尼乘积与原体积归一。
- 已逐腿展开额外指数，用 (167) 的三腿时间平方界，接入 (216) 的真实升阶、阻尼和第零层。见[原文对照](ENERGY_SLOT_TOWER.md#r24-增长阶全范数)。
- 该界控制读取新腿时的上一层全范数，也供 (221) 的末层估计。仍须验证两腿读取和实际误差项。
- 固定原层、时间权和两个多项式。没有要求开板耗散，也没有把常数推广到撤去逼近精度之后。
- [第一式](../../lean/SlabHeat3D/Birth215Physical.lean#L29)已对真实输入和任意增长层数成立。第二式仍缺。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 956 个物理命题检查和 1 个端面算例。新增两项分别检查三条实际新腿的时间平方界，以及展开体积归一和全部阻尼因子后的 (215) 第一式。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2954 项输入摘要均为 `b61de85472fa1ad3660cd3f2371dda13b8c3a52ff0e49727bf413e3c6548988b`，2950 个包对象摘要均为 `d2ba82aa6ac3d838d27f9496f7d86eb9f97cc5e64e2a7c9dab943c3ec454f6cd`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `81586506663f7bad5abe0327e4fd66f48c56253f31127c5cf7f2535a9854d091`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10109 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 57 项执行 `#print axioms`，输出摘要为 `8db524d0fa458b478aef562488fffe71518a3a13467a1597b934150f79bba210`，合并逐项摘要为 `3b74704506511935d04d3e6bdd3119172c92458ebab33c8105dd2c9ae74dd5d5`。两处均重新联合审计全部 10166 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 两腿读取递推

- 目标仍是原三维稳态 Fourier 证明到 (2502) 归约的必要依赖。⑥.7 保持开放。
- 本轮推进 [R24 (215) 第二式](../rounds/ROUND24_DRESSED.md#L83-L107) 中由 (216) 到任意层的估计。
- 已按原文分别处理触及新腿与两条旧腿，接入真实对称升阶、第零层平均和阻尼归纳。见[逐步对照](ENERGY_SLOT_TOWER.md#r24-两腿读取递推)。
- (217) 要用保留的第零层积分，(218) 还要用固定层的时间截断。原输入的初始读取界与统一常数待接入。
- 本轮保留原次数、偏移、体积归一和剩余时长。没有按固定次数另证。
- 代回 (216) 后已得到带初始界的 $Q_k/q_k$ 估计。原序列的 (215) 第二式尚未闭合。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 958 个物理命题检查和 1 个端面算例。新增两项分别检查两条旧腿随时间变化的平方积分界，以及展开读取位置、延迟与阻尼商后的 (215) 递推结论。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2968 项输入摘要均为 `4b5c287fc025335e815a3dea1aa76048ba602e16558b54381633d83199e99792`，2964 个包对象摘要均为 `3e0233b67f1a6a3989a843f1738569c406b4dbcd1deea8c557ae5d326cfc8b7b`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `66cd8426986db36f401e2903e4f72d644d15c1c655fadeee7b5b3cf5347f6485`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10166 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 42 项执行 `#print axioms`，输出摘要为 `f28d4f823be6e86cd2917be9d235ba886488c93b6f607723bb335e0a5f6b5011`，合并逐项摘要为 `a5c85a8e486850c84807ddc6256bbe154bc180e8449ee93c138702f9442a001f`。两处均重新联合审计全部 10208 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 原输入的两腿界与第零层极限

- 目标仍是原三维稳态 Fourier 证明到 (2502) 归约的必要依赖。⑥.7 保持开放。
- 本轮关口是 [R24 (215) 第二式和 (217)](../rounds/ROUND24_DRESSED.md#L83-L114) 在真实初始历史上的成立。
- 已沿 [R22 (193)](../rounds/ROUND22_LOCAL_CONTACTS.md#L34-L42) 接入两种末权、固定多项式和两个原源，统一选常数并对第零层作时间平均。见[逐步对照](ENERGY_SLOT_TOWER.md#r24-原历史与第零层极限)。
- (218) 第一式和第三式的第零层调用 (217)。还要核对三腿下降、时间导数和后续配对。
- 沿原路径使用 $(2B+1)n$ 时间预算。允许任意层，未增加原序列假设。
- [代回结果](../../lean/SlabHeat3D/Seed217Physical.lean#L22)已消去初始读取前提，得到同一常数下的 (215) 两式及一致的 (217)。固定正层含旧腿项仍待证。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 960 个物理命题检查和 1 个端面算例。新增两项分别检查展开物理偏移、体积归一、阻尼乘积和当前除数后的 (215) 第二式，以及将误差容限放在板尺寸和所有读取选择之前的 (217)。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2976 项输入摘要均为 `0369b7cfea3d02141d2f4f6415122b815cac228ea61a68fe78862f2e0e7eed87`，2972 个包对象摘要均为 `98ff39b34d702a870500ed2a3a77351702ce59aa3db70cd0b546ee569d60b81b`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `dc7e432e9106d3a37a3b48cdb054abc7228d63f8b0ba4dfe29ce0c1052d87882`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10208 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 11 项执行 `#print axioms`，输出摘要为 `1943d84e0787e0a8fe4ade5b80031fe0395028f4f2c5a57a009cceea71a7d4cc`，合并逐项摘要为 `dfffa5f81d70ed14dcedbf8878030fa8442dc193d04e6228db7f08dd91bd6a59`。两处均重新联合审计全部 10219 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 第零层下降与谐作用

- 目标仍是原三维稳态 Fourier 证明到 (2502) 归约的必要依赖。⑥.7 保持开放。
- 本轮关口是 [R24 (218) 第一式及同段调用的 (219)](../rounds/ROUND24_DRESSED.md#L116-L157)。
- 已从 (217) 和 (195) 的三腿读取证明第零层下降界，从 (214)、(215) 证明谐作用的逐时和积分界。见[逐步对照](ENERGY_SLOT_TOWER.md#r24-第零层下降与谐作用)。
- (218) 第二式用 (219) 接 (202)，(220) 还要接 (204) 和真实下降误差。上述代入仍待验证。
- 保留原正穿越尺度、体积、输出次数阶乘和实际导数。(219) 只需固定层及截止。
- 已证 [第零层系数下降为 $o(\epsilon)$](../../lean/SlabHeat3D/Down218Physical.lean#L23)和[固定层谐作用为 $O_k(n^{-1/2})$](../../lean/SlabHeat3D/Harm219Physical.lean#L21)。(218) 后两式仍缺。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 962 个物理命题检查和 1 个端面算例。新增两项分别检查在实际对称输入上用 (195) 的正号下降写出的 (218) 第一式，以及 (219) 的积分与逐时结论。两项均展开体积、阶乘和实际导数。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2984 项输入摘要均为 `f1b4231d247cb867b7693dc8ddaa3459740055a5a7a50736503d89403722e002`，2980 个包对象摘要均为 `af38a6a9dc3c3e66792883bbe02985af6efdcd86b2d5a1604aa778656d07fb82`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `9f77d5b9dcdeed08340bd7ff232e9835c8a82d03d4352a1d91511f150a9a9db0`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10219 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 20 项执行 `#print axioms`，输出摘要为 `a54257ca997de25983653943150f1b1a443967799ea487ffe5ad20df6ad34d5e`，合并逐项摘要为 `df3b1e6e01050cc80cd16447feaa8d19dc739434d3d2a1587b309a4919588fb1`。两处均重新联合审计全部 10239 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 含旧腿的两腿读取

- 目标仍为原三维稳态 Fourier 证明至 (2502) 的必要依赖。⑥.7 纸面开放。
- 本轮关口是 [R24 §4 末段](../rounds/ROUND24_DRESSED.md#L114) 供 (218) 后两式使用的固定层加强。
- [有序积分及其导数](../../lean/SlabHeat3D/Old218Piece.lean#L22) 保留新旧槽身份。双旧腿按 (217) 控制平方平均，一新一旧先截时间再用 (192)。见[推导](ENERGY_SLOT_TOWER.md#r24-含旧腿的两腿读取)。
- (218) 第二式须代入三腿下降并恢复对称化和阶乘权。第三式须代入同阶配对。全新腿还要单独计算。
- 本次只取下游所需的零延迟，层与截止固定，允许积分上限、频率、布局与偏移随尺寸变化。
- [原输入的含旧腿读取](../../lean/SlabHeat3D/Old218Physical.lean#L91) 在外乘 $\epsilon$ 前对函数和导数均为 $o(1)$。(218) 后两式整体未闭合，②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 964 个物理命题检查和 1 个端面算例。新增两项分别核对 (216) 有序积分还原时的负次数因子及外乘 ε，以及 (217) 后对原输入、实际导数和全部偏移一致的含旧腿读取。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 2992 项输入摘要均为 `c98b0a69825b7bf76aa645b178e2bfa0b89bfc396d5957ce6ab17e2b790ede5e`，2988 个包对象摘要均为 `1b4dca3f8958e08b89ad800a5b789c5edf596b5146882099704301fe1ab41e3b`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `ba14d14b2aaa0294aeda620a2fa00269bf9afde050c3ef42490de50f4cbaba6c`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10239 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 14 项执行 `#print axioms`，输出摘要为 `a310cb5c5cc9e07f3c1b1db165d6913745a24f73c197692ddd486c27cf6c8461`，合并逐项摘要为 `62f081e58095f58180e233ac5940af0a6454949e5901f299dd53bb3429472603`。两处均重新联合审计全部 10253 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 三腿下降与固定时间积分

- 目标仍为原稳态 Fourier 证明到 (2502) 归约的必要依赖。⑥.7 保持纸面开放。
- 本轮关口为 [R24 (218) 第二式](../rounds/ROUND24_DRESSED.md#L121-L136) 从 (216) 到固定时间积分的步骤。
- 按 (197) 换序并计数，使用两新腿的衰减截时间，去标量阻尼，用零延拓和时间导数固定输入。见[推导](ENERGY_SLOT_TOWER.md#r24-三腿下降与固定时间积分)。
- 后续还须去小矩阵因子，用 (219) 接 (202)，撤截断并恢复原返回算子，才能代入 (220)。
- 取固定层与截止，先选传播时间截点再取尺寸，保留输入和导数的一致性。增长层沿用 (215)。
- 已证[含旧腿下降在阶乘时间范数中为 $o(\epsilon)$](../../lean/SlabHeat3D/Triple218Physical.lean#L23)，全新腿给出 $-6\epsilon$ 倍积分，并已[归到含完整矩阵的固定时间窗](../../lean/SlabHeat3D/Triple218Freeze.lean#L45)。第二、三式仍未闭合。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 966 个物理命题检查和 1 个端面算例。新增两项分别展开 (218) 第二式中保留全新腿积分后的阶乘范数、符号与移动上限，以及截断、去阻尼和时间平移后的两种读取。第二项保留完整矩阵、实际导数和先选时间截点再取尺寸的次序。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 3006 项输入摘要均为 `b7976e6097ed5829fdb8fe0d256c4b8caca4cb1e220691eacf2f23a17d4763e8`，3002 个包对象摘要均为 `b859254bd338656e33cfba57adfbf05e23f6cc947cf2c7ee9c82f36fcf4879e5`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `7722989bc5f787349b203c581f6cefcb11706cc2795b40d9819cebf94299591b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10253 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 33 项执行 `#print axioms`，输出摘要为 `e574a1b6bdf1c2d8dc2cce581d451ed11977c8c5b90bc72c142aa5cfe561e3df`，合并逐项摘要为 `9c7b9acee7bd85398b9b9fab29af625d741f670675574df80c61921982eec0f2`。两处均重新联合审计全部 10286 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 完整返回算子

- 目标仍为原稳态 Fourier 证明至 (2502) 归约的必要依赖。⑥.7 纸面开放。
- 本轮关口是 [R24 (218) 第二式](../rounds/ROUND24_DRESSED.md#L116-L136) 的矩阵替换、开板伴随和撤截断。
- 已按 (215)、(219) 与 [R23 (202)](../rounds/ROUND23_ONE_LEG.md#L28-L32) 识别完整返回算子，见[逐步对照](ENERGY_SLOT_TOWER.md#r24-完整返回算子)。
- [R24 (220)](../rounds/ROUND24_DRESSED.md#L138-L157) 还须将 (194)、(195) 的真实误差接入，并使用 (218) 第三式和 (205)、(207)。
- 结果保留固定层、固定截止、全体原输入、原时间上限和实际导数。返回矩阵的一致界已证。
- 代回后 [(218) 第二式](../../lean/SlabHeat3D/Ret218Physical.lean#L24) 在原阶乘范数中成立，前两式均已验证。第三式未闭合，②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 968 个物理命题检查和 1 个端面算例。新增第一项将 (218) 第二式写回 (195) 的正号下降和实际对称输入，展开积分上限、伴随、系数、体积归一、阶乘与导数。第二项核对同一个开板返回矩阵的一致算子界。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 3016 项输入摘要均为 `357821e536720d3810908b1aa4aa35ce7b8319b8f4b3d9ff35599d92a19e1fe4`，3012 个包对象摘要均为 `255b5f698f7cdfc426738c7f19f73ee59fc9b611393c0c7b279bec80b663a34e`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `b5ec1224c56db589cb902eeba911523982235f4d6144897c1fc1f57c4fdcf01f`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10286 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 23 项执行 `#print axioms`，输出摘要为 `bfdac567692de013149064f1901ff272d8fa6cb9332889a0898b1c8e2227ab9a`，合并逐项摘要为 `13d7ef88a83ef28714b905cf47a83f1aa28640db37bdd6161e0d3396bca059df`。两处均重新联合审计全部 10309 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R24 同阶配对中第零层和含旧腿的项

- 目标仍为原三维稳态 Fourier 路径在 R100 (2502) 累计漂移之前的必要依赖。
- 本轮关口是 [R24 (218) 第三式](../rounds/ROUND24_DRESSED.md#L123-L136)，保留实际配对、耦合和全部输入选择。
- 用 (217) 及其后加强界控制两种读取及时间导数，按 (196) 分拆正层。见[公式与 Lean 对照](GENERATOR_PARTS.md#r24-同阶配对的新旧腿分拆)。
- (220) 第二式调用整个同阶配对趋零。两新腿尚须固定偏移近似、(213) 第二式和时间尾界。
- 正层结论固定层和截止。第零层对截止一致。保留全部置换、体积和阶乘因子。
- 代回后，第零层成立，正层仅余带 $n\epsilon^2$ 的两新腿配对。①未闭合，②至⑥未变，⑥.7 纸面开放。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 970 个物理命题检查和 1 个端面算例。新增两项在实际时钟中展开原同阶作用，分别核对第零层趋零和正层归约。后者核对符号、耦合、升阶倍数、阶乘和按两新腿筛选的置换和。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 3022 项输入摘要均为 `4b340e279b5598a9181973b8dee091e04989ae9ec1d95d2edddb83804487fbe8`，3018 个包对象摘要均为 `f22c976d8588831dcd515261480a8466b335ed4781f2286175e085512244e631`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `50368ee3195080c12713d454a9db0d9025f2198854d79d1ecf4f87b38bfeb1fe`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10309 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 22 项执行 `#print axioms`，输出摘要为 `809b5d8feaa1b9000fac36db6ef325d0467b96058d503985fde85d577741d1c7`，合并逐项摘要为 `658e774726ebb45b8ea3bbf8a98a79c6a957e849f07b8bdc0064b56b0bc5be66`。两处均重新联合审计全部 10331 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R24 (218) 第三式的完整同阶配对

- 目标仍为原三维稳态 Fourier 路径在 R100 (2502) 累计漂移之前的必要依赖。
- 本轮关口是正层剩下的两新腿项，带原时间积分、对称权重和 $n\epsilon^2$。
- 按 (196) 与 (213) 第二式处理固定传播时间，保留输入平移和阻尼，用可积的 $d(t)$ 撤截断。见[原文与 Lean 对照](GENERATOR_PARTS.md#r24-两新腿的完整配对)。
- 下游 (220) 第二式所需的一阶同阶配对已消去。仍要把 (194)、(195) 的二阶精度接入实际分层解及其导数。
- 每个固定层和截止下对全部原输入一致。此处未作随尺寸增长的末层推断。
- 代回得到 [(218) 第三式](../../lean/SlabHeat3D/New218Physical.lean#L92)，连同前两式完成 (218)。① 下一关是 (220)，②至⑥未变，⑥.7 纸面开放。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 972 个物理命题检查和 1 个端面算例。新增两项分别核对所有固定层在原 Gibbs 时钟中的 (218) 第三式，以及保留耦合、置换筛选、升阶倍数与阶乘的两新腿配对极限。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 3033 项输入摘要均为 `ad455aa3c6b15b527489edb4294ab550a7ff8084540f82f7dd82df61f5248363`，3029 个包对象摘要均为 `237335dce22e016607e30eb5c9b62f83621ae7137aac65d86e880fa93b70e877`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `1b62d7a8c5878c3739d2de71669d1b1b241934050db04af962576d118443024d`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10331 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 37 项执行 `#print axioms`，输出摘要为 `dfb40087726f4d6e626dc3552489e980d89815cfed56f9a879f323c9b0f09274`，合并逐项摘要为 `e3ef8eb52385475270bc21f9139317cbb02735d0b47359e502b17211e08168de`。两处均重新联合审计全部 10368 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R24 (220) 首式与相邻层下降

- 目标仍为原三维稳态 Fourier 证明在 R100 (2502) 累计漂移之前的实际依赖。
- 本轮处理 [R24 (220)](../rounds/ROUND24_DRESSED.md#L138-L157) 中 (221) 调用的真实下降配对。
- 将 (195) 的误差写成固定的线性作用，用 (217) 控制曲线及其导数，再由 (212) 接入 (218) 前两式。见[逐步对照](GENERATOR_PARTS.md#r24-真实下降配对)。
- 代入 $E_k$ 后留下正的返回项系数。还须将 (194) 用于同阶作用并接入体内替换。
- 结论对频率与原输入选择一致。固定层的时间配对不能代替逐时能量及导数估计，也没有控制增长末层。
- [(220) 首式](../../lean/SlabHeat3D/Down220Physical.lean#L21)已证，[第二式中的相邻下降项](../../lean/SlabHeat3D/Down220Physical.lean#L63)已识别。②至⑥未变，⑥.7 纸面开放。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 974 个物理命题检查和 1 个端面算例。新增两项展开 (221) 的实际有限层，分别核对 (220) 首式和第二式中带完整返回积分的下降项。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 3041 项输入摘要均为 `9b712de5cb1ee9019c7df19239afed2953e6986d39e9ee3c4a3cb5ec1b9bc651`，3037 个包对象摘要均为 `12a4326f94f461a023dc03fbabb15d46dfa6ba5e1ff0706acc169d11141e6ead`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `bd705eabf1df26c58b609d2de4d903295e7c7c2030f4090c48fb32b92ff3416b`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10368 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 27 项执行 `#print axioms`，输出摘要为 `0e772878bc1f2488c99a3562767ad1b30e24aa91a3c58d3e97b450278555117c`，合并逐项摘要为 `aad69a6ef826704d8d82d934debf5eecf2e2c2064f70829141ab07e0e0c915c1`。两处均重新联合审计全部 10395 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

### ① R24 (220) 完整第二式

- 目标仍为原三维稳态 Fourier 证明在 R100 (2502) 累计漂移之前的实际依赖。
- 本轮处理 [R24 (220)](../rounds/ROUND24_DRESSED.md#L138-L157) 第二式的真实同阶生成元和相邻返回项。
- 由 (215) 在实际层与速度上复用 R22 (194) 的跨槽、正交投影、梯度及整块 Gram 估计。见[逐步对照](GENERATOR_PARTS.md#r24-同阶展开与开板配对)。
- 供 (221) 固定层的 $E_k$。用 (204)–(207) 作体内替换，分别用 (213)、(219) 控制两个乘序。
- 固定层和截止，对频率和两族原输入一致。逐时能量及导数、增长末层另待证明。
- 由[开板配对](../../lean/SlabHeat3D/Same220Physical.lean#L22)得到[完整第二式](../../lean/SlabHeat3D/Same220Second.lean#L21)，只剩 $b$ 乘 $P_{\rm per}-D$ 的配对及趋零误差。① 下一步是逐时能量。②至⑥未变，⑥.7 纸面开放。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 977 个物理命题检查和 1 个端面算例。新增三项核对真实同阶误差、开板配对和带给定极限系数的完整第二式。三项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 3060 项输入摘要均为 `7bfe82b780071df487aca72c64d4bbb559441a38af3b4059e96c1462a2c6fb83`，3056 个包对象摘要均为 `d93c05bc4ae81cf139b23a09a59b468924c62e2e3cd3b2c7dd5c48dc3022bb40`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `c6a43dad4ff038cd0d186e294375e1b3161b1f35fe8737816424b25a3bf9d247`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10395 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 41 项执行 `#print axioms`，输出摘要为 `c0a84c7651ec12b0a5ae8b7c193ab18be7198467f8a8f8858642e5c2d368508c`，合并逐项摘要为 `dd25a13a3d69466e6e4d21e268455d923acd193b9fa86867ce27174ac54354b6`。两处均重新联合审计全部 10436 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 (220) 逐时能量两式

- 目标仍是原稳态 Fourier 证明至 R100 (2502) 的全部必要输入。⑥.7 保持纸面开放。
- 本轮关口为 R24 §5 (220) 第三、四式，原先只有前两式和 (221) 有限层代入。
- 按[逐步对照](GENERATOR_PARTS.md#r24-逐时能量与返回正号)，用两面带和 (219) 控制伴随，在能量内积中去交换子，核对位置行、返回正号和周期误差。
- §7 (223) 用第三式识别相邻层传递，随后的加权能量不等式用第四式。仍须接入真实下降伴随、时间积分和共同子列极限。
- 固定层、固定辅助参数，对全时间窗和导数一致。尚未将固定层的误差估计用于增长末层。
- [第三式](../../lean/SlabHeat3D/Energy220Physical.lean#L21)和[第四式](../../lean/SlabHeat3D/Energy220Physical.lean#L48)均已证，(220) 四式齐备。下一关为 (221) 末层与求和。②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 979 个物理命题检查和 1 个端面算例。新增两项展开复内积，核对真实层和时间导数上的返回等式与多项式不等式。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 3071 项输入摘要均为 `5951e1992b9d0b3a7551683ae6f0e738e24b1a290152e3f43c59cafc9da7e013`，3067 个包对象摘要均为 `96c78e872bc9ccbf1d4b257699f293a5d7c59ef67092d1c7f45a6bfd36f89422`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `8c829015f8fc01d547773000aae8f53fc0bfc703b67747cb9fb89974a6425c6c`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10436 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 42 项执行 `#print axioms`，输出摘要为 `da933d8ec057667a388f3bec8e699685d3c393384acaa0d17cce2b3a8890bdbc`，合并逐项摘要为 `ce3d8e08ce8f5aef94033cb7f12c103265d54a2e4b72b79269f2ea3a87598b04`。两处均重新联合审计全部 10478 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 (221) 增长末层与截断

- 目标仍为原稳态 Fourier 路径至 R100 (2502) 的全部必要输入，⑥.7 保持纸面开放。
- 本轮关口为 [R24 §6 (221)](../rounds/ROUND24_DRESSED.md#L161-L180)。原有有限层恒等式和 (220) 固定层结论，需要在尺寸增长时接合。
- 按[逐步对照](ENERGY_SLOT_TOWER.md#r24-增长末层与截断)，在原文最小截层消去真实末次升阶。用 (176) 的两个投影、(212)、(215) 和 R21 统一预算证明可求和支配。
- 下游 (222) 需要每个保留层都能调用 (220) 第二式。共同子列、层号无关的常数和加权能量仍须验证。
- 辅助多项式和 $K$ 先固定。上界对频率与原输入一致。尚未撤去辅助参数。
- [真实截断](../../lean/SlabHeat3D/Tail221Physical.lean#L23)保留全部相邻下降，给出先定截层再增大尺寸的误差控制。只有①变化，②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 982 个物理命题检查和 1 个端面算例。新增三项分别核对真实末次升阶、按输入层计的两项共同可求和界和展开原式后的截断结论。三项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 3089 项输入摘要均为 `3bcbb2a0eaa29454419018737efc3936109f14b6e14f29eaf9992faf0677d323`，3085 个包对象摘要均为 `dcc1858564b0d7d4d87652805cdd947840e197fda4cdbab8f2a9422bef9863c3`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `6b3e9e139db8e71f6dbff6c4d4bba7b9d97b4ac8cf4df6f4859569626eddc770`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10478 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 45 项执行 `#print axioms`，输出摘要为 `5b137b6a95f8dcfaada0573f44ff0820cea1c5536af1ea53336fd33efa05c4bf`，合并逐项摘要为 `d35f8345883d92f50a5feeb8b793ce354bdbaee8a082ae02b9e33e7d159dca39`。两处均重新联合审计全部 10523 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 (222) 共同子列与上极限

- 目标仍为原稳态 Fourier 路径至 R100 (2502) 所需的全部输入。⑥.7 保持纸面开放。
- 本轮关口为 [R24 §6 (222)](../rounds/ROUND24_DRESSED.md#L182-L197)。由 (221) 截断回到真实读数。
- 按[逐步对照](ENERGY_SLOT_TOWER.md#r24-共同子列与上极限)，在保留层用 (220) 第二式和周期误差，按 (212)、(173) 保留只依赖 $B$ 的常数及 $e^{aB}$。
- (224) 需要同一组 $N_i^2,L_i$。已同时取到两种加权积分的极限，尚须按 (223) 证明系数为一的能量传递。
- 固定 $K$ 与辅助多项式。每层的尺寸起点可以不同。尚未控制撤去参数后的费用。
- [代回 (222)](../../lean/SlabHeat3D/Limit222Physical.lean#L25) 已得可求和的上极限界，(211) 趋零仍待证。只有①变化，②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 984 个物理命题检查和 1 个端面算例。新增两项展开真实输入、截断次序、两个加权积分与原读数上极限。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 3102 项输入摘要均为 `9fa660e73993aab3343dfb7b8a57c980b8ace8e1efdcb54ca71d33f7f4bd2e5c`，3098 个包对象摘要均为 `e5e28b149a17e0d3391ee4f03f1a16ea64526e1c8cc2541bb66709b226632243`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `b9876500d83628050e7e5afda3308e36a8bf6c8328b6b5647280072da74c22a6`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10523 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 28 项执行 `#print axioms`，输出摘要为 `79b3aad00940e4d1749d444c88dd80b6042826b167e7d57af0be645d266d77b0`，合并逐项摘要为 `17b60de212d9577fd54c62daadd896bb636171db50e5764d44674bee0968c160`。两处均重新联合审计全部 10551 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 (223) 相邻层能量传递

- 目标仍为原稳态 Fourier 路径至 R100 (2502) 的必要输入，⑥.7 保持纸面开放。
- 本轮关口为 [R24 §7 (223)](../rounds/ROUND24_DRESSED.md#L199-L210)。须把相邻层的升阶源项识别为上一层损失，准确系数为一。
- 按[逐步对照](ENERGY_SLOT_TOWER.md#r24-相邻层能量传递)，在阶乘内积中代入 (195) 的负伴随、(218) 的下降和 (220) 的返回实部。状态与时间导数都已验证。
- (224) 正层右端已识别。还缺加权能量不等式、零层独立界和单腿损失上下界。
- 对每个固定层和任意实际输入序列，两个逐时比较保留 $b=n\epsilon^2$。只在取加权极限时需要换成 $\ell$。辅助参数仍固定。
- [代回 (222) 同一条子列](../../lean/SlabHeat3D/Transfer223Physical.lean#L23)，第 $i+1$ 层加权源项极限恰为 $L_i$。只有①变化，②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 986 个物理命题检查和 1 个端面算例。新增两项展开 (223) 的两次逐时比较与导数项，并核对下一层加权源项和前一层损失沿 (222) 同一子列趋于同一个值。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 3111 项输入摘要均为 `3d2689be0a344cb4bddcad8533a21ef934d735128f054fcc18a226728cdd853c`，3107 个包对象摘要均为 `bd00fce8a3f387ffe4ef6d7b7e1d8b017963771b5dcfcd57e06d3eb3cfab563b`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `e0faabe7ddd4c9cadb0f521f98c690408558aa33085766bc71406205b508158e`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10551 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 14 项执行 `#print axioms`，输出摘要为 `29bc379d30930435d394a3cde1bee0777b9fc7414d31b3325574c41b584b43ad`，合并逐项摘要为 `691a91ffd04c4b6211400569bddddd25277a9b07a7b090d347bfd4089de011ef`。两处均重新联合审计全部 10565 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 (224)–(225) 加权能量与递推

- 目标仍为原稳态 Fourier 路径至 R100 (2502) 所需的输入。⑥.7 保持纸面开放。
- 本轮关口为 [R24 §7 (224)–(225)](../rounds/ROUND24_DRESSED.md#L212-L230)，要给 (222) 的同一组极限量提供可随 $K$ 使用的界。
- 按[逐步对照](ENERGY_SLOT_TOWER.md#r24-加权能量与相邻层递推)，积分 (214) 及导数，代入谐耗散、(220) 第四式和 (223)。周期网格上逐腿保留 $c=\ell\|\lambda\|_\infty$。
- (226) 需要零层界独立于 $K$ 和辅助多项式。已由原输入与时间测试得到该界，且同一次周期逼近覆盖所有层。
- 输入多项式仍固定。子列和层极限可随辅助参数变化。尚须控制前段乘积、后段总费用并撤参数。
- [代回 (222)](../../lean/SlabHeat3D/Balance225Physical.lean#L25) 已有原上极限界、统一零层界和准确递推。只有①变化，②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 988 个物理命题检查和 1 个端面算例。新增两项展开 (224) 的零层与正层、精确单腿常数、(225) 的两条递推及原读数上极限，核对统一常数与辅助参数的量词次序。两项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 3128 项输入摘要均为 `7aaf243cca75f354cfa7a54f7940b232d140cc0aca37a556a6c322beba978fd6`，3124 个包对象摘要均为 `7f1df5c1950d8e27a8a5a8533a1126254d5804ed1734f8acc6a6ab6d528c05ab`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `ddcc487fb77e6ba8e79b8c69b7df151d010ce52ee73254d44cb9e59467fe6222`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10565 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 32 项执行 `#print axioms`，输出摘要为 `b13de657041c68ede55c2bedec5e780a176af23c550b12bb68f10055183ce339`，合并逐项摘要为 `7ae2952c7e6c548ea51a4ff2e4d29af0ce6723b655761ea38cf1e30c4ef10147`。两处均重新联合审计全部 10597 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。

## ① R24 (226) 与原式的源配对 (211)

- 目标仍是原稳态 Fourier 证明至 R100 (2502) 所需部分，⑥.7 累计漂移保持纸面开放。
- 本轮关口为 [R24 §7 (226)](../rounds/ROUND24_DRESSED.md#L231-L246) 和由此恢复的 [(211)](../rounds/ROUND24_DRESSED.md#L19-L25)。
- 按[逐步对照](ENERGY_SLOT_TOWER.md#r24-撤去截层与恢复源配对)，对数平方余项控制前段，原阻尼控制全尾。两段之和至多为 $C/(K+1)^2$，其中 $C$ 独立于截层和辅助多项式。
- §8 调用的是两种真实输入在原时间与频率下的配对。已撤去时间和输入逼近，仍须带回系数、时钟权及频率积分。
- 尺寸起点可以依赖固定层与频率。没有交换板极限和撤层极限，也没有把逐频率趋零升级为一致趋零。
- [代回 (222)](../../lean/SlabHeat3D/Decay226Physical.lean#L24) 已得光滑读数趋零，继而得到 [原式 (211)](../../lean/SlabHeat3D/Decay226Source.lean#L26)。(227) 待证。只有①变化，②至⑥未变。

**本地验证。** 两份 Lean 4.29.0 检出均完成整包构建，核对 13 个锁定依赖，通过 991 个物理命题检查和 1 个端面算例。新增三项分别展开 (226) 尾和、(222) 总费用的一致界和原式 (211) 的真实输入及逐腿作用。三项另行命名并在最终编译对象上复核，均只用下列三项标准公理。主检出已对本轮新增模块作内核重放。未运行托管 CI。

按前述路径与 SHA-256 规则，两处 3143 项输入摘要均为 `2c60353eac80d99d91a813126e3da36d171df36b506dbe20d475f24de3f3a6eb`，3139 个包对象摘要均为 `6c49b7f5d4793cbace4b2e19e8ad6b65ccc82ccc458a4186a610bd308826aa61`。物理命题、端面算例、联合公理审计程序的文件摘要依次为 `218a553586033b8e70bb1535cc7227ac0680072552c0d81594c22874a7e61afe`、`1284a348ece269ca486f366024f980f949f33f23d5a5c70b9f39fe9f8b44ced9`、`e8c3297293610e3f6c39dcd4e3b59177148d986810a16353f4f6d412978864ae`。

原有独立模块源码和对象未变，聚合入口与审计清单仅追加。前 10597 项逐项输出复用已核对摘要的上轮记录。两处分别对新增 32 项执行 `#print axioms`，输出摘要为 `9e08d80c2e27d9fc03558f8a00b3aadf8a0cb71f5b4e4b9ac7d49397168401ca`，合并逐项摘要为 `13515e03f4825fe4ca49b7cd4386808140c17296cbdd28d7c1ceba078d3f7573`。两处均重新联合审计全部 10629 项，公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。
