# 三维 pinned φ⁴ 晶格的法向 Fourier 定律

研究对象是有正 pinning 的确定性三维最近邻立方晶格，格点势含 εq⁴/4，两个自由端面接 Langevin 浴，横向周期，截面积 M²，M 与法向键数 n 同阶。目标是对真实 Gibbs 准备的单位面积净热，证明有限晶格先取温差导数和 DC、再取 ε²n→ℓ 的响应 G₃(ℓ) 存在，接合真实 NESS，并证明 ℓG₃(ℓ)→K₃,₁₁∈(0,∞)。K 由预定的三维四声子算子 A₃ 和真实法向电流给定。目标处于开放状态。

**最新进展。** [第五十八轮](ROUND58_ODD.md) 证明，原板长记录的整个端面响应可由输运边界通量和体碰撞两部分逼近。两部分的平方范数恰好用尽总量。厚板时，式 (1083) 将首阶响应缩到由奇子空间上的解 $A_-^{-1}v$ 构造的一个非线性面方向，其余部分的平方误差至多为 $O(\ell^{-2})$。对每板先取的真实直流，式 (1107) 仍需比较截面热流和这两类面读数。若只比较厚板首阶，式 (1110) 允许删去上述余项，无须先假设真实热导的阶。

**此前进展**（各轮的待证项按当时状态记录）

[第五十七轮](ROUND57_PAIRED.md) 把同一个体力的动量奇、偶返回放到同一个端面内积中。式 (1064) 证明，相对端面耗散的交叉奇异值大于 $R$ 的方向，合计影响至多是常数乘 $1/R$（另计试探误差）。式 (1074) 用有限静态矩阵只保留端面响应强、相对交叉有界的带号和。式 (1078)–(1079) 还表明，在随后厚板极限，要把真实热导控制到 $O(1/\ell)$，只剩动量奇力的端面响应平方量需要同阶上界。固定 $\ell$ 的带号和与最终系数仍待证明。

[第五十六轮](ROUND56_CROSS.md) 把原板净热的可控时长延长到穿越时间乘 $\exp((\log n)^\alpha)$，其中 $0<\alpha<1/100$。当记录包含的穿越次数在此范围内趋于无穷时，读数趋于预定输运直流。对每板先取无限时间的原目标，式 (1049) 比较同一体力的两种面读数，式 (1050) 删去放大不足的全部方向。剩余奇、偶两侧的带号交叉仍待估计。

[第五十五轮](ROUND55_UPPER.md) 证明，在足够小的固定倍数乘 $\log n$ 的次数上，零频下界仍为零，上界仍趋于无碰撞值，而同一次数的正宽度上下界已趋于预定输运值。式 (993)–(994) 利用相邻振子的共振，逐对消去给定次数读不到的深处力。式 (1016) 将原稳态热导数写为无碰撞值减去剩余平方和，误差按板厚的负幂衰减。仍须证明这个平方和趋于预定的碰撞损失。

[第五十四轮](ROUND54_HIGHER_WEIGHTS.md) 把首次非零下界之后的一段高阶贡献也从真实稳态导数中消去。存在固定 $\kappa>0$，从最低次数一直到首次穿板再加 $\kappa\log n$（向下取偶数），全部贡献合计至多 $n^{-n}$。证明保留高次项降回中央键时的抵消。式 (988) 给出剩余非负和，误差至多 $2n^{-n}$。这项估计针对次数截断，完整热导数的极限仍待证明。

[第五十三轮](ROUND53_TRANSMISSION.md) 证明，按普通总次数夹逼时，任何随板厚次线性增长的截止，零频下界最终都恰好为零。按位置权一、动量权二重新分阶后，首次正下界出现在奇数板厚的 $n+5$ 次或偶数板厚的 $n+4$ 次，其大小为 $n^{-9n/4}e^{O(n)}$。这是对该次数下全部允许多项式优化后的纸面结果。式 (962) 从原稳态导数中消去了这一整段，只剩更高次数的非负增量。仍须在每个固定 ℓ 上证明它们的总和趋于预定输运值。

[第五十二轮](ROUND52_PASSIVE_BOUNDS.md) 给出原直流的单调上下界。任取偶数次，只把最后一阶分别限制为动量偶或动量奇，解两个有限矩阵。所得区间包含真实板和全部满足净功非负的高阶返回。区间宽度还控制真实面响应和跨阶净功。式 (909) 给出随板厚合拢的充分次数，仍然很大。式 (923) 证明四次下界对任何板厚都恰好为零。余下须证明式 (925) 中的中点偏移与两列非负增量的净和相消。

[第五十一轮](ROUND51_STATIC_CUTOFF.md) 给出原直流的显式截断上界。任取固定 $\eta>0$，在微观时间 $n^{(9/4+\eta)n}$ 之后，原热相关的绝对积分小于任意固定的 $n^{-An}$（充分大板）。用同一量级的多项式次数，式 (873) 从有限静态矩阵恢复直流和端面梯度，式 (897)–(899) 允许从最高阶逐层消元。这个上界很大，尚不能用于实际大板计算。仍须证明中间各阶返回造成的带号差 (894) 趋零。

[第五十轮](ROUND50_RESONANT_ACTIONS.md) 给出固定板真实异温稳态的纸面证明。对每块有限板、固定 $\epsilon>0$ 和 $|d|\le1/2$，稳态存在且唯一，在该温差区间有一致的指数能量矩。单位面积浴热和每一截面的零温差稳态导数都等于严格正的准备直流。证明保留了相邻热振子的共振交换，并控制了能量份额变化时的二阶费用。常数依赖板厚。完整 Fourier 定律仍须消去跨尺寸零频差，见式 (868)–(869)。

[第四十九轮](ROUND49_HOT_ACTION.md) 证明，若高能主要集中在距浴 $r$ 层的单个内点，修正能量的净损失率首项为 $c_o E^{1-r}$。在式 (790) 的温差和初始能量尺度下，原总能减半时间除以初始能量的 $r$ 次幂，依概率趋于显式正常数。式 (827) 还从全时间占用估计中消去单点区和一部分彼此分开的多点区。仍须控制其余多点区的加权停留，尤其是相邻和近频高能点。跨尺寸零频差也仍待证。

[第四十八轮](ROUND48_EXCURSIONS.md) 在固定板上把真实异温热流的可控时长从温差倒数的任意固定次幂延长到指数级。对任意长的记录，式 (761) 识别了扩张能量区内归一化后的分布。式 (778) 从稳态接合中排除了反复经过中间能量区和首次进入远区后一段指数长的停留。下一步可直接估计原连续轨道从指定能量面首次降到一半的时间和累计能量权，见式 (781)。这项估计和跨尺寸零点差仍待证明。

[第四十七轮](ROUND47_GRADE_FLUX.md) 构造了范数和端面耗散都有界的多项式近似。式 (719) 给出原解逐阶传递的净功，式 (726)、(728) 控制了增长时间窗对应频带的绝对误差和均方误差。对每块板先取直流，只给一个可计算的内部标量留宽度就能识别辅助方程的电导。撤去该宽度时仍须控制它的正向面响应，见式 (738)–(740)。式 (749) 给出只用原动力学的等价问题，并在全时间积分中消去了一部分近面变量。真实异温稳态也尚待接合。

[第四十六轮](ROUND46_INTERIOR_TRANSFER.md) 将可证明的时间范围推进到任意固定 $0<\beta<1/3$。当 $R_n\to\infty$ 且 $R_n=o((\log n)^\beta)$，原单位面积浴净热在 $R_n/\epsilon^2$ 量级的记录上趋于输运直流。每板先取直流仍有一项内部配对。式 (681)、(709) 给出新的有限阶测试，其各阶范数有随次数指数下降的上界。若真实电导仍有差，内部响应必须满足式 (710) 的放大下界。仍须接合真实异温稳态。

[第四十五轮](ROUND45_FACE_RETURN.md) 证明，对某个依赖固定尺度的 $\beta>0$，当 $R_n\to\infty$ 且 $R_n=o((\log n)^\beta)$，原单位面积浴净热在 $R_n/\epsilon^2$ 量级的记录上趋于输运直流。对每板先取直流，式 (678) 进一步消去了两面至深度 $c_1\log n/\log\log n$ 的条件波动。余下的内部响应仍包含与热浴的耦合。仍须证明内部配对按式 (678) 归一后趋零，并完成真实异温稳态的接合。

[第四十四轮](ROUND44_RETURN_FLUX.md) 将原单位面积浴净热的结论延长到随板厚增长的时间窗。固定 $\ell$，若 $R_n\to\infty$ 且 $R_n=o(\log\log n)$，则在 $R_n/\epsilon^2$ 量级的记录上已得到输运直流值。对每块有限板先取直流，式 (643) 给出一个可由有限矩阵构造的多项式方向。构造出的多项式范数趋零，仍须控制真实直流解在此方向上的放大。

[第四十三轮](ROUND43_HIGH_RETURN.md) 证明，在随板厚缓慢增长的阶数以内，每个高阶只需给至多 $n^{-1+o(1)}$ 比例的方向保留频率参数。它们与靠近热浴的多项式及三条腿彼此靠近的多项式正交。其余方向的反馈和更高各阶仍完整保留。式 (606) 给出还须控制的带号积分。若极晚响应改变电导，原微观解归一化后也必须按式 (607) 集中到保留空间。

[第四十二轮](ROUND42_SLOW_RESPONSE.md)已从原直流差中消去全部二次变量的频率依赖，包括掠射和近共振模态。它们对高阶的静态反馈完整保留。式 (574) 把尚未控制的差额限制在紧邻零频的一段区间，其中四次及以上的响应范数相对板厚平方根持续偏大。

[第四十一轮](ROUND41_CROSSING_TAIL.md)给出整个穿板尺度上的四次相关极限。随板厚增长的更晚记录中，只有观察时长倒数附近及以下的频率仍能改变极限。式 (534)–(536) 把这一结论直接写回单位面积浴净热。[式 (571)](ROUND42_SLOW_RESPONSE.md) 现已将所有这些窄频窗的中心读数接到同一高阶方程。

**当前关口是跨尺寸零频差。** [式 (1082)、(1106)–(1111)](ROUND58_ODD.md) 已识别长记录的全部端面分量，仍须证明原零点的截面项与指定面方向的读数相消。 [式 (1065)、(1074)、(1078)](ROUND57_PAIRED.md) 只需识别经有界相对交叉返回的热权，等价地证明两种纯平方与混合项的带号和趋零。 [式 (1021)、(1049)–(1050)](ROUND56_CROSS.md) 消去更长的一段宽度，并将零点差限于大奇异值方向的带号交叉。 [式 (1014)–(1018)](ROUND55_UPPER.md) 从上界一侧把同一任务缩到指定深度的四次力平方和。 [式 (988)](ROUND54_HIGHER_WEIGHTS.md) 已从原稳态导数中消去两端误差，仍须比较中间整段之和与预定输运值。 [式 (962)–(964)](ROUND53_TRANSMISSION.md) 将原热流中仍待识别的部分写成一列正交增量的平方和。[式 (904)–(909)、(925)](ROUND52_PASSIVE_BOUNDS.md) 允许按任意偶数次逐段夹逼，并给出尚未计入的误差区间。[式 (894)](ROUND51_STATIC_CUTOFF.md) 将它写成有限矩阵传回的低阶配对。[式 (868)–(869)](ROUND50_RESONANT_ACTIONS.md) 把实际稳态导数和预定输运直流的差接到同一个原动力学积分。须在 $M\asymp n$、$\epsilon^2 n\to\ell$ 时证明它趋零，保留每块有限板先取直流的次序。[式 (314)](ROUND31_LOW_FREQUENCY.md) 已排除极晚时间及极高能轨道，[式 (326)](ROUND32_ENDPOINTS.md) 进一步排除了截面间不一致的慢信号。[式 (335)–(346)](ROUND33_SIGNED_TAIL.md) 给出整段带号估计和两侧变分界。[式 (351)–(362)](ROUND34_THROUGH_CURRENT.md) 的静态多项式上下界能在每块固定板上夹到精确准备直流。

[式 (375)–(383)](ROUND35_LAYER_REPAIR.md) 证明原板准备直流的上极限不超过无碰撞电导。该上界介于 0.063398080061626 与 0.063398080061627 之间。[式 (393)–(406)](ROUND36_DC_TRACES.md) 已在带通量权的两点测试中识别有限板先取直流后的反射律。整个板的电导差由同一个位置四次式给出。穿越时间的读数已接到预定碰撞算子。

[式 (407)–(432)](ROUND37_GIBBS_RETURN.md) 进一步消去真实 Gibbs 下的低次投影。无碰撞电导与原板电导之差可由一个真实四次量的自相关积分读出，误差随尺寸消失。正谱在穿越尺度上先取尺寸极限再缩窗的平均值已确定，仍须证明它与有限板先取零频的结果一致。

[式 (439)、(443)、(456)](ROUND38_ZERO_WIDTH.md) 证明只保留二次项会漏掉严格为正的电导损失。在保留全部高阶返回时，每个横模原有约 $N^2$ 个二次自由度，其中只需 $O(N\log N)$ 个随宽度求解，$N=n+1$ 为层数。其余部分进入固定算子和平方范数。此消元在每块板零点精确，在小正宽度的误差为 $O(Nz)$。式 (453) 还含消去变量的平方范数项。

[式 (464)、(469)–(470)](ROUND39_SIGNED_RESPONSE.md) 从原带号积分中排除了一部分非共振二次贡献。另选消去空间后，在任意固定阶以内都可以把所选非共振变量按零宽度求解，只保留静态反馈和修正源。读数在每板零点精确，在整个 $[0,1/n]$ 的误差为 $O(1/\log N)$。仍须估计保留空间中动量偶、奇两部分的平方差积分。

[式 (472)、(492)、(497)](ROUND40_RESONANT_SOURCE.md) 证明，在趋于无穷但短于穿板尺度的记录中，真实四次量的归一化积分方差趋于单碰撞值 $\ell q_3(h_{\rm bal})$。该值严格大于穿板后缩窗得到的电导损失。两者之差要求真实四次相关在穿板时出现负值，负部积分有严格下界。式 (498) 把剩余直流差定位到任意多倍穿板时间之后的带号尾。[式 (531)](ROUND41_CROSSING_TAIL.md) 进一步撤去了尾积分中的过渡权，并对截断时刻给出均方估计。

[式 (862)、(865)–(867)](ROUND50_RESONANT_ACTIONS.md) 现已给出每块固定板的一次回落上界、异温指数矩和真实稳态导数。常数可随板厚及非谐强度变化。

已有纸面推导覆盖[动力学时间的原净热与正宽度极限](ROUND25_POSITIVE_WIDTH.md)、[每块有限板的严格正准备直流](ROUND26_FINITE_DC.md)，以及[预定输运端的零宽度与厚板系数](ROUND27_KINETIC_DC.md)。其中输运电阻与 $\ell/K_{3,11}$ 的差在零和一个与厚度无关的常数之间。

## 证明路线图

实线标出推导路线，虚线标出相关推广或等价的未付差额。取极限时仍严格遵守上面的物理顺序。图中的已识别项均为纸面结果。

```mermaid
flowchart TD
    obs["有限时间原净热与温差导数 · 式 (1)"]
    col["三维色散、预定 A₃ 与端面反射率"]
    obs --> two["已识别单碰撞与二碰撞子项 · 式 (43)、(73)"]
    col --> two
    obs --> resp["带余项的真实弱输运方程 · 式 (116)"]
    resp --> leg["同组三腿返回与静态修正合并 · 式 (203)"]
    leg --> rate["单腿衰减为 A₃ 对角损失率的一半 · 式 (208)"]
    col --> rate
    rate --> rem["相邻层能量传递消去真实返回 · 式 (223)"]
    two --> win["固定穿越窗的带号损失匹配 · 式 (227)"]
    rem --> win
    obs --> prep["每块有限板的准备 DC 存在且严格正 · 式 (247)、(249)"]
    prep --> rec["任意固定幂时长上的真实异温响应 · 式 (288)"]
    prep --> edge["面与相邻层的能量矩估计 · 式 (298)"]
    rec --> shell["任意记录宽度的区内展开与指数时长热流 · 式 (761)、(766)"]
    edge --> shell
    shell --> returns["排除中间能量和有限段回程 · 式 (774)、(778)"]
    returns --> hot["任意深度单点净泄能与指定壳上的减半时间 · 式 (789)、(790)"]
    hot --> clusters["从全时间占用消去单点和部分分离多点 · 式 (820)、(827)"]
    clusters -. 多点推广 .-> globalZ["共振作用量与全局负漂移 · 式 (829)、(860)"]
    globalZ --> ness["每块有限板异温稳态唯一，导数等于准备直流 · 式 (830)、(867)"]
    prep --> ness
    prep --> cut["极晚时间与极高能轨道的费用 · 式 (310)–(312)"]
    cut --> slow["两端储能与截面间离差已控制 · 式 (323)–(325)"]
    slow --> signed["整段带号界与两侧静态试探 · 式 (335)、(338)"]
    signed --> trial["精确穿板试探与有限板静态上下界 · 式 (351)、(362)"]
    trial --> flux["原板端面谱通量与无碰撞上界 · 式 (375)、(379)、(381)"]
    flux --> traces["通量测试中的原端面反射律 · 式 (396)"]
    traces --> quartic["全板四次式与穿越记录碰撞值 · 式 (400)–(404)"]
    quartic --> pure["真实四次正交修正与自相关 · 式 (418)、(427)"]
    pure --> window["正谱缩窗平均值已识别 · 式 (431)"]
    window --> reduce["消去大部分二次频率分母，保留全部返回 · 式 (455)–(456)"]
    reduce --> static["非共振二次项的积分界与多阶静态消元 · 式 (464)、(470)"]
    pure --> early["穿板前的真实四次相关趋于单碰撞值 · 式 (472)、(492)"]
    rem --> early
    early --> neg["穿板尺度上必须出现负相关 · 式 (497)"]
    window --> neg
    neg --> crossing["整个穿板尺度的相关极限和输运指数衰减 · 式 (500)、(522)、(530)"]
    pos --> crossing
    inv --> crossing
    crossing --> late["增长时长的倒数频窗与原浴净热 · 式 (532)–(536)"]
    late --> dc["待证跨尺寸零频差消失 · 式 (868)、(869)"]
    static --> eliminate["全部二次变量按零宽度求解 · 式 (539)、(556)"]
    crossing --> eliminate
    eliminate --> higher["保留完整静态反馈后的高阶返回 · 式 (540)、(570)"]
    higher --> near["仅余紧邻零点的大范数区间 · 式 (574)"]
    near --> triple["相交和分离的三腿读取估计 · 式 (581)、(587)"]
    triple --> interior["在增长阶数内只给少量内部方向留宽度 · 式 (577)、(594)"]
    interior --> grow["增长的原浴净热时间窗 · 式 (611)、(612)"]
    interior --> poly["有限板零点的单个多项式方向 · 式 (639)–(643)"]
    grow --> escape["试探的端面耗散与新腿法向传播 · 式 (651)、(666)"]
    escape --> longer["对数正幂以内的穿板倍数 · 式 (646)"]
    longer --> product["逐腿支付边界项与乘积权估计 · 式 (682)、(685)"]
    product --> extended["原记录的对数指数可取任意小于 1/3 的正数 · 式 (680)"]
    extended --> residual["待证缩小后的零点频带积分趋零 · 式 (703)"]
    escape --> norm["零点多项式范数的幂次界 · 式 (669)"]
    poly --> norm
    norm --> strip["消去两面附近的条件波动 · 式 (672)、(678)"]
    strip --> weighted["带指数次数权的有限板测试 · 式 (681)、(709)"]
    product --> weighted
    weighted --> bounded["同时控制多项式、余项及面耗散 · 式 (711)"]
    bounded --> realpower["真实跨阶净功与频带强估计 · 式 (719)、(726)、(728)"]
    bounded --> onemode["只给一个内部方向留宽度 · 式 (737)"]
    bounded --> bothends["原演化两端和全时间的部分消去 · 式 (741)、(747)"]
    onemode --> pair["待证撤宽时的正向面投影条件 · 式 (740)"]
    bothends --> signedlate["等价地须消去内部奇偶积分 · 式 (749)"]
    late --> longtime["极晚相关绝对尾有显式上界 · 式 (870)–(871)"]
    bounded --> finitegrade["有限次数恢复真实直流和端面梯度 · 式 (873)、(891)"]
    finitegrade --> descend["最高阶条件的影响已消去 · 式 (897)–(899)"]
    descend --> middle["待证中间各阶传回的带号差趋零 · 式 (894)、(900)"]
    middle --> endpoints["最高阶两种动量奇偶给出精确上下界 · 式 (904)–(906)"]
    endpoints --> allcaps["任意被动返回的区间定量合拢 · 式 (909)、(919)"]
    bounded --> narrow["正宽度下双对数次数已足够 · 式 (920)"]
    endpoints --> steps["两列非负增量和单阶交叉 · 式 (907)、(928)"]
    allcaps --> imbalance["待证零点中点偏移与增量净和相消 · 式 (925)"]
    narrow --> imbalance
    steps --> imbalance
    imbalance --> stripgrade["逐层消去外层散度 · 式 (939)–(944)"]
    stripgrade --> onset["首次正下界的加权次数及渐近大小 · 式 (930)、(932)"]
    narrow --> squeeze["低次压缩的正宽度与零点确有差 · 式 (959)、(964)"]
    onset --> squeeze
    onset --> restsum["待证更高次非负增量之和趋于输运值 · 式 (962)"]
    restsum --> highwt["保留降权和外层位置幂 · 式 (975)–(981)"]
    highwt --> band54["消去对数长度的额外次数，控制中央带 · 式 (965)、(986)–(987)"]
    band54 --> sum54["待证剩余非负和趋于预定输运值 · 式 (988)"]
    endpoints --> even55["动量偶试探给出上端投影 · 式 (992)"]
    even55 --> interior55["相邻共振限制内部能量依赖 · 式 (993)–(1002)"]
    interior55 --> cut55["逐对删去深处力，合计删去近面力 · 式 (994)、(1004)"]
    cut55 --> upper55["对数次数的零点上端仍为无碰撞值 · 式 (989)"]
    cut55 --> loss55["上端损失只读指定深度的四次项 · 式 (1014)–(1016)"]
    sum54 --> split55["两列非负和的总量已知，分配待证 · 式 (1017)–(1018)"]
    loss55 --> split55
    bounded --> shift56["共同正向移时与自由端余弦谱 · 式 (1024)、(1027)"]
    shift56 --> long56["伸长原记录并缩小未控宽度 · 式 (1019)–(1021)"]
    long56 --> compare56["同一体力在长记录与零点的合计交叉 · 式 (1049)"]
    split55 --> compare56
    compare56 --> sign56["待证大奇异值方向的带号和趋零 · 式 (1050)"]
    sign56 --> norm57["用两种返回的端面耗散归一化 · 式 (1057)–(1063)"]
    norm57 --> cut57["合计删除弱响应和过大的相对交叉 · 式 (1064)"]
    cut57 --> finite57["有限静态矩阵保留有界交叉 · 式 (1074)"]
    finite57 --> loss57["待证两种平方量和混合项的带号抵消 · 式 (1067)、(1078)"]
    loss57 --> split58["长记录的边界与体碰撞平方量之和等于总量 · 式 (1100)"]
    split58 --> odd58["用指定输运解构造两种面读数 · 式 (1082)、(1106)"]
    odd58 --> gap58["待证截面流与两类面读数的带号和趋零 · 式 (1107)"]
    gap58 -. 同一待证差额 .-> dc
    odd58 --> one58["厚板首阶只留截面流和一个非线性面方向 · 式 (1110)"]
    thick57 --> one58
    loss57 --> thick57["厚板阶数还需控制动量奇力的响应平方 · 式 (1079)"]
    longtime --> dc
    signedlate -. 同一待证差额 .-> dc
    pair -. 同一待证差额 .-> dc
    residual -. 同一待证差额 .-> dc
    obs --> harm["谐基准与储能 · 式 (232)"]
    harm --> pos["原净热的穿越尺度极限与正宽度极限 · 式 (233)、(235)"]
    win --> pos
    pos --> quartic
    ness --> match["待证固定 ℓ 的原板直流响应等于端面输运直流响应"]
    dc --> match
    col --> inv["两个碰撞不变量、谱隙与有限正逆矩 · 式 (253)、(254)"]
    inv --> kin["输运零宽度与端面变分式 · 式 (259)"]
    kin --> quartic
    kin --> slab["端面电阻界与厚板系数 · 式 (261)、(262)"]
    inv --> slab
    match --> law["ℓ G₃(ℓ) → K₃,₁₁ ∈ (0,∞)"]
    slab --> law
    style win fill:#d3f2df,stroke:#278150,color:#17202a
    style pos fill:#d3f2df,stroke:#278150,color:#17202a
    style prep fill:#d3f2df,stroke:#278150,color:#17202a
    style inv fill:#d3f2df,stroke:#278150,color:#17202a
    style kin fill:#d3f2df,stroke:#278150,color:#17202a
    style slab fill:#d3f2df,stroke:#278150,color:#17202a
    style rec fill:#d3f2df,stroke:#278150,color:#17202a
    style edge fill:#d3f2df,stroke:#278150,color:#17202a
    style shell fill:#d3f2df,stroke:#278150,color:#17202a
    style returns fill:#d3f2df,stroke:#278150,color:#17202a
    style hot fill:#d3f2df,stroke:#278150,color:#17202a
    style clusters fill:#d3f2df,stroke:#278150,color:#17202a
    style globalZ fill:#d3f2df,stroke:#278150,color:#17202a
    style ness fill:#d3f2df,stroke:#278150,color:#17202a,color:#17202a
    style cut fill:#d3f2df,stroke:#278150,color:#17202a
    style slow fill:#d3f2df,stroke:#278150,color:#17202a
    style signed fill:#d3f2df,stroke:#278150,color:#17202a
    style trial fill:#d3f2df,stroke:#278150,color:#17202a
    style flux fill:#d3f2df,stroke:#278150,color:#17202a
    style traces fill:#d3f2df,stroke:#278150,color:#17202a
    style quartic fill:#d3f2df,stroke:#278150,color:#17202a
    style pure fill:#d3f2df,stroke:#278150,color:#17202a
    style window fill:#d3f2df,stroke:#278150,color:#17202a
    style reduce fill:#d3f2df,stroke:#278150,color:#17202a
    style static fill:#d3f2df,stroke:#278150,color:#17202a
    style early fill:#d3f2df,stroke:#278150,color:#17202a
    style neg fill:#d3f2df,stroke:#278150,color:#17202a
    style crossing fill:#d3f2df,stroke:#278150,color:#17202a
    style late fill:#d3f2df,stroke:#278150,color:#17202a
    style eliminate fill:#d3f2df,stroke:#278150,color:#17202a
    style higher fill:#d3f2df,stroke:#278150,color:#17202a
    style triple fill:#d3f2df,stroke:#278150,color:#17202a
    style interior fill:#d3f2df,stroke:#278150,color:#17202a
    style product fill:#d3f2df,stroke:#278150,color:#17202a
    style extended fill:#d3f2df,stroke:#278150,color:#17202a
    style bounded fill:#d3f2df,stroke:#278150,color:#17202a
    style realpower fill:#d3f2df,stroke:#278150,color:#17202a
    style onemode fill:#d3f2df,stroke:#278150,color:#17202a
    style bothends fill:#d3f2df,stroke:#278150,color:#17202a
    style signedlate fill:#ffedba,stroke:#966400,color:#17202a
    style weighted fill:#d3f2df,stroke:#278150,color:#17202a
    style escape fill:#d3f2df,stroke:#278150,color:#17202a
    style longer fill:#d3f2df,stroke:#278150,color:#17202a
    style norm fill:#d3f2df,stroke:#278150,color:#17202a
    style strip fill:#d3f2df,stroke:#278150,color:#17202a
    style grow fill:#d3f2df,stroke:#278150,color:#17202a
    style poly fill:#d3f2df,stroke:#278150,color:#17202a
    style pair fill:#ffedba,stroke:#966400,color:#17202a
    style residual fill:#ffedba,stroke:#966400,color:#17202a
    style near fill:#d3f2df,stroke:#278150,color:#17202a
    style dc fill:#ffedba,stroke:#966400,color:#17202a
```

| 工作块 | 已有依据 | 本块完成条件 |
|---|---|---|
| 穿越窗的带号差 | [式 (119)](ROUND13_WEAK_TRANSPORT.md) 消去二次响应，[式 (128)](ROUND14_FOURTH_RETURN.md) 处理四阶。[式 (210)](ROUND23_ONE_LEG.md) 识别单腿损失，随后 [式 (211)–(227)](ROUND24_DRESSED.md) 控制真实高阶返回。 | 固定窗匹配已有纸面证明。 |
| 完整正宽度响应 | [式 (1)](ROUND1_CROSSING.md) 给出单位面积净热及外窗费用。 | [式 (233)–(235)](ROUND25_POSITIVE_WIDTH.md) 已识别谐基准并撤去两端时间截断。 |
| 有限样品与直流 | [式 (247)–(249)](ROUND26_FINITE_DC.md) 给出严格正准备直流和截面等值。[式 (830)](ROUND50_RESONANT_ACTIONS.md) 已识别每块有限板的真实稳态导数。 | 固定板纸面接合完成。增长尺寸时须消去[式 (868)](ROUND50_RESONANT_ACTIONS.md) 的带号差。 |
| 边界和体碰撞的端面读数 | [式 (1082)–(1085)、(1106)–(1114)](ROUND58_ODD.md) 在长记录上证明整个面向量的强逼近，并从真实零点交叉中消去高面次数。厚板首阶只须再读一个非线性方向和截面流。 | 原零点投影作用后仍需估计混合内积。厚板误差不能用于每个固定厚度参数的识别。 |
| 同一体力的奇偶返回 | [式 (1054)、(1064)、(1074)、(1078)–(1079)](ROUND57_PAIRED.md) 联立两个返回，合计消去相对交叉很大的部分，给出两列分别可占的平方量。 | 固定厚度参数下还需证明剩余带号和趋零。厚板阶数本身也需控制奇力响应。 |
| 更长记录与零点交叉 | [式 (1019)–(1021)、(1044)–(1051)](ROUND56_CROSS.md) 从每板零点差消去更长的一段宽度，并在静态交叉中删去所有放大不足的方向。 | 须控制两侧保留的带号和。方向数有上界，求这些方向仍可能需要极高次回代。 |
| 零频上界与体碰撞损失 | [式 (989)、(993)–(994)、(1016)](ROUND55_UPPER.md) 限定每个次数能读取的力所在深度。上端损失与下端增量的总和趋于无碰撞值。 | 须识别[式 (1018)](ROUND55_UPPER.md) 的损失，尤其是次数达到板厚量级以后的交叉。 |
| 首次穿板之后的降权项 | [式 (965)、(986)–(988)](ROUND54_HIGHER_WEIGHTS.md) 在允许额外对数次数时控制整个中央带的读数。截去两端后，原单位面积稳态导数的误差至多 $2n^{-n}$。 | 中间非负和仍待识别。每次中断都重付的插值费用限制了当前估计的范围。 |
| 首次穿板与更高次增量 | [式 (930)–(932)、(958)](ROUND53_TRANSMISSION.md) 确定首次非零加权下界，其跨尺寸贡献趋零。 | 须识别[式 (962)](ROUND53_TRANSMISSION.md) 的非负和。普通次数的精确门槛未定，原目标不依赖这个门槛。 |
| 任意次数的直流夹逼 | [式 (904)–(909)、(919)](ROUND52_PASSIVE_BOUNDS.md) 给出两侧单调界，覆盖普通截断和任意被动条件。 | 已知充分大的次数使区间合拢。须识别[式 (925)](ROUND52_PASSIVE_BOUNDS.md) 的跨尺寸极限。 |
| 极晚时间和极高次数 | [式 (871)、(873)、(897)](ROUND51_STATIC_CUTOFF.md) 给出随板厚增长的上界，保留原热流及全部返回的合计误差。 | 显式上界已有纸面证明。还需识别上界以内的带号配对。 |
| 跨尺寸低频 | [式 (310)–(312)](ROUND31_LOW_FREQUENCY.md) 给出混合时间上界，并排除保留时间内的极高能轨道。 | [式 (326)–(327)](ROUND32_ENDPOINTS.md) 进一步排除了截面不一致的贡献。[式 (338)](ROUND33_SIGNED_TAIL.md) 已控制整段费用。[式 (362)](ROUND34_THROUGH_CURRENT.md) 的静态上下界对每块有限板收敛。[式 (381)–(383)](ROUND35_LAYER_REPAIR.md) 已把端面谱通量接到内部截面。[全板四次式](ROUND36_DC_TRACES.md)经[真实正交修正](ROUND37_GIBBS_RETURN.md)后，[式 (456)](ROUND38_ZERO_WIDTH.md) 已消去大部分二次传播的频率依赖。[式 (469)–(470)](ROUND39_SIGNED_RESPONSE.md) 进一步撤去所选非共振变量的宽度项。[式 (539)](ROUND42_SLOW_RESPONSE.md) 现已撤去整个二次空间的宽度。 |
| 穿板前后四次相关的变化 | [式 (472)、(497)](ROUND40_RESONANT_SOURCE.md) 识别穿板前的单碰撞值，并给出穿板时负相关积分的严格下界。 | [式 (501)、(530)](ROUND41_CROSSING_TAIL.md) 已识别整个穿板尺度的时间积分与分布极限。式 (522) 的指数界适用于输运半群。 |
| 更晚的原热记录 | [式 (531)–(536)](ROUND41_CROSSING_TAIL.md) 撤去时间过渡权，给出任意增长时长下的频率范围及净热读数。 | 证明每板先达到直流时，极晚频窗的常数等于 $c_\ell/\pi$。中间频窗无需逐个认定为常数。 |
| 高阶返回的零频差 | [式 (544)、(556)、(568)](ROUND42_SLOW_RESPONSE.md) 给出二次方程、一致逆界和完整静态反馈。只给高阶保留宽度时，式 (540) 已识别穿板宽度及更大趋零宽度的极限。 | 式 (574) 已把差额缩至紧邻零点的大范数区间。 |
| 高阶中哪些方向仍可能影响直流 | [式 (577)、(581)、(607)](ROUND43_HIGH_RETURN.md) 限制了可能承载异常大范数的方向。式 (578) 在每板零点精确，并控制穿板宽度以内的误差。 | 式 (606) 中的积分已进一步缩到下一行的区间。 |
| 增长时间窗与每板零点 | [式 (612)、(637)、(643)](ROUND44_RETURN_FLUX.md) 识别 $R_n\to\infty$ 且 $R_n=o(\log\log n)$ 的热记录。零点差只需读真实解在一个明确的有限阶方向上的投影。 | 证明式 (643) 的带号配对除以 $\sqrt n$ 后趋零，等价地证明式 (637) 的剩余积分趋零。 |
| 面耗散和内部返回 | [式 (646)、(669)、(678)](ROUND45_FACE_RETURN.md) 将时间倍数放宽至 $o((\log n)^\beta)$，并把每板零点的剩余配对限制在真实内部边际上。 | 证明式 (678) 的内部配对除以 $\sqrt n$ 后趋零，或等价地控制进一步缩小的零点频带。 |
| 逐腿边界修正和加权测试 | [式 (680)、(681)、(710)](ROUND46_INTERIOR_TRANSFER.md) 将时间指数扩大至任意固定 $0<\beta<1/3$，并给出内部响应在 $O(\log\log n)$ 次以内改变电导所需的放大下界。 | 证明式 (709) 中归一化的内部配对消失，或控制式 (703) 剩余的零点频带。 |
| 真实跨阶功与单方向返回 | [式 (711)、(719)、(728)、(737)](ROUND47_GRADE_FLUX.md) 给出实际解的面梯度比较，并识别仅一个内部方向留宽度时的电导。 | 在 $M_z$ 有正下界的子列上证明正向面投影趋零，或直接证明式 (749) 的全时间内部奇偶差消失。 |
| 异温长记录 | [式 (761)、(766)](ROUND48_EXCURSIONS.md) 给出条件分布展开和指数时长的实际热流导数。 | [式 (865)–(867)](ROUND50_RESONANT_ACTIONS.md) 在固定板先取稳态时也得到相同导数。 |
| 高能占用 | [式 (778)、(781)](ROUND48_EXCURSIONS.md) 将稳态接合缩到一次能量回落。 | [式 (862)](ROUND50_RESONANT_ACTIONS.md) 从所有充分高的能量面给出多项式回落上界。 |
| 单点和多个高能点 | [式 (789)、(790)、(827)](ROUND49_HOT_ACTION.md) 识别单点净损失与典型回落时间。 | [式 (829)、(840)、(860)](ROUND50_RESONANT_ACTIONS.md) 保留共振交换并控制区域切换，给出包含全部多点情形的漂移不等式。 |
| 碰撞算子与电导 | [预定正则面形式](ROUND1_CROSSING.md)有界，存在散射法向流的正测度共振片。[对角损失率](ROUND23_ONE_LEG.md)有严格正的统一下界。 | [式 (252)–(254)](ROUND27_KINETIC_DC.md) 已给出碰撞不变量、谱隙和有限正的法向逆矩。 |
| 端面与厚板 | [反射波包](ROUND6_FIRST_COLLISION.md)给出两面的吸收与多次反射权重。 | [式 (259)–(262)](ROUND27_KINETIC_DC.md) 已识别输运直流，给出包含掠射和端面费用的厚板首阶电导。 |

## 推导与核对记录

[当前关口](GOAL_STATUS.json) · [首轮原式与证明](ROUND1_CROSSING.md) · [第二轮端面投影与曲率估计](ROUND2_PORT_CURVATURE.md) · [第三轮共同端面与四顶点图](ROUND3_RECEIVER_PAIR.md) · [第四轮反射传播及全中窗交叉图](ROUND4_REFLECTED_PROPAGATION.md) · [第五轮双力谐主项](ROUND5_SIGNED_PAIR.md) · [第六轮单碰撞识别](ROUND6_FIRST_COLLISION.md) · [第七轮静态 Gibbs 差](ROUND7_STATIC_GIBBS.md) · [第八轮真实双力返回](ROUND8_TRUE_RETURN.md) · [第九轮第二次碰撞](ROUND9_SECOND_COLLISION.md) · [第十轮长时静态双力差](ROUND10_LONG_STATIC.md) · [第十一轮两时间积分](ROUND11_TWO_TIMES.md) · [第十二轮真实二次返回](ROUND12_TRUE_QUADRATIC.md) · [第十三轮弱输运与合并返回](ROUND13_WEAK_TRANSPORT.md) · [第十四轮四阶投影消失](ROUND14_FOURTH_RETURN.md) · [第十五轮六阶短段](ROUND15_SIXTH_WINDOW.md) · [第十六轮真实源时间](ROUND16_SOURCE_TIME.md) · [第十七轮右槽谐源与真实中心化](ROUND17_RIGHT_SOURCE.md) · [第十八轮双时间增益](ROUND18_TWO_SIDED.md) · [第十九轮全窗首个新增力](ROUND19_FIRST_FULL_RETURN.md) · [第二十轮真实正交分阶](ROUND20_TRUE_ENDPOINT.md) · [第二十一轮宏观时差密度](ROUND21_MACRO_DENSITY.md) · [第二十二轮混合收缩与三腿返回](ROUND22_LOCAL_CONTACTS.md) · [第二十三轮单腿衰减、频移与预定碰撞损失率](ROUND23_ONE_LEG.md) · [第二十四轮相邻层能量与中窗匹配](ROUND24_DRESSED.md) · [第二十五轮原净热与完整正宽度](ROUND25_POSITIVE_WIDTH.md) · [第二十六轮有限板准备直流](ROUND26_FINITE_DC.md) · [第二十七轮碰撞谱隙、输运直流与厚板系数](ROUND27_KINETIC_DC.md) · [第二十八轮异温占用概率、面耗散与逃逸质量](ROUND28_RESPONSE.md) · [第二十九轮任意固定幂时长的真实异温响应](ROUND29_LONG_RECORDS.md) · [第三十轮高能占用与深层端面信号](ROUND30_HIGH_ENERGY.md) · [第三十一轮低频时间区间与高能轨道截断](ROUND31_LOW_FREQUENCY.md) · [第三十二轮双端储能与跨截面慢热流](ROUND32_ENDPOINTS.md) · [第三十三轮整段带号估计与两侧变分界](ROUND33_SIGNED_TAIL.md) · [第三十四轮真实穿板试探与固定板静态逼近](ROUND34_THROUGH_CURRENT.md) · [第三十五轮逐层修正与端面谱通量](ROUND35_LAYER_REPAIR.md) · [第三十六轮直流方向迹与全板四次力](ROUND36_DC_TRACES.md) · [第三十七轮真实四次正交修正与正谱缩窗](ROUND37_GIBBS_RETURN.md) · [第三十八轮二次消元与窄频误差](ROUND38_ZERO_WIDTH.md) · [第三十九轮窄频积分与多阶静态消元](ROUND39_SIGNED_RESPONSE.md) · [第四十轮穿板前单碰撞值与真实负相关](ROUND40_RESONANT_SOURCE.md) · [第四十一轮穿板相关与增长时长的原浴净热](ROUND41_CROSSING_TAIL.md) · [第四十二轮全部二次宽度消元与极窄高阶返回](ROUND42_SLOW_RESPONSE.md) · [第四十三轮高阶三腿读取与剩余内部方向](ROUND43_HIGH_RETURN.md) · [第四十四轮增长时间窗与零点返回](ROUND44_RETURN_FLUX.md) · [第四十五轮面耗散与内部返回](ROUND45_FACE_RETURN.md) · [第四十六轮逐腿边界修正与内部返回](ROUND46_INTERIOR_TRANSFER.md) · [第四十七轮真实跨阶功与单方向返回](ROUND47_GRADE_FLUX.md) · [第四十八轮异温能量壳与首次回落](ROUND48_EXCURSIONS.md) · [第四十九轮深层单点净泄能与多点分离](ROUND49_HOT_ACTION.md) · [第五十轮共振作用量与固定板稳态](ROUND50_RESONANT_ACTIONS.md) · [第五十一轮原直流的时间和次数上界](ROUND51_STATIC_CUTOFF.md) · [第五十二轮最高阶奇偶夹逼和全部被动返回](ROUND52_PASSIVE_BOUNDS.md) · [第五十三轮首次穿板的次数和热读数](ROUND53_TRANSMISSION.md) · [第五十四轮高权项降回中央键的费用](ROUND54_HIGHER_WEIGHTS.md) · [第五十五轮零频上界与体碰撞深度](ROUND55_UPPER.md) · [第五十六轮长记录与原直流的交叉](ROUND56_CROSS.md) · [第五十七轮同一体力的奇偶返回](ROUND57_PAIRED.md) · [第五十八轮边界与体碰撞的端面读数](ROUND58_ODD.md) · [轮次记录](GATE_LOG.jsonl)

本仓库的 Git 历史只跟踪三维研究。初始一维资料取自 [hilbert-sixth-fourier 的固定提交 f0f6a712](https://github.com/walu7827/hilbert-sixth-fourier/tree/f0f6a712b53cfe6211fbde6b127e217097a61c76)，R404 的只读路径见推导记录。工作块共用同一关口和同一套模型参数。
