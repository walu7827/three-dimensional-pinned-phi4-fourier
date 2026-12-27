# R129　近面动量参与的六次返回在真正直流中的费用

仍用三维真实平衡、确定性四次势晶格、两面 Langevin 浴及横向周期，物理时间 $T=-L$，$P_t=e^{-tT}$，$\partial$ 是两面全部动量导数。$M\asymp n,\ n\epsilon^2\to\ell>0$。先求温差导数并在每块有限板取直流，再作固定厚度弱耦合极限，最后才考虑 $\ell\to\infty$。用 [R128 (2943)–(2946)](ROUND128_SIX_LINE_RETURN.md) 的真实二、四次低块和六次返回。本轮的界适用于任意物理时长及逐板零宽，包括两个已识别时间窗之间的一切等待。

## 1. 哪些返回可以从热响应中删去

$\Lambda_m$ 是距任一浴面至多 $m$ 个法向键的全部格点。$C_m$ 对这些格点的动量一同作条件高斯平均，保持所有位置及其它动量。$Q_m=I-C_m$。在每一真实正交次数 $\Pi_j$ 上，两投影可交换。真实动量独立于位置，$Q_m$ 正好选择多指标 Hermite 展开中至少含一个 $\Lambda_m$ 动量的项。

取 $U=\Pi_6T\Pi_4$。$\widetilde U$ 为其全部，或 [R128 (2949)](ROUND128_SIX_LINE_RETURN.md) 占比至多 $\rho$ 的出生横波数，前者取 $\rho=1$。正向顶点把一只动量替换为三只位置，不创造新的动量。用最高项作真实正交实现时，每个动量 Hermite 多指标与相应位置次数独立分解。故
$$
 W=Q_m\widetilde U=Q_m\widetilde U Q_m,\quad
 E=Q_m(\Pi_4+\Pi_6),\quad J=W-W^*=EJE,\quad
 \kappa=\|J\|=\|W\|\le C\epsilon\sqrt\rho .                         \tag{2956}
$$
伴随用真实内积。允许标记在横向使用 Fourier 坐标，它只在同一层内变换。判别看输出是否仍有近面动量；顶点可发生在任意层，所有横波数也可彼此不同。

写 $T'=T-J$，原模型保持不变，$T'$ 只作响应比较。取 [R127 (2935)](ROUND127_SLOW_FACE_RESPONSE.md) 两个原热读数 $a,g$，或两端皆用 $b=\sigma/M$。它们及面散度原像的范数一致有界（在线性面行上，动量创建至多给二阶 Hermite 因子）。$\mathcal J_t^T(a,g)=\int_0^t(1-s/t)\langle a,P_sg\rangle ds$。下文得到
$$
 \begin{split}
 \sup_{t>0}|\mathcal J_t^T(a,g)-\mathcal J_t^{T'}(a,g)|
  +\sup_{z\ge0}|\langle a,[(z+T)^{-1}-(z+T')^{-1}]g\rangle|
       &\le C\kappa L_m^2,\\
 L_m&=\exp\{C(m+1)\log(m+2)+C\epsilon(m+1)^2\}.                    \tag{2957}
 \end{split}
$$
$z$ 为实频宽，$z=0$ 取指定标量的逐板极限。估计用于 $\kappa L_m^2$ 充分小时。取 $m=\lfloor\sqrt{\log(n+2)}\rfloor$，删去整族的费用为 $n^{-1/2+o(1)}\sqrt{\rho}$。取足够小的固定 $c>0$，$m=\lfloor c\log n/\log\log n\rfloor$ 仍给 $o(1)\sqrt\rho$。这覆盖任意次数重新经过这些顶点的合计，保留其间完整的高阶传播。

## 2. 用全板多项式作测试时的尺寸常数

从面向板内传播一个动量读数，需要允许其余变量远离浴面、相互之间有任意波数关系。写 $V=|p|^2/2+U(q)$ 为总能，$\nabla,\nabla^*$ 为全部相空间坐标梯度及真实 Gibbs 伴随，此节 $U(q)$ 表示势能。对次数至多 $d$ 的标量多项式及多项式行族，
$$
 \|\nabla f\|\le B_d\|f\|,\quad
 B_d^2\le C(d+1)e^{C\epsilon d},\qquad
 \Big\|\sum_i\nabla_i^*v_i\Big\|\le B_{d+3}\Big(\sum_i\|v_i\|^2\Big)^{1/2}.
                                                                         \tag{2958}
$$
最后一式可只对任意给定坐标求和。$\nabla^2 V\ge I$，各位置坐标中心为零。强凸给 $\log\mu e^{c q_i^2}\le C$ 及 $\operatorname{Ent}(v^2)\le2\|\nabla v\|^2$，常数统一。例如对生成元 $\Delta-\nabla V\cdot\nabla$ 的辅助平衡热流，梯度传播的长度至多按 $e^{-t}$ 收缩；对 $v^2$ 积分熵耗散并用加权 Cauchy 不等式即得后式。将其应用于指数线性坐标再积分指数参数，得前式。这个辅助热流仅用于静态积分。熵不等式于是给 $\|q_i v\|^2\le C(\|v\|^2+\|\nabla v\|^2)$。从常数多项式开始，若已知 $B_{d-1}$，用真实分部
$$
 \|\nabla^*\mathbf v\|^2=
 \sum_{ij}\langle\nabla_i v_j,\nabla_j v_i\rangle+
                    \langle\mathbf v,(\nabla^2V)\mathbf v\rangle .
$$
原 Hessian 由一致有界的弹簧及动量矩阵和对角 $3\epsilon q_i^2$ 组成；上式至多 $[(1+C\epsilon)B_{d-1}^2+C(1+\epsilon)]\|\mathbf v\|^2$。代入 $\mathbf v=\nabla f$ 并配 $f$ 证明递推（$0\le\epsilon\le1$）。任意 $d$ 次行族的散度是至多 $d+3$ 次的多项式，直接对它的单位测试用刚证得的梯度界，得 (2958) 后式。动量、位置散度或其部分坐标同样适用。

又 $H=T-\partial^*\partial=\nabla_q^*\nabla_p-\nabla_p^*\nabla_q$。由 (2958)，可取 $B_d\ge1$，得
$$
 \|Tv\|+\|T^*v\|\le C B_{d+2}B_d\|v\|,
 \qquad \|(q_i^2 v_i)_i\|\le C(1+B_{d+1})^2\|\mathbf v\| .          \tag{2959}
$$
第一式对标量或逐行成立，梯度降一次，位置散度最高加三次；面耗散同理。第二式将单点乘法界用两次。费用与体积、横面积和非零测试行数无关。

## 3. 从浴面到指定薄层的原生成元估计

对 $y\in{\cal D}(T)$ 写 $f=Ty$。以次数至多 $d$ 的行族弱测 $\partial_{p_i}y$ 或 $\partial_{q_i}y$，由真实多项式伴随定义。记 $D_{\le d}$ 为标量的真实次数至多 $d$ 投影，下式左侧也是相应弱测试范数。若 $2m+2<n$，
$$
 \Big(\sum_{i\in\Lambda_m}\|D_{\le d}\partial_{p_i}y\|^2\Big)^{1/2}
 \le L_{d,m}\big(\|\partial y\|+\|Ty\|\big),\qquad
 L_{d,m}\le e^{C_d(m+1)\log(m+2)+C_d\epsilon(m+1)^2}.              \tag{2960}
$$
直接在原相空间作导数交换。对任一 $i$，
$$
 \partial_{q_i}y=(T+\mathbf1_{i\in F})\partial_{p_i}y-\partial_{p_i}f,
 \qquad
 \sum_j U''_{ij}\partial_{p_j}y
                 =\partial_{q_i}f-T\partial_{q_i}y .                 \tag{2961}
$$
$F$ 是两面。从某个已知层出发，第一式将本层的位置导数测试变为动量导数测试，以及 $f$ 配该层多项式向量的动量散度。第二式中，下一未知层动量导数的系数恰为 $-1$。其余项只需本层位置、动量和上一层动量，另有 $f$ 配位置散度。横向移位在行族平方和上等距，有限重数的折返只费常数。用 (2958) 估计与 $f$ 的配对；把 $T$ 移到任意测试上使用 (2959)，一次至多增加两次；乘 Hessian 也至多增加两次。故从一个法向层递推到下一层，每条分支把测试次数最多增加四，每步开出的支数有固定上界。展开至面层，顶层次数至多 $d+4m+O(1)$，每步的系数范数费用至多 $C(d+4m+C)^C e^{C\epsilon(d+4m+C)}$。在起始两面用完整 $\|\partial y\|$。合并 $m+1$ 个层的平方和给 (2960)。交换子在分布意义成立，先测试紧支函数再截断逼近多项式，只需 $y,Ty\in L^2$ 和各阶 Gibbs 矩有限。对伴随用动量反演得到同一估计。[R35 (369)](ROUND35_LAYER_REPAIR.md) 的逐层预算用于特定局域系数，这里 (2958) 使其余多项式腿可以跨越整板。

动量与位置独立，$\partial_{p_i}\Pi_j y=\Pi_{j-1}\partial_{p_i}y$，在弱配对中亦成立（动量 Hermite 创建算子把真实 $j-1$ 阶送到 $j$ 阶）。在真实 $j$ 阶系数上，薄层动量 Hermite 总指标至少一才被 $Q_m$ 选中，其平方范数由这些坐标的一阶导数平方和控制。因此
$$
 \|E y\|\le L_m(\|\partial y\|+\|Ty\|) .                            \tag{2962}
$$
用 $d=5$ 即可，改变绝对常数并取 $L_m\ge1$。它适用于任意测试线性组合，避免先对格点分别取上界再乘整个面积。这里没有交换真实位置次数投影与位置导数。

## 4. 有限时长和零宽分别比较

对 $c=\partial^*h_c$ 写 $H(c)=\|c\|+\|h_c\|$。下面的界按 $H(a)H(g)$ 齐次。$T'$ 是最大增生算子 $T$ 的有界反对称扰动，定义域和能量式不变。对 $S=T,T'$ 均以 $Y_s^S(g)=\int_0^s e^{-uS}g\,du$ 记常输入的响应。$SY_s^S=g-e^{-sS}g$ 给 $\|SY_s^S\|\le2\|g\|$，原能量式作用于 $\dot Y+SY=g$ 给
$$
 \int_0^t\|\partial Y_s^S\|^2ds\le t\|h_g\|^2,\qquad
 \int_0^t\|E Y_s^S\|^2ds\le C t L_m^2 H(g)^2 .                    \tag{2963}
$$
后式对 $T$ 直接用 (2962)；对 $T'$，$TY=T'Y+JY$，多出的 $L_m\kappa\|EY\|$ 可吸收。伴随有同样结论。按 R128 (2950) 的三角 Duhamel，热差是两侧时间原函数隔着 $J$ 的积分除以 $t$，利用 $J=EJE$ 和 (2963) 即得 (2957) 的有限时长部分，没有时长积累。只测一个六次源 $e=Ee$ 也有 $\sup_{t>0}|\mathcal J_t^T(e,g)|\le C L_m\|e\|H(g)$，因为 $\mathcal J_t^T(e,g)=t^{-1}\int_0^t\langle e,Y_s^T(g)\rangle ds$。

对 $z>0$，$R_z=(T+z)^{-1}$，$D_z=E R_z|_E$。对面散度源，$\|\partial R_z g\|\le\|h_g\|,\ \|TR_zg\|\le2\|g\|$。对 $e=Ee$ 用 $\|\partial R_z e\|^2\le\langle e,E R_z e\rangle$；结合 (2962) 解标量二次不等式即得
$$
 \|E R_z g\|\le2 L_m H(g),\qquad \|D_z\|\le C L_m^2
                    \quad (z>0\text{ 为实数}).                    \tag{2964}
$$
复测试取实部，伴随界相同。$E$ 在每块板上是有限维居中多项式空间。对它和 $a,g$，[R31 (309)](ROUND31_LOW_FREQUENCY.md) 给 $R_z$ 的逐板零宽极限。若 $\kappa C L_m^2<1/2$，有限秩预解公式给
$$
 \langle a,[(T'+z)^{-1}-R_z]g\rangle
 = \langle E R_z^*a,\ J(I-D_zJ)^{-1} E R_zg\rangle .               \tag{2965}
$$
它在逐板 $z=0$ 也存在。对任一居中多项式源，整向量的零宽极限同理由原 $R_z$ 及 $R_z E$ 在这块板上的收敛给出；没有假定 $T'$ 是随机过程。由 (2964) 得 (2957) 的预解部分。式 (2965) 还给出移去这一批顶点的一阶带号变化 $\langle E R_z^*a,J E R_zg\rangle$，误差至多 $C H(a)H(g)(\kappa L_m^2)^2$。任意 $k$ 次这种选中插入在原传播之间的整体系数至多 $C H(a)H(g)(C\kappa L_m^2)^k$；展开的只是选中顶点的扰动参数。未对物理四次力作全板 Taylor 余项假设。

## 5. 代回先直流的原热差

现在取 $\widetilde U=U$。定义 $U'=C_m U$，$P=\Pi_2+\Pi_4,\ A=PT|_P$。由于只移去四至六次的非对角对，$A$ 不变，$T'^*=\Theta T'\Theta$。置 $x_0=A^\dagger g,\ u'_0=U'x_0,\ w'(s)=U'e^{-sA}g$。对每个固定板，按 R128 对两个端点作变常数及逐板零宽反解，$T'$ 的多项式零宽极限已由第 4 节支付。结合 (2957)，用相同 $t_0=n/\delta$ 得
$$
 \begin{split}
 G_n-G_\ell={}&\mathcal J^A_{t_0}-\langle a,x_0\rangle
   +\int_{r+s+u\le t_0}\!\!(1-(r+s+u)/t_0)
               \langle\Theta w'(r),e^{-sT'}w'(u)\rangle\,dr\,ds\,du\\
   &-\langle\Theta u'_0,(T'+0)^{-1}u'_0\rangle
               +O_\ell(\epsilon L_m^2)+o(1).
 \end{split}                                                         \tag{2966}
$$
这里每个出现的真实六次端源已经**完全不依赖两侧薄层内的全部动量**。实际删去的顶点可有同频、近等频或全新频率，也容许中央先离开六次再回来。两端和中央一起作比较才得到此界，不能在原零宽配对里单独截去任意一端后沿用该误差。

还有两项可核对的物理后果。第一，原穿板净热里可同时对 $2\leftrightarrow4$、$4\leftrightarrow6$ 删除输出仍含薄层动量的升阶及其回程。用 $E=Q_m(\Pi_2+\Pi_4+\Pi_6)$、取两个反对称块之和，同一证明成立；$2\to4$ 的 $C\epsilon$ 界由单顶点平方和同理得。对 $2\to4$ 的裸输入 $b=\sigma/M$，整个 $Ub$（此处 $U=\Pi_4 T\Pi_2$）都含面动量，故从这个未经传播的 $b$ 出发的首次升阶在比较动力学中为零。对真实与同浴 Hartree 净热之差，保留原 Hartree 基线不动，所付费用仍由 (2957) 控制。若采用同时删除，(2966) 的低块亦应随之改变；式中使用的仅为 $4\leftrightarrow6$ 的删除。

第二，取任意薄层内归一化的四阶局部动量 Hermite 和 $f$，例如分处两侧的 $\mathrm{He}_4(p_i)$ 以相反符号按面求和。其任一标记出生 $e=\widetilde U f$ 仍含薄层内三个动量 Hermite 指标。对完整原过程，(2963)–(2964) 给
$$
 \sup_{t>0}|\mathcal J_t^T(e,b)|+
 \sup_{z\ge0}|\langle e,R_z b\rangle|
         \le C_\ell L_m\epsilon\sqrt{\rho}\,\|f\| .                 \tag{2967}
$$
因而 [R128 §6](ROUND128_SIX_LINE_RETURN.md) 的局部六次探针即使移到逐渐加深的两层、只保留互异的新生波数，也不能产生尺寸无关的全时热读数。本式估计的是单个给定源到原面热的响应；(2966) 则约束移除这种升降后任意多次返回造成的总变化。

结合 [R128 (2954)](ROUND128_SIX_LINE_RETURN.md) 的离散刚度窗计数，还可把真正零宽的横向增益写明。取 $m=\lfloor\sqrt{\log(n+2)}\rfloor$，保留一个薄层动量时，对以下三种出生标记，(2957) 的统一费用分别为
$$
 \begin{array}{c|c}
 \text{指定一只新生腿的横波数轨道，或两只新生腿轨道重合}
       &n^{-3/2+o(1)}\\
 \text{一次精确横向刚度匹配}& n^{-1+o(1)}\\
 \text{一次宽 }1/n\text{ 的横向刚度匹配}
       & n^{-1+o(1)}\sqrt{\log(en)} .
 \end{array}                                                         \tag{2968}
$$
固定 $m$ 时可分别去掉指数中的 $o(1)$。用 $\rho\le C/M^2,\ C/M,\ C(M^{-1}+n^{-1}\log(en))$ 即得。若两个要求相关，不能把两个占比盲目相乘。没有薄层动量的散射不能仅从 (2968) 删除。

## 6. 有限核对与未闭合项

[真实 Gibbs 有限矩阵](../scripts/check_layer_momentum_return.py)及[输出](../scripts/round129_layer_momentum_return.json)用三、四层单列原板，位置积分用链上 Gauss–Hermite 转移，动量用归一 Hermite 基。压缩到六次时分别有 609 和 2082 个居中偶次坐标。弱 Hamilton 矩阵由两个梯度的反对称配对构造，面耗散逐动量指标给出。在零宽和正宽 $0.08$ 上同时核对预解差、一次插入、完整六次端源公式，以及若将最后一个薄层动量也删掉会怎样。四层、$\epsilon=.35$、90 点求积、深度一的零宽中，原与比较矩阵的配对之差是 $-4.23310\,10^{-5}$；进一步删除消耗最后一个薄层动量的顶点，额外差是 $+3.49075\,10^{-5}$。两类不宜合并。三层另用 70 和 94 点求积比较。数值只对该有限矩阵取 DC，未用它替代完整原板。

[三角时窗双算](../scripts/check_strip_heat_windows.py)及[输出](../scripts/round129_strip_heat_windows.json)用三层矩阵在 $t=.5,2,8,32$ 比较原热与移去仍带面动量的顶点后的热。矩阵指数原函数直接积分，与 64 点 Duhamel 求积相差不超过 $7\,10^{-14}$。各时长的差可异号。

[三维真实双浴轨道](../scripts/check_fresh_interior_six.py)及[输出](../scripts/round129_fresh_interior_six.json)直接检验 (2967) 的单源读数。$(n,M,m_\mathrm{probe})=(4,3,1),(5,4,1),(6,4,2)$，两侧探针均已移进板内；同时测全部出生和三只新生波数轨道两两不同的出生。两组各 1024 个独立 Gibbs 构型拟合位置线性投影，另用 384 条原轨道验证，$t/n=1/2,1,2$，步长 $1/16,1/32$ 共噪。与 [R128](ROUND128_SIX_LINE_RETURN.md) 相同，对给定拟合，三阶内点 Hermite 与同初态谐面热的平均配对严格为零，可作控制变量。三板的互异部分与完整源的静态平方比约 $.464,.713,.686$；最后一板在 $2n$ 的互异源读数为 $+0.000177\pm0.000329$（一个条件标准误），细减粗 $-0.000048$。这些数字没有分辨极限符号；数据同时保留两份投影拟合的差。

**关口。** (2966) 把从穿板至逐板直流的原带号差中、六次输出仍携带薄层动量的全部往返删到了小量。剩余源允许纯位置、只有深处动量，及顶点刚刚消耗最后一个薄层动量；它们可以在中央按任意次数返回。下一步直接估计 (2966) 中这些源在长等待下的带号响应，特别是纯位置出生与深处动量之间的耦合。未独立复核上游全链，未运行 Lean 或 CI。
