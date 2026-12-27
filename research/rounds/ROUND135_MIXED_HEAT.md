# R135　把热流的二次发射限制在板内部的格点对上

模型和极限次序沿用 [R134](ROUND134_FACE_ROTATION.md)。$T=-L=H+D_F$，$H$ 是负 Hamilton 生成元，$D_F=\partial^*\partial$ 是两面动量耗散，$b=\sigma/M$。先取温差导数与有限板直流，随后 $M\asymp n,\ n\epsilon^2\to\ell>0$，最后才讨论 $\ell\to\infty$。$\Pi_j$ 按原 Gibbs 正交分阶，$P=\Pi_2$ 取全场变号偶、居中的二次空间，$Q=1-P$ 在该对称类内计算。工作在整个偶空间再限制到热对称亦可。本轮从原 $T$ 开始，将 [R99 式 (2463)](ROUND99_DELAYED_HEAT.md) 的同一早窗与逐板直流相比较。没有把 R132–R133 的其它比较生成元未经核对地叠加在本轮的真实力上。

## 1. 一只动量在薄层、另一只在板内时

令 $I=\Lambda_d$ 为距任一浴面不超过 $d$ 个法向键的格点。写 $\xi=q^{\circ3}-H_1q$，$\Sigma=\mu[qq^\top]$，$F=K_0q+\epsilon q^{\circ3}=\Sigma^{-1}q+\epsilon\xi$，最后一式由真实分部。取正交归一的动能基 $p_i p_j$（$i<j$）及 $(p_i^2-1)/\sqrt2$。令 $W_k$ 为真实二至四次耦合限制到至少一只动量在 $I$ 的这部分基，别处延零。对 $i\in I,\ j\notin I$ 的跨层输入定义
$$
 \begin{split}
 \phi_{ij}&=-\epsilon[q_j(q_i^3-H_{1,ii}q_i)]^\circ,\qquad
 e_{ij}=-\epsilon p_j\sum_{l\ne i}H_{1,il}q_l,\\
 W_k(p_i p_j)&=T\phi_{ij}+e_{ij}+
              \epsilon p_i\{\xi_j-(3q_i^2-H_{1,ii})q_j\}.
 \end{split}                                                        \tag{3036}
$$
等号由 $W_k(p_ip_j)=\epsilon(p_i\xi_j+p_j\xi_i)$ 直接相减。两点均在 $I$ 时取 $\phi=e=0$，剩余的整个 $W_k$ 仍含一只 $I$ 动量，对角项也如此。将 $\phi,e$ 线性延拓成 $K,E$，在输入正交补置零。记末项族为 $Y$。则
$$
 W_k=TK+E+Y,\quad \|K\|+\|Y\|\le C\epsilon,\quad
 \|E\|\le C\epsilon^2,\qquad B_0=T-[W_k]_{\rm sk}+[E]_{\rm sk},
 \quad (1-K)^*T(1-K)=B_0+[Y]_{\rm sk}.                            \tag{3037}
$$
$[Z]_{\rm sk}=Z-Z^*$。$E$ 在真实二次块内，仍保留。估其范数用 [R134 式 (3024)](ROUND134_FACE_ROTATION.md) 和动量的独立性。$Y$ 的输出至多四次、至少含一只 $I$ 动量。对一行任意系数 $a$，强凸位置 Gibbs 给 $\|q_i^2(a\cdot q)\|_2\le C|a|$，因为线性坐标组合一致次高斯。$\|\sum_j a_j\xi_j\|\le C|a|$ 由三次 Gram 界。相应行按各 $p_i$ 正交求和，两只都在层内时用对称系数矩阵同估。于是 $\|TK\|\le C\epsilon$，真实位置 Poincaré 给 $\|K\|\le C\epsilon$。$K^2=0$，$K$ 的像只有位置，$T^*K=-TK$、$K^*TK=0$，展开得合同式。这个改变允许另一只动量离面任意远。

## 2. 混合二次输入的真实力和应力

每个位置－动量混合二次输入 $f=p^\top Lq$ 有唯一正交分解
$$
 f=p^\top S q+ f_\Omega,\qquad f_\Omega=p^\top\Omega\Sigma^{-1}q,
 \quad S^\top=S,\quad\Omega^\top=-\Omega,\quad
 \Omega\Sigma^{-1}+\Sigma^{-1}\Omega=L-L^\top .                     \tag{3038}
$$
$\Sigma$ 的谱上下界一致，来自固定次数真实 Gram，因此 $\|\Omega\|_{\rm HS}+\|S\|_{\rm HS}\le C\|f\|$。$p^\top S q$ 是居中二次位置函数的时间导数。为同时处理全部 $\Omega$，在整个混合空间逐动量行作变换
$$
 V_r=1+N,\qquad N(p^\top Lq)=\epsilon p^\top L\Sigma\xi,\qquad
 V_r f_\Omega=p^\top\Omega F,\qquad N^2=0,\quad\|N\|\le C\epsilon .
                                                                    \tag{3039}
$$
$N$ 在该混合空间的正交补为零，像是单动量真实纯四次。变换保留每一行动量的站点，任意行集上的动量投影与它交换；特别 $\|\partial Ny\|\le C\epsilon\|\partial y\|$。令 $B_1=V_r^*(B_0-D_F)V_r+D_F$。真实耗散的变换差 $V_r^*D_F V_r-D_F$ 是 $O(\epsilon)$ 的有限秩算子，两端均有浴面动量。这一步保留该差的费用。

对实际转动直接微分，$F^\top\Omega F=0$，$\operatorname{tr}(\Omega\nabla^2U)=0$。故 $H(p^\top\Omega F)=-p^\top\Omega(\nabla^2 U)p$，其条件动量均值为零。[R119 式 (2829)](ROUND119_SLOW_HEAT_CHANNEL.md) 中的保守恒等式在浴面处也成立，耗散已在上式单列。$B_0-H-D_F$ 作用于 $f_\Omega$ 及 $Nf_\Omega$ 仅补二次动能，因为 (3037) 的两只修改均由动能空间发出。$N^*$ 湮灭偶动量输出。因而
$$
 Q B_1 f_\Omega
   = -3\epsilon\sum_{i<j}\Omega_{ij}p_i p_j
          \{q_j^2-\Sigma_{jj}-q_i^2+\Sigma_{ii}\}
   =:\mathcal S(\Omega).                                             \tag{3040}
$$
尤其没有纯位置输出和六次输出。即使两个点相距与板厚同阶，也保留同一对动量。真实低块还含平均刚度交换子，不把它删去。

对 (3038) 的梯度部分，令 $P_g$ 投影到所有 $p^\top S q$，$U_g=Q(B_1-D_F)P_g$。其像是偶动量、真实四至六次，$\|U_g\|\le C\epsilon$：原混合二次越界仅来自立方力，$N$ 的作用付一次 $\epsilon$，物理生成元在固定次数间一致有界，见 [R129 式 (2959)](ROUND129_SIXTH_DC_RETURN.md)。$B_1$ 在居中纯二次位置势上仍为 $T$，因 $N^*$ 不读纯二次速度。本式在伴随上变号。记 $A_q$ 为 $T$ 限制于这些势，$A_q^{-1}$ 在 $P_g$ 上一致有界。于是
$$
 K_g=A_q^{-1}U_g^*,\qquad V_g=1+K_g,\qquad
 B_2=V_g^*B_1 V_g=B_1-[U_g]_{\rm sk}.                              \tag{3041}
$$
这里 $K_g^2=0,\ K_g^*B_1K_g=0$。改变后梯度输入全部留在二次块。纯二次位置输入和 (3037) 已处理的动能输入仍然没有越界，因为 $V_r^*$ 对奇动量仅从四次往下读，$U_g$ 只读梯度。对两只动量都在 $I^c$ 的动能输入，越界项仍是原 $\Pi_4T$ 的同点立方替换。

## 3. 删除与薄层相交的全部转动应力

从任意测试 $y$ 的混合二次分量按 (3038) 提取 $\Omega_y$，将 (3040) 限于至少一站在 $I$ 的对，得 $W_s y$。定义
$$
 S_d=B_2-[W_s]_{\rm sk},\qquad V=(1-K)V_r V_g,\qquad C_d=V^*T V .
                                                                    \tag{3042}
$$
$S_d$ 是 $T$ 的有界反对称扰动，有同一面耗散。$V,V^{-1}$ 均距单位算子 $O(\epsilon)$，保持生成元域，$V^{-*}b=b$。$C_d$ 的耗散形式 $\|\partial V y\|^2$ 与 $\|\partial y\|^2$ 一致等价。全部有限秩变换的行列为固定板多项式。

现在给这次删法的两端估计。记 $P_I$ 投到次数不超过六且含至少一只 $I$ 动量的空间，$O y=(P_I y,P_g y)$。由 (3037)–(3042) 的展开，
$$
 C_d-S_d=V_r^*[Y]_{\rm sk}V_r+(V_r^*D_F V_r-D_F)+[W_s]_{\rm sk},
 \qquad |\langle x,(C_d-S_d)y\rangle|
       \le C\epsilon\|Ox\|\,\|Oy\| .                                \tag{3043}
$$
前两项两端各至少有一只 $I$ 动量，$V_g$ 不会改变它们。对最后一项，设 $L_y$ 是混合二次系数，则 $\Omega_y=(L_y-S_y)\Sigma$。$I$ 行的 $L_y$ 受 $\|P_I y\|$ 控制，$S_y$ 的所有行受 $\|P_g y\|$ 控制。由斜对称性即控制全部触及 $I$ 的对。高端不同无序动量对正交，四次位置矩一致有界，且始终留有 $I$ 动量。这解释了为什么单纯把真实力中的转动分量投到浴面，漏估其梯度补偿，会丢掉 (3043) 的一个端。

对 $d\le\log n$、$2d+2<n$，令 $L_d=C e^{C d}$。有
$$
 \|Oy\|\le C L_d(\|\partial y\|+\|C_d y\|),\qquad
 \|Oy\|\le 2C L_d(\|\partial y\|+\|S_d y\|)                         \tag{3044}
$$
当 $C\epsilon L_d$ 充分小时成立，伴随有同样结论。确实，$\|P_I y\|\le C\|P_I V y\|$，因为 $K,K_g$ 只增加纯位置，而 $V_r,V_r^{-1}$ 保每一动量行，只在二、四次单动量间作用。[R131 式 (2983)](ROUND131_INTERFACE_HEAT.md) 及动量 Hermite 分解在 $Vy$ 上给第一项；$TVy=V^{-*} C_d y$。再用 $C_d^*\phi=-T\phi$ 对所有居中纯二次位置势 $\phi$，得 $\|P_g y\|\le C\|C_d y\|$。这是因为 $V$ 在这些势上恒等，其伴随在二次位置梯度上也恒等。换 $T^*$ 即给伴随。最后由 (3043) 吸收 $C\epsilon L_d\|Oy\|$，得到第二式。

$G_n=1/2-m_T(0)$，$m_B(z)=\langle b,(B+z)^{-1}b\rangle$，$\mathcal J_t^B$ 是同面源的三角热配对。若 $C\epsilon L_d^2$ 充分小，则
$$
 \begin{split}
 |m_T(0)-m_{S_d}(0)|&\le C\epsilon L_d^2,\\
 \sup_{t>0}|\mathcal J_t^T-\mathcal J_t^{S_d}|
       &\le C\{\epsilon L_d^2+\epsilon\log(e/\epsilon)\}.
 \end{split}                                                        \tag{3045}
$$
比较 $C_d,S_d$ 时，对两侧常输入原函数应用 (3044)、能量式与三角 Duhamel，正反两侧的 $O$ 测试时间均方根均至多 $C L_d$，见 [R129 式 (2963)](ROUND129_SIXTH_DC_RETURN.md)。对正实宽亦如此。压缩预解 $O(C_d+z)^{-1}O^*$ 的范数至多 $C L_d^2$，由 (3044) 与能量二次不等式得出。由 (3043) 在有限维像上写 $C_d-S_d=O^*JO$、$\|J\|\le C\epsilon$，有限秩预解式遂在逐板零宽延拓。逐板存在性在 $C_d$ 上先由 [R31 式 (309)](ROUND31_LOW_FREQUENCY.md) 应用于 $V^{-*}$ 作用后的居中多项式。具体地，合同变换后的质量为 $H_m=V^{-*}V^{-1}$；$z(T+zH_m)^{-1}$ 在居中空间强趋零，先对 $T$ 的像用恒等式、再由伴随核仅有常数与一致范数界取稠密极限。故 $(T+zH_m)^{-1}$ 对逐板有 Poisson 解的源趋于同一解。得到 $m_{C_d}(0)=m_T(0)$。有限时比较 $C_d,T$ 另付质量 $H_m-I$，按 [R133 式 (3014)](ROUND133_SYMMETRIC_RETURN.md) 的右半平面能量式和 $m(z)/z^2$ 逆变换，费用 $C\epsilon\log(e/\epsilon)$。

因此可取 $d=\lfloor c\log n\rfloor$，固定 $c>0$ 足够小，两项都为 $o(1)$。取 R99 已匹配的 $t_0=nR,\ R\to\infty,\ R\delta_{99}^2\to0$，则
$$
 G_n-G_\ell=\mathcal J_{t_0}^{S_d}-m_{S_d}(0)+o(1),\qquad
 Q S_d P=U_{\rm kin}^{I^c}+\mathcal S(\mathbf1_{I^c\times I^c}\Omega_{(\cdot)}).
                                                                    \tag{3046}
$$
$U_{\rm kin}^{I^c}$ 只读两条腿都在层外的二次动能，并作原 $\Pi_4 T$ 发射。等式右边没有其它二至高次边，回程取相反伴随。横动量、其余位置腿、中央高阶传播与整个低阶矩阵均保留；不宣称每个二次观测都在板内，也不把 (3037) 的二次修正当成零。此处只用了 R99 的原热时间端点和本轮的变换。R133 针对四至六次的位置梯度投影未同时施于 $S_d$。

## 4. 内部重复横波数的动态费用

对 (3046) 的一个保留顶点标记三条新线。对动能是用一只动量换三只同站位置；对应力是保留一只动量旁观、另一站产生一只动量和两只同站位置，$i,j$ 两种指派分别取。以真实独立动量 Hermite 二次及真实位置二次实现应力，去掉 $\Sigma_{ii}$ 后没有低次。给定被替换腿及旁观腿的横波数，若每个输入至多允许比例 $\rho$ 的三元组，则
$$
 \|W_{\rm mark}\|\le C\epsilon\sqrt\rho,\qquad
 |\mathcal J_t^{S_d}-\mathcal J_t^{S_d-[W_{\rm mark}]_{\rm sk}}|
       \le C t\epsilon\sqrt\rho .                                    \tag{3047}
$$
系数抽取到 $\Omega_y$ 的一致界见 (3038)，先抽取再作标记。对固定轴向格点对，有序三元组输出块正交、每个横向因子 $M^{-2}$；按 [R128 式 (2949)](ROUND128_SIX_LINE_RETURN.md) 在最高张量中求平方和再用固定阶真实 Gram。薄层条件只看轴向坐标。应力公式可用全有序对表成两项之和，对角上相消，选取尊重槽位对称的标记或分别控制两项，不在 Fourier 空间插入不相容的逐点条件。两侧常输入原函数范数在 $[0,t]$ 至多 $C\sqrt t$，均用面散度能量式；三角 Duhamel 给第二式。因而即使母点都在板内部，三元组精确重用一个指定外部波数至正负号（或两只新波数相等至正负号），$t\asymp n$ 时这部分原热比较算子中的动态费用为 $O_\ell(\sqrt n/M)=O_\ell(n^{-1/2})$。它仅是该标记在 $S_d$ 中的变化，回到物理有限窗另有 (3045) 的费用。$t$ 因子不能用于逐板 DC。

## 5. 同浴 Hartree 差中首次离开二次层的带号项

为独立核对上面处理的是哪些物理发射，回到未作任何变换的原模型。取 [R127 式 (2938)](ROUND127_SLOW_FACE_RESPONSE.md) 的真实力插值 $F_\lambda=K_H q+\lambda\epsilon(q^{\circ3}-3cq)$，平衡也随之改变。令 $A_\lambda=\Pi_2^\lambda T_\lambda|_{\Pi_2^\lambda}$，$V_t^{\lambda,2}=1/2-\mathcal J_t^{A_\lambda}$。同浴相减完整地等于 $(V_t^{\lambda,2}-V_t^H)+(V_t^\lambda-V_t^{\lambda,2})$，第一项仍有自身的二阶变化。一次导数沿用 (2938)，下面算第二项第一次非零的系数。

写 $Y(s)=\mu_H[(q,p)(0)(q,p)(s)^\top]$，$Y_{ab}$ 取 $a,b\in\{q,p\}$，$Z=Y_{qq}$。$P_u^Hb$ 的混合系数为 $L(u)$，纯动量系数为 $D(u)/2$。若 $E_{pq}(u),E_{pp}(u)$ 是相空间阻尼传播矩阵的动量两块，$D_b$ 为左正右负的面矩阵，则 $L=E_{pp}^\top D_b E_{pq}/M,\ D=E_{pp}^\top D_b E_{pp}/M$。取 $\Omega K_H+K_H\Omega=L-L^\top$，三种入射臂的系数为 $B_p=D,\ B_g=L-\Omega K_H,\ B_r=\Omega K_H$。它们的四次源为 $\epsilon\sum_{ij}(B_\alpha)_{ij}:q_i^3 a_j:$，$a=p,q,q$ 分别对应动能、梯度、转动。对源在时长 $r,u$ 发射，令
$$
 \begin{split}
 K_{\alpha\beta}(r,s,u)=\epsilon^2\sum_{ij,kl}
   B_{\alpha,ij}(r) B_{\beta,kl}(u)
 \{6Z_{ik}^3(Y_{ab})_{jl}
       +18 Z_{ik}^2(Y_{qb})_{il}(Y_{aq})_{jk}\}(s),\\
 \lim_{\lambda\downarrow0}
 \frac{V_t^\lambda-V_t^{\lambda,2}}{\lambda^2}
 =-\!\!\int_{r+s+u\le t}\!\!
 (1-(r+s+u)/t)\sum_{\alpha,\beta}\theta_\alpha K_{\alpha\beta}(r,s,u)
 \,dr\,ds\,du,\qquad (\theta_p,\theta_g,\theta_r)=(-1,1,1).
 \end{split}                                                        \tag{3048}
$$
所有时长非负。按 [R128 式 (2945)–(2948)](ROUND128_SIX_LINE_RETURN.md) 将低块换为单独的二次，原完整中间半群与两个真实升阶相接。固定板、固定有限 $t$ 先令 $\lambda\downarrow0$，两端除 $\lambda$ 后分别趋于上面的谐四次源，中间传播在有限次测试上由一次 Duhamel 及有界 Gibbs 矩回到谐传播。左端的动量反演给 $\theta_\alpha$。四腿全部跨时间 Wick 配对，最后一只腿与对面最后一只相配有 6 种，否则有 18 种。公式可逐板取 $t=n$ 评估，没有把固定板的 Taylor 余项外推到整列动力学时间，也未从单独的转动自配对代替九项合计。

## 6. 有限检查和未付项

* [真实单柱 Galerkin](../scripts/check_mixed_heat.py) 直接从位置积分构造所有矩阵。在三层六次和四层四次截断，合同与直接拆分的最大元误差和全部混合输入高端的误差均低于 $10^{-13}$。[四层 $\epsilon=.12$](../scripts/round135_mixed_heat.json) 本板电导为 $.12217063$，精确合同给相同数值，删去薄层耦合后为 $.12251151$。六对转动中只余两内部站之间的一对。复宽另用完整变换质量核对。为复用同一 Gibbs 基，[前轮程序](../scripts/check_diagonal_heat.py) 只增加可选返回值，默认输出另行核对。
* [三维三种物理入射臂](../scripts/check_mixed_excursion.py) 对三个有限板在 $t=n$ 用 16、32、64 段积分。[四键、横宽三](../scripts/round135_mixed_excursion.json) 的 64 段九项合计为 $-2.014\,10^{-4}$，转动自配对为 $-2.569\,10^{-5}$，所有涉及转动的项合为 $-2.678\,10^{-5}$。32 段总量为 $-2.149\,10^{-4}$。这是 (3048) 的有限给定时长积分，没有给原电导定号。[独立小耦合核对](../scripts/check_excursion_coefficient.py) 直接改变真实 Gibbs 四次矩阵，同时重算其二次压缩。三层单柱 $t=2$ 时 [差除以耦合平方](../scripts/round135_excursion_coefficient.json) 从 $-.07208$ 趋近 $-.08878$，对应谐积分外推为 $-.08910$。
* [真实三维原轨道](../scripts/check_rotation_paths.py) 每板用 4096 个独立 Gibbs 初态和另外 4096 个训练初态估计单点方差，沿两步长共同的 OU 创新，直接核对 $p^\top\Omega F$ 的保守时间导数及浴动量增量。[五键、横宽三](../scripts/round135_rotation_paths.json) 在 $t=2n$ 的路径积分均方根残差从 $.07478$（步长 $1/16$）降到 $.01867$（$1/32$）。细步长下中心四次应力与初始面热的三角配对为 $.0039\pm.0094$，误差为固定训练数据后一个轨道标准误，没有辨明该真实读数的符号。

**主线状态。** 在同一个逐板零宽与穿板窗之差中，现在只保留两个内部站点标签的二至四次发射。固定厚度仍缺 (3046) 中这些内部动能、双动量应力在完整半群和低阶矩阵下的带号合计。未得到微观直流匹配或厚板 Fourier 定律，未独立复核上游全链，未运行 Lean 或 CI。

## 7. 中央传播允许任意次数时，两端至少须各传播多久

令 $A_d=P S_d P|_P,\ U_d=Q S_d P$，在同一真实内积计算 $w_d(u)=U_d e^{-uA_d}b$。对 $d=\lfloor c\log n\rfloor$ 如 (3045) 选取，可固定 $a,c_1,\gamma>0$，令 $\tau=c_1 d$。沿固定 $\ell$ 的板列，
$$
 \|w_d(u)\|\le C\epsilon\{\exp[-2a(d+1)+C u]+\epsilon(1+u)\},
 \qquad \int_0^\tau\|w_d(u)\|\,du\le C_\ell\epsilon n^{-\gamma}.
                                                                    \tag{3049}
$$
在真实、同浴 Hartree 二次空间之间以相同最高系数识别，常数分别按各自平衡居中。范数与三个物理系数矩阵的平方和一致等价。原 $PTP$ 与谐 $T_{H,2}$ 的差在此坐标中为 $O(\epsilon)$：谐二次漂移的最高项保持二次，面耗散相同，额外的立方力乘一次导数的真实二次投影用 (173) 的固定阶 Gram 或 [R20 式 (174)–(176)](ROUND20_TRUE_ENDPOINT.md) 估计。特别对位置乘积应估**居中或投影后的部分**，不单估原单项式的体积迹。可直接对 $\sum L_{ij}\xi_i q_j$ 的居中式用真实位置 Poincaré，其两项梯度分别用 $\|\Gamma\|\le C$ 和逐行 $\|q_i^2(Lq)_i\|_2\le C|L_{i,\cdot}|$；线性力的修正矩阵一致有界。由 (3037)–(3043) 的有界有限秩改变，$\|A_d-T_{H,2}\|\le C\epsilon$，常数与 $d$ 无关。物理低块和谐低块分别收缩，坐标范数一致等价，因此它们作用于 $b$ 的系数差至多 $C\epsilon u$。

给两个格点指标 $(i,j)$ 乘权 $\exp[a(d_i+d_j)]$，$d_i$ 是到较近浴面的法向距离。谐生成元在二次最高系数上每步至多移动一只腿一层，带权算子范数有一致界。原面源的带权系数范数为常数，故时长 $u$ 后至多 $C e^{Cu}$。对转动还须解 (3038) 的矩阵方程。以 $K_H$ 代替 $\Sigma^{-1}$，相应 Sylvester 算子在 Hilbert–Schmidt 范数有一致有界逆，因为 $K_H\ge I$。其带权共轭与原算子只差 $O(e^a-1)$，由最近邻性及有界度逐行逐列求和。因此小的固定 $a$ 下其逆仍有界；转置也保持此权。改回实际 $\Sigma^{-1}$ 时，在无权范数的额外误差至多 $C\epsilon$，由 (3024)、$F$ 的分解及 $K_H=K_0+3\epsilon\operatorname{diag}c$。保留 (3046) 的两只内部腿要求 $d_i,d_j\ge d+1$，去掉权至少获 $\exp[-2a(d+1)]$。再乘实际顶点的 $C\epsilon$ 得首式。取 $C c_1<a$ 并略减幂以吸收 $\log n$，得次式。没有假定真实高阶传播有谐有限速度。

把它用于**完整中间半群**。以 $I_t$ 记 $\mathcal J_t^{S_d}-\mathcal J_t^{A_d}$，有
$$
 I_t=\!\int_{r+s+u\le t}(1-(r+s+u)/t)
             \langle\Theta w_d(r),e^{-sS_d}w_d(u)\rangle\,dr\,ds\,du,
 \quad
 |I_t-I_t[r,u>\tau]|
       \le C(\sqrt t\,b_\tau+t b_\tau^2),\quad
 b_\tau=\int_0^\tau\|w_d(u)\|du .                                    \tag{3050}
$$
第一式由 [R128 式 (2945)](ROUND128_SIX_LINE_RETURN.md) 的双侧 Duhamel 直接得出；$S_d$ 保有动量反演与伴随关系。只短一侧不能把另一臂各时刻都取绝对值。用
$e^{-vA_d}b-e^{-v S_d}b=\int_0^v e^{-(v-u)S_d}w_d(u)\,du$，
在固定 $r$ 后将另一侧与中央传播先作带三角权积分。两个半群对恒定面输入的原函数范数在 $v\le t$ 均至多 $C\sqrt t$，低块用 $\langle b,y\rangle=\langle h,\partial y\rangle$ 及同一耗散即可。对原函数按一次时间分部，整个剩余向量的范数至多 $C\sqrt t$。右侧短臂的情形由伴随反演或互换 $r,u$ 得到。两侧都短的交集由收缩直接付 $t b_\tau^2$，容斥给界。于是有某固定 $\eta>0$，对 $t\le n^{1+\eta}$，在实际 $S_d$ 净热的全部高阶往返里，任一侧于 $\tau$ 前离开二次层的带号合计均为 $o(1)$（例如取 $\eta<2\gamma$）。结论覆盖 $t\sim n$，只约束首、末两段二次传播年龄，允许中央任意高阶返回与等待。回到原热另付 (3045)。未在真正零宽删去这些短臂，也未确定两侧均较长时的主项。

[横模分解的谐低阶传播](../scripts/check_interior_heat_ages.py) 检查了两种内部系数的不同传播速度。[24 个法向键、横宽 13](../scripts/round135_interior_heat_ages.json) 在 $u=.25,d=4$ 的内部动能、转动系数范数分别约为 $9.0\,10^{-26},1.6\,10^{-8}$；$u=24$ 时为 $.0548,.0195$。短年龄处二者的空间尾不同，(3049) 对真实旋转抽取所付的空间尾不能按同点动能的数值省略。
