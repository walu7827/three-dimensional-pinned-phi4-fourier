# R137　整板动能返回的消去与穿板时间的带号热差

在 [R136](ROUND136_ZERO_AGE.md) 的同一真实三维板上，固定 $M\asymp n,\ n\epsilon^2\to\ell>0$。令 $T=-L=H+D,\ D=\partial^*\partial$，$H$ 为负 Hamilton 生成元，$\partial$ 只读两张真实 Langevin 浴面。$b=\sigma/M=\partial^*h_b$，$\Theta$ 反转全部动量。$G_n$ 是每块板先取温差导数和直流所得的电导。$V_t$ 为同一净浴热的方差除以 $2tM^2$。本轮在原生成元上直接处理 (3055) 的**整段常权输入**。短窗或单个标记的动能项不继承整段的相消。

## 1. 二次解的偶动量部分在穿板归一化下消失

取 (3054) 的 $X=X_1,\ x=(Z^\top X Z/2)^\circ=x_e+x_o$，下标为动量偶、奇。$x_o=p^\top L_xq$，$P_x=X_{pp}$。令 $A=\Pi_2 T\Pi_2$，则 $Ax=b,\ G_{2,n}=1/2-\langle b,x\rangle\to C_{\rm free}$。本节用 [R38 (434)、(439)–(442)](ROUND38_ZERO_WIDTH.md) 的显式二次试探和 [R35 (369)–(373)](ROUND35_LAYER_REPAIR.md) 的真实近面函数。记奇二次函数 $f$、面行 $d_p,d_q=-\partial f$ 如 [R37 (422)–(424)](ROUND37_GIBBS_RETURN.md)。偶函数 $g$ 满足 $Hg=\partial^*j$，取 [R123 (2883)](ROUND123_HARMONIC_RESISTANCE.md) 的归一化。则
$$
 \|\partial (x_e-g)\|+\|\partial x_o+j\|+
 \|\partial (x_o+f)\|=o(1),\qquad
 \frac{\|x_e\|+\|x_o+f\|}{\sqrt n}=o(1).
 \tag{3062}
$$
第一部分需要两组试探同时用于**同一个低块解**。在零宽取 (442) 的 $r_+,v_+$ 及 $r_-=-f,\ v_-=d_p+d_q$。它们满足 $A r_\pm=\Pi_2\partial^*v_\pm$。面动量与位置行分别估计，(441)、(424)、(371) 给
$\|s\|=o(1),\ s=h_b-v_+-v_-$；$\|\partial r_+-\partial g\|+\|j+d_q\|=o(1)$。在 (371) 中取增长慢的截断阶，使 $\epsilon H_m=o(1)$。令 $y=x-r_++f$。低块能量式给 $\|\partial y\|\le\|s\|$。不同动量奇偶的面梯度正交，由此取出 (3062) 的三个面界。

下面给出第二部分的尺寸估计。以真实匹配刚度 $K=\Sigma^{-1}$ 的**谐**二次系数计算。$y$ 精确满足 $T_K y=\partial^*s$，因为 (434) 的双线性型和面线性向量与二次测试梯度的配对都只用二阶矩。居中常数随测度取值。于是 $H_K y=\partial^*r,\ r=s-\partial y$，在一致等价的二次系数范数中，$r$ 的所有线性面行的总平方和是 $\eta_n^2=o(1)$。横向不变性使左右只在同一实横模内联结。以 R37 (412) 的本征模和两种频率符号写该谐 Hamilton 方程。在包含第 $j,l$ 条腿的每个系数上，除数为 $\pm\omega_j\pm\omega_l$；法向镜像奇排除 $j=l$。对一面行 $r_l$，其 $j,l$ 右端最多为 $C(|r_l|+|r_j|)/\sqrt{n+1}$，因为外腿的面振幅至多 $C/\sqrt{n+1}$，能量坐标变换一致有界。两张面和两种符号只增加固定倍数。

称 $\sin\theta_j\ge a$ 的腿为所选腿，$0<a<1/2$。至少有一条所选腿时，R37 (417) 前的频差界给除数绝对值至少 $ca|j-l|/(n+1)$。先对指标差用 $\sum_{m\ne0}m^{-2}<\infty$，再求各横模平方和，得到
$$
 \|y_{\text{至少一条所选腿}}\|_{\rm coeff}
       \le C\sqrt{n+1}\,\eta_n/a .
 \tag{3063}
$$
这里的截取是谐系数截取，并保持动量奇偶。真实二次范数用固定阶 Gram 等价控制。对剩下两条腿，角间距 (412) 给每个横模只有 $O(1+na)$ 个边缘法向模。$X$ 的算子范数至多 $C/M$，所以 $x$ 在该小块的系数平方和至多 $C(1+na)$，偶、奇部分皆然。(442) 的 $\|r_+\|\le C\sqrt{1+\epsilon(n+1)}$。$f$ 的显式主矩阵 $S(K_0+3\epsilon c I)/(2M)$ 也有算子界 $C/M$，其余 $\epsilon J/(2M)$ 的总平方和至多 $C\epsilon(n+1)$，见 R37 (409)。合并给 (3062)，可取 $a=\max(\sqrt{\eta_n},n^{-1/4})$。这一步避免用最慢二次特征值的倒数放大一个面误差；没有对非线性高阶方程除频差。

## 2. 原四次动能对零频及穿板窗的自配对和交叉

写 $u=Tx-b=u_e+u_o$，按动量奇偶分解。由 (3055)，$u_o=\epsilon\sum_{ij}(P_x)_{ij}p_j\xi_i$ 是全板动能发射，$u_e$ 是纯位置四次。两者普通范数至多 $C_\ell$。事实上用 (3054) 的谐 Lyapunov 等式，还有逐点表示
$$
 u_e=(F-Kq)^\top L_x q,\quad u_o=(F-Kq)^\top P_xp,\qquad
 u_o=Ty_0+\partial^*a_0,\quad
 y_0=x_e-g,\quad a_0=j+\partial x_o-\partial y_0 .
 \tag{3064}
$$
第一对等号直接从 $Tx-T_Kx$ 得，两部分都是真实纯四次，因为 $Ax=b$。第二式用 $u_o=H x_e+D x_o$ 和 $Hg=\partial^*j$。由 (3062)、(2883)，$\|\partial y_0\|+\|a_0\|=o(1),\ \|y_0\|=o(\sqrt n)$。另有 $|\langle u_e,y_0\rangle|=o(1)$：$x_e$ 与 $u_e$ 正交，$g$ 在 (369)–(371) 的显式二次试探以外只含范数至多 $C\epsilon H_m=o(1)$ 的居中修正。该内积是奇偶不同的交叉中必须单独检查的项。

记 $P_t=e^{-tT}$，$J_t=\int_0^t(1-s/t)P_s\,ds$，$\bar P_t=t^{-1}\int_0^tP_s ds$。$J_\infty$ 为逐板零宽 $R_T$。对每个固定 $c>0$，
$$
 \sup_{cn\le t\le\infty}
 \big(\langle u_o,J_t u_o\rangle+
     |\langle u_e,J_t u_o\rangle|+|\langle u_o,J_t u_e\rangle|\big)=o(1).
 \tag{3065}
$$
给出时间一致的证明。对有限 $t$ 置 $W_t(v)=\langle v,J_t v\rangle=\|\int_0^t v(X_s)ds\|_2^2/(2t)$。正向 Dynkin 分解给 $W_t(Ty)^{1/2}\le\|\partial y\|+\sqrt{2/t}\|y\|$；面散度由 [R127 (2931) 后](ROUND127_SLOW_FACE_RESPONSE.md) 给 $W_t(\partial^*a)^{1/2}\le\|a\|$。所以 $W_t(u_o)=o(1)$。$u=Tx-b$、$\|\partial x\|=O(1)$ 及 $\|x\|=O(\sqrt n)$ 亦给 $W_t(u_e)=O_{\ell,c}(1)$。

对 $v=u_e$，$J_t T=I-\bar P_t$。平稳反向过程的条件期望给 $\|\int_0^tP_s^*v\,ds\|\le\sqrt{2t W_t(v)}$。令 $k_s=\int_0^sP_r^*v\,dr$，其强迫能量等式给 $\int_0^t\|\partial k_s\|^2ds\le tW_t(v)$。于是
$$
 |\langle v,J_t u_o\rangle|
 \le |\langle v,y_0\rangle|
       +\big(\sqrt{2/t}\|y_0\|+\|a_0\|\big)\sqrt{W_t(v)} .
 \tag{3066}
$$
交换两端由时间反演恰好变号。这不是仅用两个方差较小就声称带号交叉消失。逐板 $t\to\infty$ 时 (309) 适用于各个居中多项式，故同一一致估计包括 $J_\infty$。从此可在原参数的常权四次输入中，扣去**所有深度**的动能自配对及其与位置输入的两种交叉。

## 3. 直接用于原净热的平方与两种时长

$V_t=1/2-\langle b,J_t b\rangle$，记 $\Delta_t w=w(X_t)-w(X_0)$。对 $cn\le t<\infty$ 一致有
$$
 V_t=G_{2,n}-
 \frac1{2t}\mathbb E_\mu\!
 \left(\int_0^t u_e(X_s)ds+\Delta_t x_o\right)^2+o_{\ell,c}(1),
 \qquad G_n=G_{2,n}-\langle u_e,R_Tu_e\rangle+o_\ell(1).
 \tag{3067}
$$
端点差的符号由原生成元决定。具体地对 $b=Tx-u$ 两端展开，用 $TJ_tT=T-(I-P_t)/t$、$T^*=\Theta T\Theta$ 和 $\langle\Theta x,u\rangle=0$，得到精确式
$$
 V_t=G_{2,n}+t^{-1}\langle\Theta x,(I-P_t)x\rangle
       -2\langle\Theta u,\bar P_t x\rangle-\langle\Theta u,J_tu\rangle .
 \tag{3068}
$$
第一项中的 $x_e$ 均用 (3062) 及收缩扣去。第二个配对中，$u_o$ 作左输入时用 $u_o=-T^*y_0+\partial^*(a_0+2\partial y_0)$；$T\bar P_t=(I-P_t)/t$，$\|\partial\bar P_t x\|\le\|x\|/\sqrt{2t}$，故这一部分为 $o(1)$。$u_e$ 配 $x_e$ 则用 (3066) 之前的条件期望界。最后的二次型用 (3065)。由稳态及反演，$\mathbb E[(\int_0^t u_e)\Delta_t x_o]=2t\langle u_e,\bar P_t x_o\rangle$，而 $\mathbb E(\Delta_t x_o)^2/(2t)=\langle x_o,(I-P_t)x_o\rangle/t$，得首式。固定板先让 $t\to\infty$ 即得次式。这里的 $o(1)$ 是随板列的上界，未把有限板等式写成无误差。

在真正的穿板时长，$\Delta_t x_o$ 一般不能删去。若 $t_0/n\to\infty$ 且 $(t_0/n)\delta_{99}^2\to0$，早端用 [R99 (2463)](ROUND99_DELAYED_HEAT.md)；此时端点差的平方根费用 $O(\sqrt{n/t_0})=o(1)$。所以
$$
 G_n-G_\ell=W_{t_0}(u_e)-\langle u_e,R_Tu_e\rangle+o(1).
 \tag{3069}
$$
两端都是同一个预先可算的纯位置源，保留真实 Gibbs 与全部动力学。也可以用 R37 的 $Y_n$ 和 $-f$ 替代 (3067) 的 $u_e,x_o$。由 (423) 及 (3064)，$u_e-Y_n=T(x_o+f)+\partial^*(\partial x_e-\partial x_o+d_p+d_q-h_b)$。面余项由 (3062)、(424) 趋零，原函数满足 (3062)，故其积分除以 $\sqrt{2t}$ 为 $o(1)$。这从物理二次解识别了 R37 中另一种纯四次读数的穿板端点。三维原净热的极晚端仍直接用 [R94 (2360)](ROUND94_RETURN.md)，未改变截断时间。

对 $u_e$ 的四次最高张量也可在 (3067) 按横动量选取。在给定被替换腿及旁观腿后，每个输入只取比例至多 $\rho$ 的有序新三腿，再作真实四次正交还原。记所得 $v$，有 $\|v\|\le C\epsilon\|L_x\|_{\rm HS}\sqrt{\rho}\le C_\ell\sqrt\rho$，由 [R128 (2949)](ROUND128_SIX_LINE_RETURN.md) 的计数和固定四阶 Gram。实标记可合并其反射像。这也涵盖任意两条横波数精确重复至正负号的并集，$\rho\le C/M^2$。若只在 (3067) 的位置力中扣除这些再用已有波数的输入，整个平方（含端点与其余返回）的变化至多
$$
 C_{\ell,c}\big(\sqrt{t\rho}+t\rho\big).
 \tag{3070}
$$
原平方根一致有界，由 (3067) 或 §2 即得；扣除的积分除以 $\sqrt{2t}$ 至多 $\sqrt{t/2}\|v\|$。穿板时长 $t\asymp n$ 下带号变化为 $O_\ell(n^{-1/2})$，重合部分的自配对为 $O_\ell(n^{-1})$。可用于 $cn\le t=o(M^2)$，两端可在全板深处。这里标记的是所读四次顶点的横波数，并不按同样的上界删除中央传播中任意一次回碰；(3070) 的 $t$ 不能取无穷。

## 4. 同浴 Hartree 差在穿板时长的完整二阶系数

[R135 (3048)](ROUND135_MIXED_HEAT.md) 算出离开二次空间又返回的首项。为看这个符号是否也是**原热**的符号，这里补算留在实际二次空间的全部同阶项。力插值与 [R136 (3060)](ROUND136_ZERO_AGE.md) 相同，$h=\lambda\epsilon$，$C=K_H^{-1}$，在每块固定板、固定 $t>0$（包括 $t=n$）计算右侧 Taylor 系数。$Z=(q,p)$，物理二次函数写成 $(Z^\top X Z/2)^\circ$。记 $A_H=\left(\begin{smallmatrix}0&I\\-K_H&-D_F\end{smallmatrix}\right)$，$\mathcal L_0 X=A_H^\top X+XA_H$。设 $dK=-6 C^{\circ3}$，$\mathcal L'_{dK}X$ 用漂移的左下块 $-dK$ 求导。

在相同协方差的高斯二次内积中，真实二次质量算子为 $I+hJ_1+h^2J_2+O_n(h^3)$。下面两算子只输出 $qq$ 块。记 $D_X=C X_{qq} C,\ v_X=\operatorname{diag}D_X$ 为对角向量，$\operatorname{Diag}$ 为造对角矩阵，则
$$
 J_1 X=-3\operatorname{Diag}v_X,\qquad
 J_2 X=9\{\operatorname{Diag}(C^{\circ2}v_X)+2C^{\circ2}\odot D_X\}.
 \tag{3071}
$$
立方和平方上标 $\circ$ 均为逐元运算。真实二次内积减去匹配高斯二次内积恰为四阶位置累积量与两个 $qq$ 矩阵的收缩除以四。对插入势 $\sum_i:q_i^4:_H/4$ 作有限板变分。一次的连通图有一个四线顶点，给 $-6\sum_i C_{ai}C_{bi}C_{ci}C_{di}$。二次时四条外线必须分成两对；两个正规序顶点之间恰连两条线，每种无序外部分对（共三种）的系数为 $18$，乘 $C_{ij}^2 C_{ai}C_{bi}C_{cj}C_{dj}$ 后对 $i,j$ 求和。单点无外线的图及二二不连通图在累积量中消去，顶点无自环。匹配协方差从 $C$ 开始仅有 $O_n(h^2)$ 变化，代入这两个带 $h$ 的算子不改二阶系数。高斯双线性型为 $\tfrac12\operatorname{tr}(\operatorname{Cov}Z\,X\operatorname{Cov}Z\,Y)$，故给出 (3071) 的因子。

由于 (434) 和浴源 $b$ 的配对不含更高位置矩，真实二次压缩的**演化**在最高系数上为匹配谐演化生成元左乘质量算子的逆。置
$$
 \mathcal L_1=-J_1\mathcal L_0,\qquad
 \mathcal L_2=\mathcal L'_{dK}+(J_1^2-J_2)\mathcal L_0,\qquad
 \dot X_i=\sum_{j=0}^i\mathcal L_j X_{i-j},\quad 0\le i\le2 .
 \tag{3072}
$$
$X_0(0)=B=\operatorname{diag}(0,D_b/M)$，其余初值为零。令 $v_i=-\int_0^t(1-s/t)\operatorname{tr}(D_b(X_i)_{pp}(s))/(2M)\,ds$。阵 $\mathcal L_0$ 的符号是正向观测半群。在整个原热里，
$$
 V_t(h)-V_t^H=h v_1+h^2\{v_2+v_{4,\mathrm{return}}\}+O_{n,t}(h^3).
 \tag{3073}
$$
$v_{4,\mathrm{return}}$ 取 R135 (3048) 全部九项的带号三时间积分，除去其 $\epsilon^2$，保留原三角窗。$v_1$ 与 [R127 (2938)](ROUND127_SLOW_FACE_RESPONSE.md) 换算到 $h$ 的一阶源相同。推导先在真实 $A_h=\Pi_2 T_h\Pi_2$ 内作有限维 Duhamel，再用连续有限时双侧 Duhamel 对两端各含一只 $h$ 的四次发射取 $h=0$。余下时间积分有界：在固定板有限时，用一次 Duhamel 把中间谐多项式传播与真实传播相比，差为 $O_{n,t}(h)$，因受力插入作用于有界次数谐多项式且真实矩一致有界。居中投影与静态配对亦右侧光滑。本式不把有限板余项外推到 $h=\epsilon,\ t\sim\epsilon^{-2}$ 的板列。零宽直接用 (3061)，有界时长的变分不得在没有一致界时与无限时积分交换。

## 5. 对原耦合，在固定倍数的穿板记录中已能确定正的损失

令 $C=C_{\rm free}$，$s_{\ell}=C-G_\ell$。由 [R38 (443)](ROUND38_ZERO_WIDTH.md)，$s_{\ell}\ge C^2/(C+K_{3,11}/\ell)>0$。从 $u_e$ 扣去 (3070) 中两条横波数精确重复至正负号的全部四次输出，所得记为 $u_{\rm distinct}$（可先对全部有序槽合并取并集）。在真实耦合 $h=\epsilon$ 上，对每个固定 $R\ge1$ 有
$$
 \limsup_{n\to\infty}
 |W_{Rn}(u_{\rm distinct})-s_\ell|\le C_\ell' R^{-1/2},
 \qquad
 \limsup_{n\to\infty}|V^H_{Rn}-V_{Rn}-s_\ell|\le C_\ell' R^{-1}.
 \tag{3074}
$$
常数与 $R$ 无关。这里第一项是实际板的纯位置积分，第二项直接比较同浴 Hartree 与原净热。由 (2463) 有 $\limsup_n|V_{Rn}-G_\ell|\le C_\ell'/R$。对 Hartree 参考，取它自身的 (3054) 常权解 $x^H$，准确地有 $V^H_t=G_H+t^{-1}\langle\Theta x^H,(I-P_t^H)x^H\rangle_H$，$\|x^H\|\le C\sqrt n$。下段验证 $G_H\to C$，不使用非线性直流匹配。第一项再用 (3067)，其余端点差的平方根不超过 $C/\sqrt R$；对固定 $R$，(3070) 的删除费用随 $n$ 趋零，且未删除中央传播中的其它碰撞。因此足够大的**固定** $R$ 就有 $\liminf_n W_{Rn}(u_{\rm distinct})\ge s_\ell/2$。这里的穿板信号在整段物理参数上取得，并非有限板 Taylor 外推。它仍不能证明同一信号一直保持到先取的逐板直流。

为核对 Hartree 的无碰撞常数，在无限长同横截面圆柱取自洽体方差 $c_\infty$。有限板的 $|c_i-c_\infty|\le C e^{-a d_i}$，$d_i$ 为到端面距离。确实，对任意一致有界且下界为一的这些最近邻刚度，共轭指数位置权后变化为 $O(a)$，故逆矩阵元指数衰减。把常量体自洽势在自由端切键后，逆的对角差由预解恒等式在距端面 $d_i$ 处给指数尾。在加权最大范数 $\sup_i e^{a d_i}|v_i|$ 中，自洽映射两次输入之差由这两个逆夹 $3\epsilon\operatorname{Diag}v$ 控制，算子范数至多 $C\epsilon<1$；横向距离的指数求和统一有界。由此每个横模相对常体刚度（已加 $3\epsilon c_\infty$）的法向对角扰动，其绝对和至多 $C\epsilon$。

每个实横模的谐电导是同一常数倍的正频积分，透射率为 $4\omega^2|[(K_{H,k}-\omega^2-i\omega D_F)^{-1}]_{0n}|^2$。可将左浴白噪声驱动的动量解卷积核取 Fourier 变换并在右端求平方，反向相同，归一与 [R126 (2920)](ROUND126_BULK_HEAT_RETURN.md) 的单位摩擦谐板一致。限制到浴面，记上式的逆为 $R$，散射矩阵取 $I+2i\omega D_F^{1/2}R D_F^{1/2}$。直接乘其伴随，用 $R-R^*=2i\omega R^*D_FR$ 得等距，故透射率至多一。远离两个轴向带端固定角距，常量链二乘二转移矩阵的所有幂一致有界。将各层的对角扰动插入其有序乘积并求和，转移矩阵差至多 $C_a\epsilon e^{C_a\epsilon}$。非对角刚度为 $-1$，故端到端预解的分子模为一；分母是上述转移矩阵和两个有界端面条件的收缩。透射率界给分母模至少 $2\omega$，所以该带内两种透射率相差 $O_a(\epsilon)$。带端小频段用透射率至多一删除。固定距离的带外，刚度实部有统一谱距（体链与有限链实谱相差至多 $C\epsilon$ 于谱带外）；用同一小指数共轭和有定号的实部，端到端逆指数衰减。大 $\omega$ 可先用 $\|R\|\le C/\omega^2$ 给一致可积尾。最后随 $n$ 变化的常体钉扎与横模质量在紧区间，任一质量收敛子列均可用 R126 §1 的常系数通道极限，总电导由归一横模平均趋于 $C$。没有把 $n\epsilon$ 当小量。

## 6. 原轨道、独立截断和适用边界

* [有限板完整 Taylor 系数](../scripts/check_crossing_heat_expansion.py) 分别求二次质量、刚度和九项四次传播，二次 ODE 用 160、320 步，四次积分用 40、80 段后按二阶外推。[三键、横宽三](../scripts/round137_crossing_heat_expansion.json) 在 $t=3$ 得 $v_1=-0.00666209$，四次返回为 $-0.00085942$，但完整二阶系数为 **$+0.00161798$**。三层单柱的独立真实 Gibbs 四次 Galerkin 差商在 $h=.00075$ 为 $0.0118153$，公式为 $0.0118251$。外推是数值近似，不据此给原耦合定号。
* [独立真实 Gibbs 矩阵](../scripts/check_signed_interior.py) 在三层四次、三层六次和四层四次截断中，直接核对 (3064)、(3068) 的全量符号，包括零端两种交叉。[最大恒等式误差](../scripts/round137_signed_interior.json) 小于 $4\,10^{-15}$。[较长谐板](../scripts/check_harmonic_bulk_parity.py) 另按全部横模求和；[从八键到四十八键](../scripts/round137_harmonic_bulk_parity.json)，$\|x_e\|/\sqrt n$ 从 $0.2234$ 降至 $0.0912$，奇部约 $0.22$。后者是 Hartree 参考，未假定其真实高阶传播。
* [真实三维确定性体与双面热浴轨道](../scripts/check_interior_heat_paths.py) 用两个各 16384 独立原 Gibbs 初态的训练集估计 $\Sigma$，另用 2048 个独立初态测试；两步长共用 OU 创新。[五键横宽三](../scripts/round137_interior_heat_paths.json) 的细步长 $1/32$ 在 $t=n$ 测得 $V_t=0.1191\pm0.0037$，位置积分加端点的平方读数 $0.0241\pm0.0008$，与匹配电导相加减后的余项仍有 $0.0822\pm0.0038$；在 $t=2n$ 为 $0.0412\pm0.0027$。更换训练集使 $t=n$ 的平方读数改变 $0.0014$。误差条是条件于训练系数的一个轨道标准误；两个小板没有验证跨尺寸极限，有限尺寸误差仍明显。

**主线。** 上轮仍需支付整板动能与位置输入的交叉。本轮在从穿板时长直到逐板直流的全程对这些常权动能项及两种交叉给出趋零界。现在须证明 (3069) 中同一显式位置四次源的晚时方差变化趋零；穿板记录中的端点平方已保留。正宽的横波数重用收益不能解决逐板零宽的一般散射。固定 $\ell$ 的真实电导匹配与最终厚板 Fourier 极限均未闭合。未独立审完上游全链，未运行 Lean 或 CI。
