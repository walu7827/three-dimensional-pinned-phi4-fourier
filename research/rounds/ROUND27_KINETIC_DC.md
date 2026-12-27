# 第二十七轮　预定三维碰撞算子的谱隙、输运直流与厚板首项

目标是给出 (237) 右侧输运端的零宽度值，并证明用户指定的 $K_{3,11}$ 就是同一端面问题的厚板系数。

本轮同时处理 S2 的输运零宽度和直接用到的 S3。真实微观端仍须在每块板先取 DC。

从正则共振面证明交叉算子紧性和核的精确维数。对端面问题用法向奇偶分解，保留实际反射率的变分费用。

调用第一轮预定形式和 (11)、(35)、第六轮 (53) 后的撤宽、(208)、(233)–(235)。下文推导体算子和边界，不从微观直流反定碰撞率。

只需厚板首阶系数，不主张接触电阻的精确二阶展开。单位参数与归一 Haar 不变。

代回 (262) 给输运侧有限正系数和明确双边界，(263) 指出仍需跨越的微观接合。

## 1. 交叉算子紧，对角损失严格正

令 $\Omega(k)^2=7-2\sum_{j=1}^3\cos k_j$，$v=\partial_{k_1}\Omega$，$V(k)=\nabla\Omega(k)$。写 $A=A_3$，$dk$ 为归一 Haar。按第一轮的定义，$s=(+,+,-,-)$，$k_3=k_0+k_1-k_2$（此处下标为腿号），$\Phi=\sum s_i\Omega_i$，
$$
 \langle h,Ah\rangle
 =\frac{9\pi}{16}\int\delta_{\rm reg}(\Phi)
 \frac{|\sum_i s_i\Omega_i h(k_i)|^2}{\prod_i\Omega_i^2}\,dk_0dk_1dk_2 .
 \tag{251}
$$
这是有界非负形式。由 (208) 四个平方项之和是乘法 $2\lambda$，$\lambda$ 连续且 $\min\lambda>0$。

对任意一个两腿交叉项，先用 $\delta_u(a)=u/(\pi(u^2+a^2))$，用时间 Fourier 表示，其权为 $e^{-u|t|}/(2\pi)$。固定 $t$ 后，两条被测腿上各剩一个有界乘子（相位和 $\Omega^{-1}$）。另外两腿积分给两份
$f_\pm(k)=e^{\pm it\Omega(k)}/\Omega(k)^2$
的卷积，允许单独反演波数。卷积的自变量是两个被测波数的带号和，故整块在 $L^2$ 上等价于左右乘有界乘子及反演后的卷积算子。其 Fourier 系数是两个单腿 Fourier 系数之积。因 (35)，每个 $t$ 下该块紧，算子范数至多 $C(1+|t|)^{-7/3}$。紧性也可直接由固定时间的光滑核看出。算子随 $t$ 范数连续，所以时间积分和 $u\downarrow0$ 的范数极限均紧。

这个范数极限确实给 (251) 的交叉项。对连续测试，第六轮 (53) 后的正测度撤宽已排除临界质量，适用于这里每个有界连续被积函数。再用单腿边际有界及稠密性延伸。遂得
$$
                    A=2\lambda I+\mathcal K,\qquad \mathcal K\ \text{紧自伴}. \tag{252}
$$
此处没有逐点假定两腿共振核有界。

## 2. 零方向只有两个

若 $Ah=0$，置 $f=\Omega h$。则 $f_0+f_1=f_2+f_3$ 在正则面几乎处处成立。先证 $f$ 有全局光滑代表。

对每个预定 $k_0$，可取 $k_1$ 在零附近使 $\nabla^2\Omega(k_1)$ 可逆且 $V_1\ne V_0$，因为零点 Hessian 可逆。从 $k_2=k_0,k_3=k_1$ 出发，固定头两腿，在 $k_2$ 上的共振梯度为 $V_3-V_2\ne0$。沿局部二维共振面作任意足够小的非零移动，使 $k_3\ne k_1$。由速度在 $k_1$ 附近局部可逆，移动后 $V_3\ne V_1$，且二者仍不同于 $V_2$。因此尾三腿速度两两不同。

在此点附近取非负光滑小截断，中心取正。正则面上的截断测度投到 $(k_0,k_i)$（任意 $i=1,2,3$）都有光滑密度。固定该对后，余两腿借动量条件只留一个自由波数，能量梯度正是两速度差带符号，故可在整个小支集上用隐函数和光滑积分。投到 $k_0$ 的密度在目标点附近严格正。将 $f_0=f_2+f_3-f_1$ 乘截断测度后投到 $k_0$，右边由光滑核作用于 $L^2$ 函数得到光滑函数，除以正密度即得局部代表。各代表在交叠处一致。单腿边际绝对连续，故换代表后等式仍成立，再由连续性延至整个正则面。

现在在任意平凡交换点 $(k,p,k,p)$ 且 $V(k)\ne V(p)$ 处，固定头两腿沿共振面微分，得到
$$
 \nabla f(k)-\nabla f(p)\quad\text{平行于}\quad V(k)-V(p).
$$
选三个速度不共线的基点。沿三条边的比例常数由三角形相加及两边线性无关而相同，记为 $c$。对其他任一点，总可选其中两基点与其速度组成非退化三角形，含速度刚好重合某基点的情况。于是 $\nabla f=cV+b_0$，$b_0$ 是常向量。周期性给 $b_0=0$。复测试分实虚部即可。反向代入 (251) 立即验证，故
$$
 \ker A=\operatorname{span}\{1,\Omega^{-1}\},\qquad
 A\ge c_A(I-\Pi),\quad c_A>0 , \tag{253}
$$
$\Pi$ 是该核的正交投影。为证后一式，若核正交补有单位列二次型趋零，则 $Ah_m\to0$，由 (252) 和 $2\lambda$ 的有界逆有强收敛子列，矛盾。

法向反演 $\vartheta$ 与 $A$ 对易，记偶、奇限制为 $A_+,A_-$。核全偶，$v$ 奇且非零，所以预定法向逆矩
$$
                K_{3,11}=\langle v,A_-^{-1}v\rangle\in(0,\infty). \tag{254}
$$

## 3. 反射边界的变分式

设 $x\in(0,\ell)$，端点 $b=L,R$，外法向号 $n_L=-1,n_R=1$，温差系数 $t_b=-n_b/2$。用第一轮反射率 $R(k)$，定义
$$
 w(k)=|v|\frac{1-R}{1+R},\qquad
 \frac{w}{v^2}=\frac{2\Omega^2}{(1-\cos k_1)^2+\Omega^2+\sin^2 k_1}.
 \tag{255}
$$
这里 $k_1$ 是法向分量。右端给出两个正常数间的连续延伸，精确计入掠射费用。

取实函数。空间 $\mathcal X$ 为法向偶的 $E\in L^2(dx\,dk)$ 且 $v\partial_x E\in L^2$，用这两项的图范数。对几乎每个非掠射 $k$ 可取两端迹。由一维估计
$|E_b|^2\le\ell^{-1}\int |E|^2dx+2\int|E||\partial_x E|dx$
知迹到 $L^2(|v|dk)$ 连续。奇函数也有相同迹结论。令 $B_\alpha=(A_-+\alpha)^{-1}$，$\alpha\ge0$，考虑
$$
 \mathcal D_\alpha(E)=
 \int_0^\ell\!\left(
 \langle E,(A_++\alpha)E\rangle+
 \langle v\partial_x E,B_\alpha v\partial_x E\rangle
 \right)dx+\sum_b\int w(E_b-t_b)^2\,dk . \tag{256}
$$
每个固定 $\ell$ 上，其齐次二次部分在 $0\le\alpha\le1$ 一致控制图范数。确实 (253) 控制 $(I-\Pi)E$，逆算子下界控制 $v\partial_x E$。由 (255) 和任一端迹再控制整个 $vE$。在二维核上乘 $v$ 单射，有下界，所以
$\|\Pi E\|\le C(\|vE\|+\|(I-\Pi)E\|)$。
同理每个固定正 $\alpha$ 都有强制性。故有唯一极小元 $E_\alpha$，且因 $B_\alpha\to B_0$ 为范数收敛，变分方程相减给 $E_\alpha\to E_0$ 于 $\mathcal X$。

置 $O_\alpha=-B_\alpha v\partial_x E_\alpha$，$H_\alpha=E_\alpha+O_\alpha$。用紧支位置变分给
$v\partial_x O_\alpha=-(A_++\alpha)E_\alpha$，故 $O_\alpha$ 也有上述端迹。再分部，任意偶端值测试给
$n_b v O_{\alpha,b}=w(E_{\alpha,b}-t_b)$。
这恰好给反射条件，因为在出射速度上 $H_{\rm out}=E+O_{\rm out}$，反射后的入射为 $E-O_{\rm out}$。于是
$$
 (\alpha+v\partial_x+A)H_\alpha=0,\qquad
 H_{\rm in}=R H_{\rm out}+(1-R)t_b . \tag{257}
$$
反过来，同图空间中的解必给相同极小元及奇部。将 $E_\alpha$ 本身代入一阶变分，得到
$$
 \min\mathcal D_\alpha
 =\sum_b t_b\int w(t_b-E_{\alpha,b})\,dk
 =\sum_b t_b\int_{\rm out}|v|(1-R)(t_b-H_{\alpha,b})\,dk
 =:J(H_\alpha). \tag{258}
$$
第二步用 $t_b-H_{\rm out}=2(t_b-E_b)/(1+R)$，从半边速度恢复整环面。两处因子二因此抵消。

## 4. 接回 (235) 的同一个输运读数

证明
$$
 G_\ell^{\rm kin}(\alpha)=\min\mathcal D_\alpha\quad(\alpha>0),\qquad
 G_\ell^{\rm kin}(0+)=\min\mathcal D_0. \tag{259}
$$
为免在小宽度使用未经验证的时间端迹积分，先取 $\alpha>\|A\|$。第一轮 $h_0$ 由反射射线给出，$|h_0|\le1/2$。令 $H^f=\alpha\int_0^\infty e^{-\alpha t}h_0(t)\,dt$，它解 (257) 去掉 $A$ 后的问题。沿射线分段积分即得，边界同样成立，$v\partial_x H^f=-\alpha H^f$。所以无碰撞正宽度读数是 $J(H^f)$，这里用
$\int y e^{-y}\bar J_0(y/\alpha)\,dy=\alpha\int e^{-\alpha t}J_0(t)\,dt$。

齐次反射的自由传播为 $U_0(t)$，沿特征线等距移动并在撞壁处乘模不超过一的系数，因此 $L^2$ 收缩。设
$R_\alpha^f=\int_0^\infty e^{-\alpha t}U_0(t)\,dt$。
它解齐次端值的 $(\alpha+v\partial_x)Y=f$。可先对光滑源沿特征积分，再用 $\|R_\alpha^f\|\le1/\alpha$、方程与迹界延伸。由 (118) 前的 Duhamel 式，
$h_1=h_0-U_0*(Ah_1)$，
故时间增长至多为常数乘 $e^{\|A\|t}$，且其归一 Laplace 变换 $H^c$ 满足 $H^c=H^f-R_\alpha^f A H^c$。由 (257) 的唯一性，$H^c=H_\alpha$。

把第一轮 (11) 对 $y$ 按 (235) 积分，时间卷积化为两个归一 Laplace 变换，得
$$
 J(H^f)-G_\ell^{\rm kin}(\alpha)
           =-\langle\vartheta H^f,A H_\alpha\rangle_{x,k}.
$$
用 $Y=H_\alpha-H^f$ 的齐次边界和 $(\alpha+v\partial_x)Y=-AH_\alpha$，左乘 $\vartheta H^f$ 分部。体内项因 $(\alpha-v\partial_x)\vartheta H^f=0$ 消失。端面每对速度合并后的系数为
$H^f_{\rm in}-R H^f_{\rm out}=(1-R)t_b$。
所以同一个右端等于 $\sum_b t_b\int_{\rm out}|v|(1-R)Y_b\,dk=J(H^f)-J(H_\alpha)$。这就验证了符号与读数。

两边均在整个正实轴实解析。对 (235) 改写为
$\alpha^2\int_0^\infty t e^{-\alpha t}\bar J_1(t)\,dt$，
由 (233) 后的有界性可局部逐阶微分或复延拓。对 (256)，$B_\alpha$ 局部范数解析，齐次形式对应的 $\mathcal X\to\mathcal X^*$ 算子局部可逆，逆由 Neumann 展开解析，故极小值实解析。于是等式延至所有 $\alpha>0$。再由第 3 节的强收敛得 (259)。

这里也可回到无指数加权的长记录。由 (233) 将第 25 轮的平稳增量模传给 $\bar J_1$，
$$
 |\sqrt{t\bar J_1(t)}-\sqrt{s\bar J_1(s)}|\le\sqrt{|t-s|/2}.
$$
故第 25 轮 (236) 的子列和 Laplace 唯一性证明原样适用，得到
$$
              \lim_{t\to\infty}\bar J_1(t)=G_\ell^{\rm kin}(0+).
 \tag{260}
$$
此处取长时的是输运解。微观板先取长时仍要用 (237)。

## 5. 厚板极限，包括两面费用

写 $K=K_{3,11}$，$\psi=A_-^{-1}v$，
$B_*=\int (v\psi)^2/w\,dk<\infty$，由 (255) 及 $\psi\in L^2$ 即得。将 $E=1/2-x/\ell$ 代入 (256) 的零宽度形式。它在碰撞核内，端面费用为零，导数项为 $K/\ell$。

反向对任意 $E\in\mathcal X$，用 $t_L-t_R=1$ 得
$$
 K=\int v\psi(t_L-E_L)\,dk
    -\int_0^\ell\langle\psi,v\partial_x E\rangle dx
    +\int v\psi(E_R-t_R)\,dk .
$$
三项可分别与 (256) 的左端面、导数和右端面部分对偶。导数部分的对偶平方代价为 $\ell\langle\psi,A_-\psi\rangle=\ell K$。在三者直和内用 Cauchy–Schwarz，$K^2\le(2B_*+\ell K)\mathcal D_0(E)$。因此
$$
 \frac{K^2}{\ell K+2B_*}\le G_\ell^{\rm kin}(0+)\le\frac K\ell,
 \qquad
 0\le \frac1{G_\ell^{\rm kin}(0+)}-\frac{\ell}{K}
                 \le \frac{2B_*}{K^2}.
 \tag{261}
$$
特别是
$$
 \boxed{\displaystyle\lim_{\ell\to\infty}\ell G_\ell^{\rm kin}(0+)
     =\langle v,A_-^{-1}v\rangle\in(0,\infty).} \tag{262}
$$
这个电阻界直接支付两端和掠射对首阶的费用。未假定单一碰撞不变量、端面温度等于任意内点温度或已经构造半空间剖面。若另求精确常数偏移，仍需更细的边界信息。

## 6. 原次序的未付差额

把 (243)、(250)、(235)、(259) 代回。记本段 $u_n=\int P_t\sigma\,dt$ 为实际有限板的积分，$u_{n,z}=\int e^{-zt}P_t\sigma\,dt$，均从零到无穷，面积为 $D=M^2$。对每个固定 $\ell$ 和任一允许尺寸序列，
$$
 \limsup_n |G_n^{\rm prep}-G_\ell^{\rm kin}(0+)|
 =
 \lim_{\alpha\downarrow0}\limsup_n
 \frac{\alpha\epsilon^2}{D}
        |\langle\Theta u_n,u_{n,\alpha\epsilon^2}\rangle_\mu| . \tag{263}
$$
这是因为对固定 $\alpha$，两种绝对差的尺寸上极限之差至多
$|G_\ell^{\rm kin}(\alpha)-G_\ell^{\rm kin}(0+)|$。因此右边外极限存在，但尚未证明为零。

**正确性范围。** (254)、(259)–(262) 完成预定输运算子、实际反射率和厚板首阶系数的纸面推导。它们依靠三维自由色散及正则面撤宽。不会由紧性或输运谱隙推出微观生成元有一致谱隙。

**对主线的作用。** 原目标还须消去 (263) 的真实低频差，并将每块板的准备读数接合到真实两浴 NESS 的温差导数。完成这两项后即可按原次序使用 (262)。当前仍不宣称微观 Fourier 定律。
