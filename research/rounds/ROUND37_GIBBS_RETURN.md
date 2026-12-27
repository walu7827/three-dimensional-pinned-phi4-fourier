# 第三十七轮　消去真实二次槽，保留完整四次返回

目标是 (405) 的实际直流差。全程沿 $M\asymp n,\ \epsilon^2 n\to\ell\in(0,\infty)$，每块板先取 DC。

本轮关口是 (398) 在辅助柱上为四次 Wick 式，但可能对真实二次空间有投影。即便静态投影很小，(406) 中的微观逆也可能放大它。

动作是用真实位置协方差解一个反对称矩阵方程。修正同时改变二次和四次系数，另用原稳态方程支付整个改动。

使用 (58)、(173)、(386)–(389)、(398)–(406)。最小谱间距随板厚缩小，下面证明所需的端面振幅估计。

修正不用微观逆。它只能消去初始测试中低于四次的槽，演化后再次降到二次的项仍在。

代回见第 6–9 节。电导相对无碰撞值的损失现在由一个真实四次输入的自相关给出。仍须控制这个非负谱测度在零频的跨板极限。

## 1. 实际需要解的静态方程

写 $N=n+1,\ D=M^2$，$F=Kq+\epsilon q^{\circ3}$。将 (400) 的核延伸到两端得到 $S$，法向严格下三角在所有层间填相应的 $\beta_m^{[n]}$ 横向卷积，其余按反对称补齐。记 $c$ 为 (398) 的柱方差，
$$
 \Sigma=\mu[qq^T],\quad H=\Sigma^{-1},\quad
 C=\mu[(q^{\circ3}-3c q)q^T]H
   =(H-K)/\epsilon-3cI .
 \tag{407}
$$
最后一步由 $\mu[Fq^T]=I$，特别地 $C$ 对称。本轮 $H$ 是静态矩阵，$M$ 在开头表示横向边长，第 6 节起另用于二次式矩阵。$\delta_q$ 为全位置梯度在真实 Gibbs 下的伴随。由 $S$ 对角为零，
$$
 \mathcal B_n^{\rm ext}=F^TS(q^{\circ3}-3c q)
           =\delta_q\big(S(q^{\circ3}-3c q)\big).
$$
原 $\mathcal B_n$ 中两面行列为零。延伸产生的项都是 $\delta_q$ 作用在端面附近的线性和三次多项式上。由 (390) 后同一括号估计，新增项与 (386) 任一响应配对再乘 $\epsilon/(2D)$，费用至多 $\epsilon H_{M_n'+3}=o(1)$。这里用 (369) 的增长常数及 (400) 的实际截断。均方根除 $\sqrt{nD}$ 也至多 $H_{M_n'+3}/\sqrt n$，用镜像奇性居中再对梯度估计即可。延伸的用途是第 7 节的精确面散度。

寻找反对称 $J$ 使
$$
 [H,J]=H S C-C S H=:B,\qquad
 \mathcal Y_n=\mathcal B_n^{\rm ext}-\delta_q(Jq)=\mathcal B_n^{\rm ext}-F^T Jq .
 \tag{408}
$$
这里 $B$ 是矩阵，记录时长倍数以下写 $b>0$。将方程左右乘 $\Sigma$，得到
$(SC-J)\Sigma+\Sigma(SC-J)^T=0$。以任意 $q_iq_j$ 测试散度，此式正好给 $\mu[q_iq_j\mathcal Y_n]=0$。常数配对为零，动量独立，整体取负偶，故 $\mathcal Y_n$ 严格落在真实总次数至多四中正交于低次的空间。按 (173) 的记号可写为 $O_4$ 的一个输入。

若没有 $J$ 的定量界，这一计算不能用于 (405)。下文证明，对充分大的板可以取横向平移和反射不变、法向镜像奇的 $J$，满足
$$
 \|J\|_{\rm HS}\le C_1\sqrt{DN/\epsilon},\qquad
 \|\Gamma J\|_{\rm HS}\le C_1\sqrt D\,\log(2N)/\sqrt\epsilon .
 \tag{409}
$$
$\Gamma$ 只取两面行。以下矩阵谱计算逐横模进行，常数一致。不同横模间即使重根也不需要作除法。

## 2. 协方差逆的体符号及端部正修正

固定横模，$K=aI+P$，$P$ 是非对角 $-1$、两端对角 $-1$、其余对角零的自由路径阵，$3\le a\le11$。为简洁，称矩阵有端部界，若其元素绝对值不超过
$$
 C_1\{e^{-s(i+j)}+e^{-s(2n-i-j)}\},\qquad 0\le i,j\le n ,
 \tag{410}
$$
其中 $s>0$ 与尺寸及横模无关，复合估计可降低 $s$。有端部界的矩阵左右乘指数带状矩阵仍有端部界。指数带状指 $C_1 e^{-s|i-j|}$ 界。由几何级数直接验证。

本节证明存在实解析函数 $f$，在 $[-2,2]$ 的一致复邻域有界，满足
$$
 \begin{aligned}
 H&=h(P)+\epsilon V,\qquad h(x)=a+x+\epsilon f(x),\\
 V&=V^{(0)}+O_{\rm end}(\epsilon),\\
 V^{(0)}_{ij}
 &=3{\bf1}_{i=j}\left((K_{\rm slab}^{-1})_{ii}^{\rm site}
                         -(K_\infty^{-1})_{00}^{\rm site}\right).
 \end{aligned} \tag{411}
$$
最后一行取未加四次势的**物理单点**方差，$K_\infty$ 是同一横向周期、法向无限的谐柱。$O_{\rm end}$ 按 (410) 计。$V^{(0)}$ 有端部界，非负，左端首项有尺寸一致的正下界。注意 $f$ 含体自能的全部静态修正，不用一阶式替代体符号。

**静态核的局部性。** 以下给出 (411) 的细节，以保证端部误差没有乘上接近零的谱间距的倒数。考虑位置协方差 $\Sigma$ 和 $N_3=\mu[q^{\circ3}q^T]$。两者及它们对四次系数的一阶导数有指数带状界，取物理距离。由 (58) 在原势上同样的证明，导数为在两点累积量中插入 $-\sum_z q_z^4/4$。对插入点求和保留固定部分直径指数。所有常数在 $0\le\epsilon\le1$ 一致。

与柱比较时，同样的核以及一阶导数之差，除指数带状界外，还多一个距端面的指数。证明可先在很长的柱上切断紧邻目标板两端外侧的两组键，连续将这些键的强度从一降至零。每次变化插入一个局部键平方的累积量，混合导数还多一个上述四次插入。正钉扎保持，单点矩由最大矩分部控制，(58) 的同步比较仍由带杀死的正热核控制。具体地各跳率在零与一之间，度有界，故对物理距离的小指数权，热核行和至多 $e^{(-1+C s)t}$，积分后给出一致指数。对插入点和所有切键求和，保留一部分直径支付原两点距离、另一部分支付第一点到最近切键的距离，其余用球体积多项式增长。于是可取界
$C_1\exp[-s(\operatorname{dist}(i,j)+\min(i,n-i))]$
（式中端距使用第一点的层号）。向外继续加长的柱由同一切键估计是 Cauchy 的，给出无限柱核，沿法向平移及镜像不变。对横向求 Fourier 和不损失尺寸因子，只须略降指数。在层矩阵上所得差满足 (410)，因为最近端到两点的距离和至多两倍第一点端距加点间距离。

**取逆和反射。** 在带小指数权的绝对行列和范数中 $\Sigma-K^{-1}=O(\epsilon)$，故小 $\epsilon$ 时由围绕 $K^{-1}$ 的 Neumann 级数，$\Sigma^{-1}$ 及其一阶导数也指数带状。柱上同理。有限板逆与柱逆的限制之差及其导数仍有端部界。将柱逆限制乘有限板协方差，与单位阵相比，多出的项只有刚证明的端部差与越过两端再返回的卷积，左乘有限板逆即可。对 $N_3 H$ 的乘积同理。因此 $N_3 H$ 与柱上对应乘子的限制之差以及一阶导数都满足 (410)。

柱上的 $N_3 H$ 在法向是偶卷积，其乘子写作 $f(-2\cos\theta)$。指数衰减给出一致解析邻域，例如用 Chebyshev 级数。把它限制到板上与 $f(P)$ 的差及其一阶导数也满足 (410)。事实上 $P$ 是在端点外半格偶延拓再以 $2N$ 为周期所得，两个反射像和远周期像均由卷积系数的指数尾控制。由 (407)，$H=K+\epsilon N_3H$。在零四次系数处，高斯配对给 $N_3 H=3\operatorname{diag}(\mu q_i^2)$，柱符号为常数。由上述一阶导数的端部界即得 (411)。

最后，$K^{-1}$ 的自由延拓有同一反射公式。谐柱逆各横模的法向核非负（对 $aI$ 作 Neumann 展开），左端第一点多出的距离一镜像至少 $1/a^2$。再平均横模就给 $V^{(0)}_{00}\ge3/121$。这一步的正号将排除低端的表面局域本征向量。

**(408) 右端的局部性。** 矩阵 $H,C,S$ 都是指数带状，且各自与某个法向卷积限制只差端部界。对 $S$，这由 (400) 的截断邻接路展开给出，距离 $l$ 至少走 $l-1$ 步，尾至多 $C(8/9)^l$。这三个柱卷积互相对易，故 $B$ 满足 (410)。它对称并关于交换两端为奇。

## 3. 小间距处的端点振幅

给出谱估计的证明。下面 $\epsilon\to0,\ N\epsilon\to\infty$，均为原尺度的性质。谱可按 $j=0,\ldots,N-1$ 标号为 $\lambda_j=h(-2\cos\theta_j)$，其中
$$
 \begin{gathered}
 0<\theta_j<\pi,\qquad
 \theta_j\asymp(j+1)/N,\qquad
 \pi-\theta_j\asymp(N-j)/N,\qquad
 |\theta_j-\theta_l|\asymp |j-l|/N,\\
 |\psi_j(i)|\le\frac{C_1}{\sqrt N}(1+\min(i,n-i))\,d_j,\qquad
 d_j=\min(1,\theta_j/\epsilon,\pi-\theta_j)
 \tag{412}
 \end{gathered}
$$
对实单位本征向量 $\psi_j$ 成立。以下不使用未经证明的谱隙。

**化为二阶差分。** 对 $x=-2\cos\theta$，令
$G_x(z)=(h(z)-h(x))/(z-x)$，在重合处取导数。它在一致复邻域为 $1+O(\epsilon)$。$G_x(P)^{-1}-I$ 连同一阶 $\theta$ 导数有 $O(\epsilon)$ 指数带状界。这由一致解析性、Chebyshev 多项式的传播半径和指数级数尾得到。故本征方程等价于
$$
 (P-x)y=-\epsilon W_\theta y,\qquad
 W_\theta=G_x(P)^{-1}V=V^{(0)}+O_{\rm end}(\epsilon).
 \tag{413}
$$
余项一阶 $\theta$ 导数也有同样界。$W_\theta$ 镜像对称。将其精确分为 $W^L,W^R$，按 (410) 的两个权占比逐元分摊，使右部是左部的镜像。这样左部有 $C_1 e^{-s(i+j)}$ 界，且零阶左部非负、第一对角元有一致正下界。

定义 $s_m(\theta)=\sin(m\theta)/\sin\theta$，包含两端的连续值。对 $-1\le i\le N$ 置
$$
 (D_\theta y)_i=
 \sum_{k>i}s_{k-i}(\theta)(W^L y)_k+
 \sum_{k<i}s_{i-k}(\theta)(W^R y)_k ,
 \tag{414}
$$
两和只用 $0\le k<N$。因 $|s_m|\le m,\ |\partial_\theta s_m|\le C m^2$，此矩阵和一阶导数在最大值范数下有一致界。两和分别把左、右的强迫向本侧延拓，指数权压住了距离因子。对
$u_i=\cos((i+1/2)\theta)$ 或 $\sin((i+1/2)\theta)$，
在板内解 $y=u+\epsilon D_\theta y$，由 Neumann 级数唯一可解，再用同式给两个外点赋值。按正弦递推，
$y_{i+1}-2\cos\theta\,y_i+y_{i-1}=\epsilon(W_\theta y)_i$。
故只须使两个外点取各自相邻端点值。

**端点方程及完整计数。** 以上述两种输入依次记
$b_c,b_s=(D_\theta y)_{-1}-(D_\theta y)_0$ 的相应值。两者及一阶导数一致有界。为核对导数，把板内最大值范数改成 $\max_i|y_i|/(1+i)$，左端两行用普通绝对值。(414) 和其导数仍有界，因为 $(1+j)/(1+i)\le1+|i-j|$ 被两端权吸收。正弦余弦输入的一阶导数在这个范数有界，再对 Neumann 级数求导即可。这避免了从另一端误付 $N$。

有 $b_s(0)=0,\ b_c(\pi)=0$，且
$b_c(0)=\sum_{k,j} W^L_{kj}(0)+O(\epsilon)\ge c_0>0$。
最后一式由于在零频两条左端行的正弦核之差恒为一，余弦解一致为 $1+O(\epsilon)$，再用 (411)。因此在 $0<\theta<\pi$ 上定义
$$
 \phi(\theta)=\arctan
 \frac{\epsilon b_c(\theta)}
      {2\sin(\theta/2)-\epsilon b_s(\theta)} ,
 \qquad -\pi/2<\phi<\pi/2 .
 \tag{415}
$$
分母可比 $\theta$，$\phi(0+)=\pi/2,\ \phi(\pi-)=0$。在低端固定小邻域，$b_c$ 有正下界，故 $|\phi'|\le C_1/\epsilon$。其余区间导数为 $O(\epsilon)$，高端 $|\phi|\le C_1\epsilon(\pi-\theta)$。

用输入 $u_i=\cos((i+1/2)\theta-\phi)$，则 $y_{-1}=y_0$，因为未修正余弦的端差为零、正弦的为 $-2\sin(\theta/2)$。若
$$
                  N\theta-2\phi(\theta)=j\pi ,
 \tag{416}
$$
输入关于镜像有符号 $(-1)^j$，(414) 保持镜像，因此也满足右端条件。左端函数严格递增，导数可比 $N$，两端极限为 $-\pi,N\pi$。这恰给 $N$ 个不同的频率及 (412) 第一行。$h'\ge1/2$，所以本征值不同。输入平方和为
$N/2+\sin(2\phi)/(2\sin\theta)$，余项在低端为 $O(1/\epsilon)$，高端为 $O(\epsilon)$。板内 $\|y-u\|_\infty\le C_1\epsilon$，故 $\|y\|_2\asymp\sqrt N$。这些非零解已用完全部维数。

由 (415)，低端 $|\cos\phi|\le C_1\min(1,\theta/\epsilon)$。高端用半整数余弦在 $\pi$ 为零及 $\phi$ 的高端界。两者配合镜像给
$|u_i|\le C_1(1+\min(i,n-i))d_j$。
带这个层权的最大值范数同样使 (414) 有界，由 Neumann 级数传给 $y$，再归一化即证 (412)。

## 4. 解修正方程并量化端面行

由奇镜像，$B$ 在每个 $\psi_j$ 的对角元严格为零。由 (410)、(412)，在此基中
$$
 |B_{jl}|\le C_1 d_j d_l/N,\qquad
 |\lambda_j-\lambda_l|\ge
 c_1 |j-l|(\sin\theta_j+\sin\theta_l)/N .
$$
第二式由余弦差与 $h'$ 下界。对角取零，非对角取
$J_{jl}=B_{jl}/(\lambda_j-\lambda_l)$。得到要求的反对称和镜像奇性，且
$$
 |J_{jl}|\le\frac{C_1}{|j-l|(\epsilon+\sin\theta_l)} .
 \tag{417}
$$
这里用 $d_l\le C_1\min(1,\sin\theta_l/\epsilon)$，尤其在低端必须保留 (415) 的振幅收益。每列平方求和再用
$\sum_l(\epsilon+\sin\theta_l)^{-2}\le C_1 N/\epsilon$
得到单横模 Hilbert–Schmidt 范数平方至多 $C_1N/\epsilon$。第零层在谱基中每个系数至多 $C_1/\sqrt N$，(417) 对 $j$ 求绝对和，故该层行的平方和至多 $C_1\log^2(2N)/\epsilon$。右端相同。累加全部横模证明 (409)。整个构造对逐横向反射不变，回物理坐标仍是实矩阵。

## 5. 真实返回中修正的费用

由 (386)–(388)，写 $Y=\mu[U F q^T]=P-\Gamma Z-B_e$。$P$ 对称，故与 $J$ 的配对为零。其余两项给
$$
 \begin{aligned}
 |\langle U,F^T Jq\rangle|
 &\le \|\nabla_F U\|\ \|\,\Gamma Jq\,\|_{L^2(\mu)}
           +\|e\|\ \|p^T Jq\|_{L^2(\mu)},\\
 \sup_{U}
     \frac{\epsilon}{2D}|\langle U,\mathcal B_n^{\rm ext}-\mathcal Y_n\rangle|
 &\le C_1\sqrt\epsilon\,\log(2N)=o(1).
 \end{aligned} \tag{418}
$$
第一项对面动量分部，第二项直接用 $B_e$。位置协方差至多单位阵，动量独立标准，因此两个随机范数分别由 (409) 的面行和全矩阵范数控制。特别地没有在这里乘 $\|U_n\|$。式 (418) 中的上确界指一个直流值及所有所列记录。

还需说明新测试本身的大小和所保留的四次部分。由 (408) 与 (410)，
$\|[K,J]\|_{\rm HS}\le C_1\sqrt D+C_1\epsilon\|J\|_{\rm HS}$，因 $C$ 一致有界。故
$$
 \frac{\|\mathcal B_n^{\rm ext}-\mathcal Y_n\|}{\sqrt{nD}}
 \le C_1(N^{-1/2}+\sqrt\epsilon),\qquad
 \frac{\|\mathcal Y_n\|}{\sqrt{nD}}\le C_1 .
 \tag{419}
$$
事实上 $F^TJq=q^T[K,J]q/2+\epsilon(q^{\circ3})^TJq$。两项分别因镜像为奇而中心化。第一项由强凸方差界和协方差界支付。第二个多项式的梯度由 $\operatorname{diag}(q^2)Jq$ 和 $J^T q^{\circ3}$ 控制。$q^{\circ3}$ 的协方差一致有界，见第 35 轮。对每个单位行 $v$，$\mu|v\cdot q|^4\le C_1$，对 $(v\cdot q)^2$ 使用同一方差界即可。结合单点八阶矩与 Cauchy，梯度平方积分至多 $C_1\|J\|_{\rm HS}^2$。最后用 (400) 的范数界和第 1 节的延伸估计。

(419) 单独不足以支付 (406)。而且 $\mathcal Y_n$ 一般不同于把 $\mathcal B_n^{\rm ext}$ 直接投到真实四次槽。若 $\Pi_{\le2}$ 是真实至多二次投影，则
$\Pi_{\le2}\mathcal B_n^{\rm ext}=\Pi_{\le2}(F^TJq)$ 精确成立，(418) 一起支付的是这个投影和 $F^TJq$ 的四次部分。后者不能再无条件略去。

## 6. 代回全板差，只剩真实四次输入

沿用 $C_{\rm free}$ 和 (404) 的预定碰撞读数。令
$y_n=\mathcal Y_n/\sqrt{nD}$。由 (401)、(403)、(405)、(418)，
$$
 \begin{aligned}
 G_n^{\rm prep}
 &=C_{\rm free}+\frac{\epsilon}{2D}\langle U_n,\mathcal Y_n\rangle+o(1),\\
 \lim_{b\to\infty}\limsup_n
 \left|\frac{\epsilon}{2D}\langle U_{n,b},\mathcal Y_n\rangle
              -(G_\ell^{\rm kin}(0+)-C_{\rm free})\right|&=0,\\
  \limsup_n|G_n^{\rm prep}-G_\ell^{\rm kin}(0+)|
 &=\lim_{b\to\infty}\limsup_n
      \frac{\epsilon n}{2}|\langle\Theta(u_0-v_b),y_n\rangle| .
 \end{aligned} \tag{420}
$$
这里 $u_0,v_b$ 用 (329)、(366) 的归一化。该式中只有真实四次正交投影的响应能进入内积。面源 $\sigma$ 本身恰在二次槽，故剩下的是从二次进入四次以后的传播，包括以后所有上升和下降。

给出这一四次输入与实际生成元的精确关系。令
$$
 M=S(K+3\epsilon c I)+\epsilon J,\qquad
 g=p^T M q,\qquad \Pi_4\ \text{为真实第四正交阶投影}.
$$
由反对称性 $F^T S F=0$，故 $\epsilon\mathcal Y_n=-F^T M q$。应用实际生成元，
$$
 \boxed{\quad L g=\epsilon\mathcal Y_n+p^T M p-p^T\Gamma M q,
       \qquad \Pi_4 Lg=\epsilon\mathcal Y_n .\quad} \tag{421}
$$
$g$ 是真实二次槽，且 $\|g\|\le C_1\sqrt{nD}$，由 (409) 和 $S$ 的行和界。$M+M^T=[S,K]$，其中端部项不能漏掉。式 (421) 把 (420) 的输入精确绑到实际升阶顶点；用整个 $Lg$ 代入仍会重新引入二次读数。任何截断传播都须另证对 (420) 的误差。

## 7. 原电导损失等于四次自相关的零频读数，误差随尺寸消失

定义同一个真实四次观测量、一个奇二次式及其读数
$$
 Y_n=\frac{\epsilon\mathcal Y_n}{2\sqrt D},\qquad
 f=\frac{g}{2\sqrt D},\qquad
 A_n(z)=\int_0^\infty e^{-zs}\langle Y_n,P_sY_n\rangle\,ds,\quad z\ge0 .
 \tag{422}
$$
有 $\|Y_n\|=O_\ell(1)$ 和 $\|f\|\le C_1\sqrt n$。零宽度也由 (309) 在每个固定板存在。这里要保留 $1/(2\sqrt D)$，不同于 (420) 以体积归一的输入。

**面上的精确恒等式。** 写 $\beta=\beta^{[n]}$，$d$ 为 (370) 的差分。以各面向内为层号定义面向量
$$
 d_p=\frac{\eta}{2\sqrt D}(d^*\beta)^T p,\qquad
 d_q=-\nabla_F f=-\frac{(M q)_F}{2\sqrt D}.
$$
由 $S$ 的 Toeplitz 形式，$[S,K]$ 只在面行列有值。左面第零行对 $j\ge1$ 为 $(d^*\beta)_j$，对 $j=0$ 为 $2\beta_1$，右侧按镜像取负。两端相隔超过支撑。故
$p^TMp/(2\sqrt D)=\nabla_F^*d_p$，散度常数按左右相消。由 (421) 得
$$
 Y_n=L f-\nabla_F^*(d_p+d_q).
 \tag{423}
$$
而用 (373) 的精确正号对 $(f_n,w_n)$，
$$
 \|d_p+d_q-(h-w_n)\|=o(1) .
 \tag{424}
$$
逐项看，(372) 的 $e_0-A=d^*\beta$ 给动量行。左面 $S$ 的第零行为 $-(0,\beta)^T$，故 $d_q$ 的 $K$ 项给 $K(0,\beta)$ 的位置行。右侧镜像取负。以 (371) 撤去有限试探修正并用 (372) 后的截断尾，均为 $o(1)$。余下的 $3\epsilon c S$ 面行付 $O(\epsilon)$，$\epsilon J$ 面行由 (409) 付 $O(\sqrt\epsilon\log(2N))$。这也说明为何在第 1 节延伸 $S$。

**同时比较所有小宽度。** 本节改用物理时间单位，
$X_z r=(\nabla_F r,\sqrt z\,r)$，
$\mathcal J=(-\Theta,\Theta)$ 分别作用于面和标量，
$\mathbf h=(h,0)$。在方程
$(z-L)r=X_z^*v$ 的解对上，
$$
 (r,v)\longmapsto
 (\Theta r,\mathcal J(2X_z r-v))
$$
是按 $v$ 范数计的等距对合，证明同 (332)–(333)。记 $\mathcal P_\pm v$ 为两种投影的向量槽。若有不同解，其差由能量式满足 $X_z(r-r')=0$，故没有歧义。以下只对明示存在解的向量使用，线性组合仍有解。$\mathcal P_\pm$ 互相正交且均为收缩。特别地
$$
 \mathcal P_-v=\tfrac12(v+\mathcal Jv)-\mathcal J X_z r,\qquad
 \|\mathcal P_-\mathbf h\|^2=G_n(z).
 \tag{425}
$$
后式用 $X_z^*\mathbf h=\sigma/\sqrt D$ 及 (329)。零宽度下本文用到的多项式右端均中心化，由 (309) 给解。

取
$v=(d_p+d_q,-\sqrt z\, f)$，$r=(z-L)^{-1}X_z^*v$。
由 (423)，
$(z-L)^{-1}Y_n=-f-r$。
$v$ 在 $\mathcal J$ 下的负号部分恰为 $-X_z f$，而 $X_z f$ 自身为负号。因此
$$
 \mathcal J X_z(z-L)^{-1}Y_n=\mathcal P_- v-v,\qquad
 A_n(z)=\|X_z(z-L)^{-1}Y_n\|^2=\|\mathcal P_+ v\|^2 .
 \tag{426}
$$
注意 $\mathcal J$ 的正负与解对上的 $\mathcal P_\pm$ 不同。中间的能量等式由 (244) 给出。

将 (373) 的对放到这里，取
$v_w=(w_n,\sqrt{zn}\,f_n)$，$r_w=\sqrt n\, f_n$。它严格属于解对正号侧，故
$\mathcal P_-(\mathbf h-v_w)=\mathcal P_-\mathbf h$。
按 (373)、(424) 及 $\|f\|\le C_1\sqrt n$，在 $0\le nz\le1$ 有
$$
 \|\mathbf h-v_w\|^2=C_{\rm free}+o(1),\qquad
 \|v-(\mathbf h-v_w)\|\le C_1\sqrt{nz}+o(1).
$$
两误差中的 $o(1)$ 均在此区间一致。把 (425)–(426) 代入，得本轮的主要比较
$$
 \boxed{\displaystyle
 |\,G_n(z)+A_n(z)-C_{\rm free}\,|
 \le C_1\sqrt{nz}+o(1)\qquad(0\le nz\le1).
 } \tag{427}
$$
特别是有限板先取直流后，损失有一个单独的自相关表示。此处没有把自相关函数本身假定为逐时非负。

## 8. 零频上精确剩下的正谱问题

令 $\rho_n$ 是平稳实过程 $Y_n(X_s)$ 的双侧频率测度，约定
$\langle Y_n,P_{|s|}Y_n\rangle=\int\cos(\omega s)\,d\rho_n(\omega)$。
这是偶正测度，因为平稳协方差正定。也可直接对长度 $T$ 路径 Fourier 积分的模平方取期望，除 $2\pi T$ 得非负密度，其 Fourier 变换为三角权乘协方差。由 (309) 协方差可积，撤三角权得到连续非负密度 $r_n$，全质量 $\|Y_n\|^2$（例如先以高斯核逼近恒等取零时值）。于是
$$
 A_n(0)=\pi r_n(0),\qquad
 A_n(z)=\int\frac{z}{z^2+\omega^2}\,d\rho_n(\omega)\quad(z>0).
 \tag{428}
$$
由 (427) 及 $0\le G_n(z)\le1/2$，得整个微观小频区间上的一致质量界
$$
 \rho_n([-z,z])\le 2z A_n(z)\le C_2 z,\qquad 0<z\le 1/n .
 \tag{429}
$$
此处 $G_n(z)$ 的范围由 (1)、(234) 和有限板极限给出。进一步由 (235)、(259)–(260)，
$$
 \begin{aligned}
 \lim_{\alpha\downarrow0}\limsup_n
 \left|A_n(\alpha\epsilon^2)
       -(C_{\rm free}-G_\ell^{\rm kin}(0+))\right|&=0,\\
 \limsup_n |G_n^{\rm prep}-G_\ell^{\rm kin}(0+)|
 &=\lim_{\alpha\downarrow0}\limsup_n
       |\pi r_n(0)-A_n(\alpha\epsilon^2)| .
 \end{aligned} \tag{430}
$$
这是给定真实四次量的谱密度零点与 Poisson 平均之差。第一行的目标由 (404) 取负号给出。式 (429) 控制以零为中心的任意窄区间的总质量，但允许宽度远小于 $1/n$、高度不消失的峰或凹陷，因此没有证明第二行右侧为零。

## 9. 缩小频窗的平均值已经确定

写 $c_\ell=C_{\rm free}-G_\ell^{\rm kin}(0+)$，$a=\alpha\epsilon^2$。对每个固定有界区间 $I$，有
$$
 \boxed{\displaystyle
 \lim_{\alpha\downarrow0}\limsup_n
 \left|\frac{\rho_n(aI)}a-\frac{c_\ell}{\pi}|I|\right|=0 .}
 \tag{431}
$$
证明中须保持两次极限次序。定义
$d\nu_{n,\alpha}(x)=\rho_n(a\,dx)/[a(1+x^2)]$，即缩放后加权。其质量为 $A_n(a)$。推前到 $u=(1+x^2)^{-1}\in[0,1]$。对每个 $t>0$，函数
$t/[1+(t^2-1)u]$ 的积分就是 $A_n(ta)$。由 (430) 第一行，按指定次序极限为 $c_\ell$，也就是以
$c_\ell\,dx/[\pi(1+x^2)]$ 作同一推前后的积分。

这些函数的线性张成在连续函数中一致稠密。确实，取不同的参数时乘积可用部分分式，参数相同时取一致极限，常数在内且可分点。用 (430) 的质量界即得对每个连续测试的同一次序结论。有限区间的端点在目标下无原子，作连续上下逼近，利用偶性拆分正负半轴并撤掉有界区间上的权即可得 (431)。未假定每个固定 $\alpha$ 都已有谱极限。

同样可用长度 $T=1/a$ 的**真实时间记录方差**读取结果。平稳性给
$$
 \frac1{2T}\mathbb E_\mu\left(\int_0^T Y_n(X_s)\,ds\right)^2
 =\int \frac{1-\cos x}{x^2}\frac{\rho_n(a\,dx)}a .
 \tag{432}
$$
按 (431) 的次序，右端趋向 $c_\ell$（即绝对误差的两次上极限为零）。因为加权后测试有界，且刚证明的紧区间推前极限在 $u=0$ 无原子，可以截去大 $|x|$，再用 $\int_{\mathbb R}(1-\cos x)x^{-2}dx=\pi$。而对每块固定板先取 $T\to\infty$，由 (309) 得 $A_n(0)$。(431)–(432) 仍不允许交换这两个次序。

**正确性范围。** 本轮只用辅助柱确定静态符号与端部差，完整直流配对在真实 Gibbs 下完成。真实四次正交性和 (426) 在充分大的每块有限板精确成立，(427) 是带误差的尺寸比较。没有假定动力学谱隙或将全局密度转移用于长时。

**对主线的作用。** 原来的混合配对已能改读单个真实四次量的非负频率测度，二次混入和伴随的四次修正都在原差中计价。下一步须控制 (430) 的微观零点与平均值之差，尤其是比穿越频率更窄的变化。固定异温下 (299) 的深层储能仍独立开放。


## 10. 独立真实 Gibbs 求积

[脚本](../scripts/check_gibbs_return.py)取单横点、$N=4,7,10$ 层、$\epsilon=0.15$。这是退化横截面上的代数检查。逐层对自由端实际位置 Gibbs 积分，单点用 24、48、96 阶 Gauss–Hermite，相邻点由弹簧权直接相乘。先从二点矩构造 (408)，再直接积到六次的多项式，不用分部公式代替待测配对。还核对 (423) 的两端动量行。

[逐项输出](../scripts/round37_gibbs_return.json)中，未修正时与常数及各 $q_iq_j$ 的最大绝对配对在最高阶为 0.0247 至 0.0259。修正后三个尺寸中最大的残差依次低于 $2.7\cdot10^{-6}$、$7.7\cdot10^{-11}$ 和 $1.4\cdot10^{-15}$。这是求积分辨率核对，没有从小板估计 (409) 的一致常数，也未测量长期自相关或用数值结果证明零频接合。
