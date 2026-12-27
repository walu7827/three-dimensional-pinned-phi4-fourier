# R120　内部转动的直流校正消失，剩余传播仍需撤宽

沿用[原模型及 R119 的转动空间](ROUND119_SLOW_HEAT_CHANNEL.md)。在物理时钟上写 $T=-L$、$b=B/\sqrt n=\partial_F^*h$、$\|h\|^2=1/2$。$z>0$ 为物理实频宽，$\beta=nz$ 为穿板频宽。以下每项都是有限板真实 Gibbs 内积。固定 $\epsilon^2 n\to\ell\in(0,\infty)$，$\delta$ 用 [R99](ROUND99_DELAYED_HEAT.md) 的趋零余力界。先以全部内部力转动为 $\mathcal F$，暂不去掉位置梯度；第 4 节接回同时去掉两组状态的 R119 剩余方程。目标仍是有限板先取零宽。

## 1. 用原转动本身检验剩余方程的放大

取 (2829) 的 $f_\Omega=p^\top\Omega F(q)$，$\Omega$ 在两面内侧至少两层，满足原热流的空间对称。$\mathcal G=T\mathcal F$，$R$ 投到两者的正交补。用 (2833) 的 $W,C,M,T_R$；只有转动时，$TW$ 的 $\mathcal F$ 分量为 $-I$，$\mathcal G$ 分量为零，$RTW=C$，且面耗散在两组被去状态上为零。定义
$$
 U_z=(T+z)^{-1},\quad R_z=(T_R+z)^{-1},\quad D_z=I+z^2M,\quad
 \Gamma_z=D_z+z C^*R_z C\ \ge D_z\ge I .                         \tag{2841}
$$
$C$ 的值动量奇，$T_R^*=\Theta T_R\Theta$ 保证 $C^*R_z C$ 实自伴，增生给非负。写解为 $f+Wa+y$，$y=Ry$。用同一有限维空间中的任意 $u\in\mathcal F$ 作原方程的源，三行依次给 $a=zf-u$、$f+zMa=C^*y$、$y=-R_zCa$。于是
$$
 zP_{\mathcal F}U_z|_{\mathcal F}=I-\Gamma_z^{-1}.
 \qquad
 \text{对面源}\quad f_b=P_{\mathcal F}U_zb,\quad
 \Gamma_z f_b=C^*R_zb,\quad RU_zb=R_z(b-zCf_b).                 \tag{2842}
$$
取 $m(z)=\langle b,U_zb\rangle$、$m_r(z)=\langle b,R_z b\rangle$。由 $C^*R_z^*b=-C^*R_z b$，
$$
 m(z)-m_r(z)=z\langle f_b,\Gamma_z f_b\rangle\ge0 .              \tag{2843}
$$
(2842) 的第一式给出一个额外的测量：剩余空间可能产生的放大，可用**原生成元作用于转动源**的响应作上界。右边不需要预先了解剩余生成元在零频处的谱隙。

## 2. 全部内部转动的一致界，包括任意接近等频的方向

令 $K_0$ 为带钉扎的原弹簧矩阵。对每个 $u=f_\Omega$ 写
$$
 u=h_\Omega+r_\Omega,\quad h_\Omega=p^\top\Omega K_0q,\quad
 r_\Omega=\epsilon p^\top\Omega q^{\circ3},\qquad
 \|h_\Omega\|\le C\|u\|,\quad\|r_\Omega\|\le C\epsilon\|u\| .     \tag{2844}
$$
真实动量为独立标准高斯。对任意向量 $v$，位置强凸 Poincaré 给 $\operatorname{Var}(\sum v_iq_i^3)\le C\sum v_i^2\mu q_i^4\le C\|v\|^2$，奇次均值为零；线性位置同理。由 (2830) 及钉扎下界，$\|\Omega\|_{\rm HS}\le C\|u\|$。这些估计适用于矩阵的任意线性组合，均不乘转动方向数。

$h_\Omega$ 是真实二次热扇区元素。对 $K=nT$，由 [R104 (2583)](ROUND104_CONDITIONAL_HEAT.md) 的构造，存在 $v_\Omega$ 使 $Kv_\Omega=h_\Omega+w_\Omega$，且 $\|v_\Omega\|+\|\sqrt n\,\partial_Fv_\Omega\|+\delta^{-1}\|w_\Omega\|\le C_\ell\|u\|$。未用真实 DC 逆。在 $0<\beta\le1$，
$$
 \begin{split}
 \|zU_z|_{\mathcal F}\|&\le C_\ell(\beta+\delta+\epsilon),\\
 0\le zP_{\mathcal F}U_z|_{\mathcal F}
 &\le C_\ell[\,\beta+(\delta+\epsilon)^2\,]I .
 \end{split}                                                       \tag{2845}
$$
第一式由 $zU_z=\beta(K+\beta)^{-1}$ 的收缩和上式代入。第二式保留耗散：令 $\|v\|_\beta^2=\beta\|v\|^2+n\|\partial_Fv\|^2$，则 $\|(K+\beta)^{-1}a\|_\beta\le\|a\|/\sqrt\beta$。对 $(K+\beta)^{-1}u=v_\Omega+(K+\beta)^{-1}(r_\Omega-w_\Omega-\beta v_\Omega)$ 应用此界，乘 $\sqrt\beta$，右端至多 $C_\ell(\sqrt\beta+\delta+\epsilon)\|u\|$。左端平方恰为 $z\langle u,U_z u\rangle$。同奇偶令压缩自伴，得到所述算子界。

令 $\eta=C_\ell[\beta+(\delta+\epsilon)^2]$，在 $\eta<1/2$ 时 (2842) 可在转动空间中直接反解：
$$
 I\le \Gamma_z\le (1-\eta)^{-1}I,\qquad
 z^2M+z C^*R_z C\le 2\eta I,\qquad
 0\le m(z)-m_r(z)\le 2\|h\|^2\eta .                              \tag{2846}
$$
最后一式中，对 $\|u\|=1$，$\langle u,U_zb\rangle=\langle\partial_F U_z^*u,h\rangle$；伴随能量给 $z\|\partial_F U_z^*u\|^2\le z\langle u,U_z^*u\rangle\le\eta$。代入 (2843)。这个界对全部 $0<nz\le\beta_0(\ell)$、充分大板同时有效，无须给 $z$ 设最低尺度。特别，在 $z_*=\delta/n$，(2837) 给 $\|f_b\|\le C_\ell\sqrt n$。故
$$
 0\le m(z_*)-m_r(z_*)=z_*\|f_b\|^2+O_\ell(\delta\eta_*)=
 O_\ell(\delta),\qquad \eta_*=C_\ell[\delta+(\delta+\epsilon)^2].
                                                                     \tag{2847}
$$
这一项包含从剩余空间进入任意近等频内部转动、再返回的全部额外质量效应。所用二次逼近仅用于原转动**源**；真实四次势在每个 $U_z,R_z$ 的传播中保留。未将真实传播替换为谐流。

## 3. 两个真实截面怎样读出这项校正

对 [R113 (2743)](ROUND113_SLOW_GENERATOR.md) 的任意截面权，取物理储能 $e_a=\sqrt n\,k_a$ 和键流 $J_a=j_a/\sqrt n$。有 $Te_a=b+J_a$、$\partial_F e_a=h$、$\|e_a\|\le C\sqrt n$。可在完整中心空间定义正交补，转动仍只选热扇区，故实际单截面不必分别镜像对称。$d_a=P_{\mathcal F}J_a$ 由 $\langle f_\Omega,I_{ij}\rangle=-\Omega_{ij}$ 给出，即 $\langle f_\Omega,d_a\rangle=-M_\perp^{-1}\sum(a_i-a_j)\Omega_{ij}$，这里 $M_\perp$ 是横边长，和 (2841) 的质量算子 $M$ 区分。动量奇偶与 (2842) 的分块给
$$
 e_a=Re_a-Wd_a,\quad T_R Re_a=b+RJ_a+Cd_a,\qquad
 U_zJ_a=e_a-U_z b-z U_z e_a .                                     \tag{2848}
$$
第一式由储能方程的 $\mathcal F$ 行读出。若按正宽在两个截面直接解原方程，置 $s_a=RJ_a+CD_z^{-1}d_a$、$Y=(T_R+z+zCD_z^{-1}C^*)^{-1}$，则
$$
 \langle J_a,U_zJ_c\rangle
 =\langle s_a,Ys_c\rangle+z\langle d_a,M D_z^{-1}d_c\rangle .
                                                                     \tag{2849}
$$
由 $a'=zf-d_c,\ f+zMa'=C^*y$ 消去 $a'$ 即得。少掉静态接触项一般会改变正宽读数。

还可以只测二次量。令 $A_\Omega=(\Omega K_0+K_0\Omega)/2$ 反对称，$S_\Omega=(\Omega K_0-K_0\Omega)/2$ 对称。对源 $s=b,J_a$，以真实转动内积定义 $l_s$ 为 $\langle f_\Omega,l_s\rangle=\langle p^\top A_\Omega q,U_z s\rangle$ 的 Riesz 向量。$p^\top A_\Omega q$ 只含 $p_iq_j-p_jq_i$。取 $Q=(q^\top S_\Omega q-\mu[q^\top S_\Omega q])/2$。其范数由位置 Poincaré 及线性协方差界至多 $C\|\Omega\|_{\rm HS}$；$T^*Q=p^\top S_\Omega q$ 且 $\langle Q,s\rangle=0$。由 (2844)、(2848)，在 $z=z_*$，
$$
 \|l_s-P_{\mathcal F}U_zs\|\le C_\ell(\epsilon+z)\sqrt n,\qquad
 \|P_{\mathcal F}U_zJ_a+f_b\|\le C_\ell(\delta+\epsilon)\sqrt n .
                                                                     \tag{2850}
$$
第一式中 $\|U_zJ_a\|\le 2\|e_a\|+\|U_zb\|$；对称项配对恰为 $-z\langle Q,U_zs\rangle$。第二式用 $P_{\mathcal F} e_a=0$ 和 (2845) 第一式的伴随版本，$\Theta$ 保持 $\mathcal F$。因此即使两个截面相隔板长的固定比例，
$$
 m(z_*)-m_r(z_*)=
 z_*\langle l_{J_a},l_{J_c}\rangle+
 O_\ell\big(\delta[\delta+\epsilon+z_*+\eta_*]\big).               \tag{2851}
$$
这是同一个有限板校正的首项，误差为 $o_\ell(\delta)$。二次量从真实轨道的正宽相关读取；没有假设两截面独立，也未给该首项宣称非零极限。两项符号均由 (2848) 反转，所以其乘积为正的面源平方加所列误差。

## 4. 接回原直流差与位置梯度

逐板先取 $z\downarrow0$，R119 (2838) 的固定板论证给 $m_r(0+)=m(0+)$。结合 (2837)、(2847)，得
$$
 G_n^{\rm dc}-g_p=m_r(z_*)-m_r(0+)+O_\ell(\delta).
                                                                     \tag{2852}
$$
也可以保留 R119 已删掉的任意一组位置本征函数。写 $\widetilde R$ 为同时去掉位置、转动及各自一次像的投影，$\widetilde m(z)=\langle b,(\widetilde R T|_{\widetilde R}+z)^{-1}b\rangle$，限制符号指投影的值域。则
$$
 \widetilde m(0+)=m(0+),\quad
 |\widetilde m(z_*)-m_r(z_*)|\le C_\ell\delta,\quad
 G_n^{\rm dc}-g_p=\widetilde m(z_*)-\widetilde m(0+)+O_\ell(\delta).
                                                                     \tag{2853}
$$
证明早端估计。由 $R_z b=RU_zb+zR_z C f_b$ 和 $z\|R_z C f_b\|^2\le\langle f_b,C^*R_z C f_b\rangle$，(2846) 给 $\|R_{z_*}b\|\le C_\ell\sqrt n$。现在在 $T_R$ 内单独去掉位置空间：因 R119 的交叉正交，其一次像仍为原 $TF_q$。转动和转动应力都没有面耗散，投影后的面梯度在余空间中的能量形式不变。令 $f_q$ 为 $R_zb$ 的位置分量，$y$ 为其在 $\widetilde R$ 的分量，$U'=(\widetilde R T|_{\widetilde R}+z)^{-1}$。该三行系统的最后一行给 $U'b=y+zU'(C_q+E_q)f_q$，其中 $C_q,E_q$ 已投到联合余空间。由 (2834)，$\|C_q\|\le\sqrt2$、$\|E_q^*v\|\le\|\partial_Fv\|$。伴随能量给 $\|U'E_q\|\le1/\sqrt z$。所以 $\|U'b\|\le C_\ell\sqrt n$ 在早端成立，反演给 $\|U'^*b\|$ 同界。另有 $\|\partial_FU'^*b\|\le\|h\|$。测试最后一行，读数差至多 $z\|f_q\|(\sqrt2\|U'^*b\|+\|h\|)\le C_\ell\delta$。零端依然逐板由原固定板解投影得到。以上不依赖位置本征函数的数目。由 (2840)、(2853) 还可反推 R119 联合余空间中**截去快方向后单列**的非负校正为 $O_\ell(\delta^{1/4})$；(2847) 的更细 $O_\ell(\delta)$ 对应先单独消去全部内部转动。

## 5. 有限检查和当前边界

[单列板生成元与静态接触程序](../scripts/check_rotation_contact.py)及[逐板结果](../scripts/round120_rotation_contact.json)在 $n=6,\epsilon=.2$ 用 96、128 点真实 Gibbs 转移求积，另以 $n=8,\epsilon=.35$ 验证不同尺寸及耦合。动量矩精确。分别从原键和逐点储能构造两端，检查 (2842) 的算子逆、(2843) 的正号、(2848) 的静态接触和 (2849) 的跨截面读数。三个物理频宽 $.003,.03,.12$ 下三组最大代数误差小于 $2.6\,10^{-11}$。$n=8$ 的正校正由 $.12$ 时 $.01031$ 变为 $.003$ 时 $.0008844$。初次按原系数逐列消元时，冗余多项式令 $n=8$ 的 Gram 正交误差达 $.018$；改为先在真实 Gram 的正谱中正交化，再核验单位矩阵。测试是有限 Galerkin 计算，未求整板 DC。

[原三维轨道程序](../scripts/check_cut_angular_paths.py)及[冻结结果](../scripts/round120_cut_paths.json)在 $(n,M_\perp)=(6,3),(8,3),(9,4)$ 各取 384 个独立真实 Gibbs 起点。以相同的两浴噪声耦合两个步长，读出面热、两个平面流与完整转动、斜二次量、对称时间导数及四次余项的带号相关。积分截于物理时间 $n$，权为 $\exp(-.3t/n)$；模拟没有用这个短截断近似 (2851) 的无限拉普拉斯积分。逐路径核对对称项等于 $\dot Q$ 的加权积分，步长从 $1/16$ 减至 $1/32$ 后，三块板的均方根缺陷均下降约四倍。统计误差按独立整条轨道给出。两个程序均重跑并逐字节比较。

**当前关口。** 由 (2853)，真实内部转动的额外放大不再是同厚度直流匹配的待证前提。仍须控制联合剩余方程的 $\widetilde m(z_*)-\widetilde m(0+)$。下一步在该方程中用投影后的储能和分离截面测试真实补空间的很晚传播，先分清哪些低次源还有近似逆、哪些向高阶的余力可能承载零频质量。小 $\beta$ 时的 $\beta U$ 界本身不控制无权的 $U$；没有据此交换极限。未独立复核全链，未运行 Lean 或 CI。
