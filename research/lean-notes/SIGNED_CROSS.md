# 两端带号传播和四顶点配对的中窗界

[第三轮式 (18)–(21)](../rounds/ROUND3_RECEIVER_PAIR.md) 中的两个延迟端面核、四格点收缩和时差坐标中的中窗积分已接到[原开板色散界](SLAB_DISPERSION.md)。时差坐标中的声明是 [middle_cross_decay](../../lean/SlabHeat3D/MiddleCross.lean)。从[首轮式 (7)](../rounds/ROUND1_CROSSING.md) 的两个有序单形到这里的积分等式已在[原时间域证明](ORDERED_CROSS.md)中验证。下文的 \(U\) 是实际板上自洽刚度的能量坐标正根，所有 Lean 名称均在 SlabHeat3D 下。

## 延迟端面核

令 \(F_i(t,o)=E^{qp}_{i,o}(t)\)，\(P_j(t,o)=E^{pp}_{o,j}(t)\)。[NativeLegs](../../lean/SlabHeat3D/NativeLegs.lean) 以单位初始动量和实际传播定义两者。端口 \(o\) 同时记录面和面内位置。即使两面落在同层，耗散仍计两份。带号矩阵 signedPorts 左正右负，[signed_ports_bound](../../lean/SlabHeat3D/PortPair.lean) 给出收缩界。

[DelayedLoss](../../lean/SlabHeat3D/DelayedLoss.lean) 对 \(E'=-2f,\ E,f\ge0\) 证明任意延迟 \(r\ge0\) 后的半轴损失可积且至多 \(E(0)/2\)。[PortEnergy](../../lean/SlabHeat3D/PortEnergy.lean) 将此结论分别用于状态与对偶状态。[TraceEnergy](../../lean/SlabHeat3D/TraceEnergy.lean) 先合成任意格点测试向量再读端口，[ComplexTrace](../../lean/SlabHeat3D/ComplexTrace.lean) 将实虚部平方和相加。得到
\[
 \int_0^\infty\Big\|\sum_i v_i F_i(t+r)\Big\|_2^2dt
 \le \frac{\|v\|_2^2}{2\nu^2},\qquad
 \int_0^\infty\Big\|\sum_j v_j P_j(t+r)\Big\|_2^2dt
 \le \frac{\|v\|_2^2}{2}.
\]
这里只用初始能量，允许终端留下非负能量。没有从耗散上界推出无穷时精确等式。

[HalfLinePair](../../lean/SlabHeat3D/HalfLinePair.lean) 和 [PortTest](../../lean/SlabHeat3D/PortTest.lean) 对两条独立延迟线作 Cauchy–Schwarz，相位为 \(e^{i\xi t}\)。[physical_port_bounds](../../lean/SlabHeat3D/PortKernel.lean) 给出 (18) 两核的 (19) 界。PairBound 用任意复测试向量的双线性配对表达欧氏算子界，取第一个向量为共轭即可使用通常的内积。发送端取真实符号，接收端允许任意已证收缩 \(W\)，其中包括真实符号。特定筛选投影的识别须另验。

## 在取绝对值之前求和

[SignedBubbles](../../lean/SlabHeat3D/SignedBubbles.lean) 逐项核对正时差的原坐标列及负时差的转置。设 \(X=H(x)^{\circ 2},Y=H(y)^{\circ 2}\)，\(A=E^{qp}(a),B'=E^{qp}(b)\)。固定发送格点 \(i,k\) 后，[SiteCross](../../lean/SlabHeat3D/SiteCross.lean) 把接收端求和写成以下两个向量的配对
\[
 u_j=A_{ji}Y_{jk},\qquad v_l=B'_{lk}X_{il}.
\]
[CrossRows](../../lean/SlabHeat3D/CrossRows.lean) 只需传播行的平方和界，即得
\(\sum_{i,k}\|u\|_2\|v\|_2\le\nu^{-2}\|X\|_{\rm HS}\|Y\|_{\rm HS}\)。
两泡范数的乘积准确贡献一份体积 \(V=(n+1)M^2\) 和 \(b_n(|x|)b_n(|y|)\)。

令 \(Z_\xi(e,h)\) 为 (20) 中两核各自换成时刻 \(e,h\) 的被积矩阵后的完整收缩。[TimeCross](../../lean/SlabHeat3D/TimeCross.lean) 对每对 \(i,k\) 分别积分发送矩阵元和接收配对的绝对值，再求和。[slab_cross_integral](../../lean/SlabHeat3D/SlabCross.lean) 因而同时证明
\[
 \int_{(0,\infty)^2} Z_\xi=(20),\qquad
 \int_{(0,\infty)^2}|Z_\xi|
 \le \frac{V}{4\nu^4} b_n(|x|)b_n(|y|).
\]
右边不随四个非负延迟或实频率改变。第二式保留接收端两个格点在模内的求和。这使有界观测窗可以直接乘到 \(\xi=0\) 的密度上。

## 窗权、积分存在性和归一化

[RecordTimes](../../lean/SlabHeat3D/RecordTimes.lean) 取 \(x\le d\le y,\ a=y-d,\ b=d-x,\ r=d_+,\ s=(-d)_+\)，
\(c=\max(r+a,s+b)\)，末段延迟为 \(c-r-a,c-s-b\)。
已证 \(c\ge\max(|x|,|y|)\)。在正时间象限上，时长 \(T>0\) 的窗
\((1-|e+c+h|/T)_+\) 恰好给出第三轮带 \(c\le T\) 截断的权重。

[MovingWindow](../../lean/SlabHeat3D/MovingWindow.lean) 和 [WindowMeasurable](../../lean/SlabHeat3D/WindowMeasurable.lean) 证明移动端点积分及实际密度对参数可测。[WindowBound](../../lean/SlabHeat3D/WindowBound.lean) 证明带窗密度在双半轴上绝对可积，随后对 \(d\) 积分得到 \(y-x\)。[WindowTriangle](../../lean/SlabHeat3D/WindowTriangle.lean) 分别验证 \(y\in[x,L]\)、\(x\in[-L,L]\) 上的区间可积性。乘入 \(162\epsilon^4/M^2\) 后只剩层数 \(n+1\)。

[MiddleWeight](../../lean/SlabHeat3D/MiddleWeight.lean) 精确计算 \(v e^{-v}\) 的区间积分并证明质量至多一。[MiddleCross](../../lean/SlabHeat3D/MiddleCross.lean) 对 \(0<a_0\le b_0,\ z>0\) 取 \(T=v/z\)，得到外窗可积性及
\[
 |\mathrm{middleCross}|
 \le \frac{162\epsilon^4(n+1)}{4\nu^4}
 \int_{-L}^{L}\int_x^L(y-x)b_n(|x|)b_n(|y|)\,dy\,dx .
\]
此有限板界对 \(\nu>0,g\ge0,\epsilon\ge0,3\epsilon<\nu^4,L\ge0\) 成立，两端摩擦为一。再取 **键系数 \(g=1\)**，固定 \(\nu,A,B,D\)，先选耦合阈值和常数。对 \(1\le n\le AM,\ M>0,\ \epsilon\) 在阈值内、\(\epsilon^2n\le D,\ 0\le L\le Bn\)，上式至多 \(C n^{-1/6}\)。[物理命题核对](../../lean/PhysicalStatementChecks.lean) 专取 \(a_0=z\delta n,b_0=zBn,L=Bn\)，展开嵌套积分、左右符号选择和 \(4(3\epsilon)^4/(2M^2)\)。

## 接回原式

[原有序时间域上的证明](ORDERED_CROSS.md)已将上述估计代回首轮 (7) 的两个时间单形，证明了第四轮 (27) 对该积分的结论。[高斯矩与配对重数](GAUSSIAN_CROSS.md)已在共同高斯律上验证，[指定布朗端口的路径积分](BROWNIAN_FIELD.md)已得到同一结果。[完整物理参考方程](REFERENCE_RECORD.md)已核对。[真实初始动量的两次变分](MOMENTUM_RESPONSE.md)已证明首轮 (5)，[式 (6) 的迭代](ORDERED_INSERTION.md)已把交叉图接回真实中窗，仍需控制其余项。

本估计直接在时间域处理窗权。第三轮 (17) 的概率测度公式、由它导出的频率混合表示及原文能量积分等式仍需单独核对。真实非线性差、其他配对和后续输运结论没有由此推出。⑥.7 累计漂移保持开放。
