# Fourier’s law on growing time intervals in a three-dimensional anharmonic crystal

[英文论文 PDF](Fourier_Law_and_Contact_Resistance_in_a_Three_Dimensional_Crystal.pdf) · [LaTeX 源码](main.tex) · [中文长证明与索引](Slab_Technical_Derivations.zip) · [公式索引](RESULTS.md) · [三维六阶段总图](../../README.md#整体路线图)

## 论文证明了什么

在三维 pinned φ⁴ 晶格中，体内按原 Hamilton 方程演化，只有两个端面接 Langevin 热浴。从 Gibbs 平衡态出发，在每块有限板、有限观测时间先对温差 $d$ 求导。令法向有 $n$ 个键，截面积为 $M^2$，$M\asymp n$。取 $t_n=n\log n$，任意选择截面 $j_n$，记通过它的累计热量为 $Y_{j_n}$。推论 2.3 给出

$$
\lim_{\ell\to\infty}\lim_{n\to\infty,\ n\varepsilon^2\to\ell}
\frac{\varepsilon^2 n}{M^2 t_n}
\left.\partial_d\mathbb E_d Y_{j_n}(t_n)\right|_{d=0}
= K = \langle v,\mathsf A_-^{-1}v\rangle\in(0,\infty).
$$

把温差导数替换为平衡累计热量二阶矩的一半，或把截面记录替换为两浴净热，得到同一极限。定理 2.1 给出更广的统一结论，允许 $t=ns$，其中 $s\to\infty$ 且 $s\le\exp((\log n)^\beta)$，任意固定 $0<\beta<1/11$。

**在上述线性响应和极限次序下，证明无条件成立。** 四声子碰撞的增益、损失和端面反射均由原模型确定。证明不假设微观热流已经满足输运方程，也不要求对所有尺寸有统一的稳态混合时间。有限动理学时间的极限本身不能推出 $t=n\log n$ 的结论。关键是把 R99 的近似解代入时间积分的两侧，让随时长累积的误差只按残差的平方增长。

定理 2.2 分开体散射与两个端面的贡献，给出 $G_\ell^{-1}=\ell/K+R_\infty-\Xi/\ell+O(\ell^{-2})$。接触项 $R_\infty$ 严格为正，声子数流调整给出 $\Xi\ge0$。尚未断言原色散下 $\Xi>0$。在相同的端面条件下，任意正厚度的 $G_\ell$ 都严格低于无碰撞电导 $C_f$，当 $\ell=K/C_f$ 时至多为 $C_f/2$。

## 证明与六阶段总图

| 阶段 | 论文位置及所用原式 |
|---|---|
| ① 穿板响应 | [附录 A](sections/crossing.tex) 从 R13 (116)–(119) 经 R21 §2 的整块 Gram 估计、R23 (210)、R24 (211)–(227) 到 R25 (233)。 |
| ② 正频宽 | [命题 4.2 和式 (18)](sections/microscopic.tex) 用 R25 (234)–(235) 识别标量。先取尺寸极限，再将动理学宽度送到零。 |
| ③ 有限样品稳态 | 仅用于第 7 节解释另一极限次序。增长时间窗定理不依赖逐板稳态存在性。 |
| ④ 增长观测窗 | [定理 2.1 和推论 2.3](sections/model.tex)、[式 (14)–(16)](sections/microscopic.tex) 和[附录 B](sections/technical.tex)。R42 (556)、R56 (1036)–(1037) 按 R99 (2460)–(2463) 重新选取截断和次数。 |
| ⑤ 厚板系数 | [第 5 节](sections/collision.tex) 与[第 6 节](sections/contact.tex) 给出碰撞形式、奇部逆矩及接触电阻。式 (27) 给出第二种流的调整，式 (28) 给出三厚度检验。 |
| ⑥ 逐板先取 DC | [第 7 节式 (29)](sections/steady.tex) 指出剩余的有符号积分。⑥.7 未闭合，未纳入本论文主定理。 |

本结果限于弱非线性、横纵尺度同阶和规定的迭代极限。固定非零非线性下的热力学极限、整条温度剖面以及逐板先取无限时间的 Fourier 定律均未在此宣称。

## 证据与复核

英文主稿和中文长证明共同构成这份预印本。附录 C 对照原式编号。技术附件锁定三维仓库 fb4a8b058f1ae4d9914fa379de8b51927f708de3 的 S1–S99，保留 R24 (212) 右端校正后的因子 $n$。附件中的历史待证项按各自写作时间理解。附件含索引及原文件逐项 SHA-256。整条证明尚未经过独立复核，也未全部形式化。

在本目录用 **python3 build.py** 编译论文并更新[构建清单](BUILD_MANIFEST.json)。可用 Tectonic 或 latexmk、pdfLaTeX 和 BibTeX。构建会检查交叉引用、引文、缺字和越界排版，并将随稿附件计入哈希。在包含锁定提交的仓库中可用 **python3 supplement.py** 重建附件。

用 **python3 check_contact.py** 和 NumPy 核对接触公式的两种独立有限维算法。6 组替代空间各 39 个厚度点，额外电阻最大绝对差为 $2.94\times10^{-13}$。该检查没有使用实际晶格给出热导率的数值，也未充当微观极限的证明。
