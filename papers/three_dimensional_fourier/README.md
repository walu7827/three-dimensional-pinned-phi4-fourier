# Fourier’s law and contact resistance in a three-dimensional anharmonic crystal over many transit times

[Read the paper](Fourier_Law_and_Contact_Resistance_in_a_Three_Dimensional_Crystal.pdf) · [LaTeX](main.tex) · [Technical derivations](Slab_Technical_Derivations.zip) · [Reusable results](RESULTS.md)

[三维项目整体路线图（固定六行）](../../README.md#整体路线图)

## 论文定位

在只有两个端面接热浴的三维四次晶格上，测量任意截面的实际热流。先固定动理学厚度，让观测跨过越来越多次穿板，再研究厚板极限。正文把微观响应、含增益项的四声子输运、体热导率和接触电阻放在同一个实验定义下。

- **总表第 4 行 · 定理 2.1** 给出观测时间随样品增长的 Fourier 定律。热浴读数、所有截面和相应的平衡涨落在指定极限下一致。微观长估计依赖随稿推导。
- **总表第 5 行 · 定理 2.2** 给出全厚度电阻界、两端接触的极限和下一阶系数。先固定两种流，边界相互作用按指数衰减。允许声子数流调整后，电阻中的逆厚度系数是一个带确定符号的平方。正文给出用三个厚度消掉斜率和截距的公式。
- **总表第 3、6 行 · 定理 2.3** 单列逐板先取稳态的实验。每块有限板的稳态导数已在技术推导中处理。跨尺寸时还有一个有符号的长时相关待证。正文没有交换这两个极限。

## 证据与下一版

推导附件锁定三维研究仓库的 `cd9fa73d5abc2e1c0b491388ccea217ece2a55fd`，覆盖 S1 至 S94。附件自带阅读顺序和逐文件 SHA-256。附录 A 给出微观多项式的构造与接合，附录 B 标明依赖。早期笔记的历史目标原样保留。附件包含原始中文证明，尚未把全部长估计改写成独立的英文期刊附录，也未完成整条证明的独立复核。

投稿前优先整理穿板响应、二次逆和增长阶弱估计三组长证明。计算实际碰撞算子的接触交叉配对可以检验修正系数是否严格为正。有限矩阵核对没有给出真实晶格的数值。推进真正稳态只需继续处理第 7 节所指的同一个带号返回。

## Build

Run `python3 build.py` in this directory. The source tree is self-contained.
The script uses Tectonic or latexmk with pdfLaTeX. Set `TECTONIC` to select
a specific executable. It checks references, citations and typesetting
errors, writes the named PDF and updates [the build manifest](BUILD_MANIFEST.json).
Logs stay in the ignored `.build/` directory.

Run `python3 check_contact.py` with NumPy for the two independent
finite-dimensional evaluations. The deterministic reference run used
six spaces and 39 thicknesses per space. The maximum discrepancy in
excess resistance was 2.94e-13.

The technical archive is supplied alongside the PDF. To regenerate it in
a repository containing the pinned commit, run `python3 supplement.py`.
The ordinary LaTeX build does not require Git or the technical archive.
