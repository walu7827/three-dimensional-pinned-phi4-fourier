# 三维板的 Lean 形式化

从三维仓库根目录运行以下命令。需要 Elan 或与 `lean-toolchain` 相同的 Lean 安装。当前工具链为 Lean 4.29.0。两个直接依赖是 mathlib 和 [BrownianMotion](https://github.com/RemyDegenne/brownian-motion/tree/d21d932245fb2fd561057709afe7bc1513fd98aa)，全部 Git 依赖均由 `lake-manifest.json` 固定。后者构造具有连续版本的标准布朗运动，在本项目中用于每个端面噪声端口。

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`lake build` 编译统一入口 `SlabHeat3D.lean`。首条 Lake 命令用于获取第三方的已编译缓存，可以跳过并从源码编译依赖。这个包不导入一维项目。公理审计逐个打印主要定理的传递依赖。

证明范围和原文见[逐项对照](PROOF_MAP.md)。逐板 DC、逐时穿越响应及随后厚板极限是不同的命题。

当前有限板结果包括两个热浴的独立布朗驱动、真实 Gibbs 准备以及全时原积分方程的连续、适应、逐路径唯一解。定理入口是 [GlobalTrajectory.lean](SlabHeat3D/GlobalTrajectory.lean)。阶段①的穿越时间响应与有限板 DC 仍待证明。

[端口增量定理](SlabHeat3D/BathIncrements.lean) 给出相对于 Gibbs 初态和全部过去端口读数的条件均值与交叉矩。

[网格浴热定理](SlabHeat3D/GridHeat.lean) 在任意确定网格上给出局部化净浴热随机项的鞅性及精确等距式。

[初态归一化](SlabHeat3D/InitialHeat.lean) 给出等温准备时未经截断的一步二阶矩 $hM^2$。[网格误差](SlabHeat3D/HeatMesh.lean) 控制局部化原动量取值时刻的改变。
