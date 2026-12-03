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

**固定板上的现有定理**

- [原轨道](SlabHeat3D/GlobalTrajectory.lean) 从真实 Gibbs 初态和两面独立布朗驱动构造全时连续、渐进可测、逐路径唯一的原积分方程解。
- [条件增量](SlabHeat3D/BathIncrements.lean) 和[网格热和](SlabHeat3D/GridHeat.lean) 给出全部端口对的条件矩，以及任意确定网格上局部化净浴热随机项的鞅性与等距式。
- [初态归一化](SlabHeat3D/InitialHeat.lean) 给出等温准备时，使用未经截断的初始动量保持一个时步 $h$ 所得随机项的二阶矩 $hM^2$。
- [网格误差](SlabHeat3D/HeatMesh.lean)、[均方极限](SlabHeat3D/HeatRefinement.lean) 和[固定终点等距式](SlabHeat3D/HeatIsometry.lean) 构造每个 $R,T$ 下的局部化随机热，并算出均值与二阶矩。半径 $R$ 只限制积分权重，轨道始终遵守原动力学。

不同终点的连续时间鞅接合、撤去热权重截断、平衡反演和温差响应尚未完成。固定板 DC 及阶段①的穿越时间极限仍待证明。
