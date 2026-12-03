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
