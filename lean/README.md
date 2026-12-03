# 三维板的 Lean 形式化

从三维仓库根目录运行以下命令。需要 Elan 或与 `lean-toolchain` 相同的 Lean 安装。唯一直接库依赖是 mathlib，所有 Git 依赖的提交已锁定在 `lake-manifest.json`。

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`lake build` 编译统一入口 `SlabHeat3D.lean`。首条 Lake 命令用于获取第三方的已编译缓存，可以跳过并从源码编译依赖。这个包不导入一维项目。公理审计逐个打印主要定理的传递依赖。

证明范围和原文见[逐项对照](PROOF_MAP.md)。逐板 DC、逐时穿越响应及随后厚板极限是不同的命题。
