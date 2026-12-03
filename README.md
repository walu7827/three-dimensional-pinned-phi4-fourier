# 三维 pinned φ⁴ 晶格的法向 Fourier 定律

研究对象是有正 pinning 的确定性三维最近邻立方晶格，格点势含 εq⁴/4，两个自由端面接 Langevin 浴，横向周期，截面积 M²，M 与法向键数 n 同阶。目标是对真实 Gibbs 准备的单位面积净热，证明有限晶格先取温差导数和 DC、再取 ε²n→ℓ 的响应 G₃(ℓ) 存在，接合真实 NESS，并证明 ℓG₃(ℓ)→K₃,₁₁∈(0,∞)。K 由预定的三维四声子算子 A₃ 和真实法向电流给定。目标处于开放状态。

**当前优先处理穿越窗。** [式 (128)](ROUND14_FOURTH_RETURN.md) 消去了整个四阶投影。[式 (155)](ROUND17_RIGHT_SOURCE.md) 将剩余项写成真实中心化六阶与力传播的配对。[式 (164)](ROUND19_FIRST_FULL_RETURN.md) 已在全窗消去右侧新增一次力的完整贡献。[真实正交分阶](ROUND20_TRUE_ENDPOINT.md)和[随阶缩短的时间平均](ROUND21_MACRO_DENSITY.md)排除了剩余读数在任意总长度 $o(n)$ 的时间带上集中。[式 (200)](ROUND22_LOCAL_CONTACTS.md) 消去了不同次升阶的混合返回。[式 (206)–(210)](ROUND23_ONE_LEG.md) 把同组三腿返回和静态修正合成单腿衰减与频移，其中衰减率恰为预定碰撞对角损失率的一半。还需证明各层平均与单腿项对真实源的合并积分趋零。

## 证明路线图

箭头表示证明依赖。取极限时仍严格遵守上面的物理顺序。图中的已识别项均为纸面结果。

```mermaid
flowchart TD
    obs["有限时间原净热与温差导数 · 式 (1)"]
    col["三维色散、预定 A₃ 与端面反射率"]
    obs --> two["已识别单碰撞与二碰撞子项 · 式 (43)、(73)"]
    col --> two
    obs --> resp["带余项的真实弱输运方程 · 式 (116)"]
    resp --> leg["同组三腿返回与静态修正合并 · 式 (203)"]
    leg --> rate["单腿衰减为 A₃ 对角损失率的一半 · 式 (208)"]
    col --> rate
    rate --> rem["待证各层平均与单腿项对真实源的合并积分趋零 · 式 (210)"]
    two --> win["固定穿越窗的完整带号匹配"]
    rem --> win
    obs --> dc["有限 DC、真实 NESS、低频尾与撤宽"]
    win --> match["固定 ℓ 的原链响应等于端面输运响应"]
    dc --> match
    col --> inv["碰撞不变量与法向电流逆矩"]
    col --> slab["端面输运的厚板极限"]
    inv --> slab
    match --> law["ℓ G₃(ℓ) → K₃,₁₁ ∈ (0,∞)"]
    slab --> law
    style rem fill:#ffedba,stroke:#966400,color:#17202a
```

| 工作块 | 已有依据 | 本块完成条件 |
|---|---|---|
| 穿越窗的散射 | [单碰撞](ROUND6_FIRST_COLLISION.md)和[两次散射间的谐传播](ROUND9_SECOND_COLLISION.md)已给出预定系数。[式 (108)](ROUND12_TRUE_QUADRATIC.md)进一步保留真实传播，识别全部二次投影。 | 对每个固定穿越窗，证明[式 (119)](ROUND13_WEAK_TRANSPORT.md)在[消去四阶](ROUND14_FOURTH_RETURN.md)和两侧短段后所余的[非线性长时返回](ROUND16_SOURCE_TIME.md)消失。两端相向传播的估计见[式 (158)](ROUND18_TWO_SIDED.md)，全窗首个新增力见[式 (172)](ROUND19_FIRST_FULL_RETURN.md)，当前剩余的宏观读数见[式 (210)](ROUND23_ONE_LEG.md)。 |
| 穿越窗的误差 | [式 (27)](ROUND4_REFLECTED_PROPAGATION.md)已消去指定交叉配对。[式 (71)](ROUND8_TRUE_RETURN.md)控制增长短段，[式 (82)](ROUND10_LONG_STATIC.md)控制全窗静态双力差。[两时间估计](ROUND11_TWO_TIMES.md)再消去整个一次传播插入。 | 在同一时间核下计入其余配对、各时间区域和真实返回。允许联合抵消。 |
| 有限样品与直流 | [式 (1)](ROUND1_CROSSING.md)给出按面积归一的有限时间响应。 | 证明有限 DC 存在并等于真实 NESS 导数，控制储能和低频尾，使有限样品先取 DC 的顺序成立。 |
| 碰撞算子与电导 | [预定正则面形式](ROUND1_CROSSING.md)有界，存在散射法向流的正测度共振片。[对角损失率](ROUND23_ONE_LEG.md)有严格正的统一下界。 | 处理碰撞不变量，证明实际法向电流的逆矩有限且严格为正。 |
| 端面与厚板 | [反射波包](ROUND6_FIRST_COLLISION.md)给出两面的吸收与多次反射权重。 | 识别固定厚度的输运响应，控制掠射和端面费用，证明大厚度首阶系数恰为同一电导。 |

## 推导与核对记录

[当前关口](GOAL_STATUS.json) · [首轮原式与证明](ROUND1_CROSSING.md) · [第二轮端面投影与曲率估计](ROUND2_PORT_CURVATURE.md) · [第三轮共同端面与四顶点图](ROUND3_RECEIVER_PAIR.md) · [第四轮反射传播及全中窗交叉图](ROUND4_REFLECTED_PROPAGATION.md) · [第五轮双力谐主项](ROUND5_SIGNED_PAIR.md) · [第六轮单碰撞识别](ROUND6_FIRST_COLLISION.md) · [第七轮静态 Gibbs 差](ROUND7_STATIC_GIBBS.md) · [第八轮真实双力返回](ROUND8_TRUE_RETURN.md) · [第九轮第二次碰撞](ROUND9_SECOND_COLLISION.md) · [第十轮长时静态双力差](ROUND10_LONG_STATIC.md) · [第十一轮两时间积分](ROUND11_TWO_TIMES.md) · [第十二轮真实二次返回](ROUND12_TRUE_QUADRATIC.md) · [第十三轮弱输运与合并返回](ROUND13_WEAK_TRANSPORT.md) · [第十四轮四阶投影消失](ROUND14_FOURTH_RETURN.md) · [第十五轮六阶短段](ROUND15_SIXTH_WINDOW.md) · [第十六轮真实源时间](ROUND16_SOURCE_TIME.md) · [第十七轮右槽谐源与真实中心化](ROUND17_RIGHT_SOURCE.md) · [第十八轮双时间增益](ROUND18_TWO_SIDED.md) · [第十九轮全窗首个新增力](ROUND19_FIRST_FULL_RETURN.md) · [第二十轮真实正交分阶](ROUND20_TRUE_ENDPOINT.md) · [第二十一轮宏观时差密度](ROUND21_MACRO_DENSITY.md) · [第二十二轮混合收缩与三腿返回](ROUND22_LOCAL_CONTACTS.md) · [第二十三轮单腿衰减、频移与预定碰撞损失率](ROUND23_ONE_LEG.md) · [轮次记录](GATE_LOG.jsonl)

本仓库的 Git 历史只跟踪三维研究。初始一维资料取自 [hilbert-sixth-fourier 的固定提交 f0f6a712](https://github.com/walu7827/hilbert-sixth-fourier/tree/f0f6a712b53cfe6211fbde6b127e217097a61c76)，R404 的只读路径见推导记录。工作块共用同一关口和同一套模型参数。
