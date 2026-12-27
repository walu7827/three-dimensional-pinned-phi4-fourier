# 三维 Fourier 纸面推导

遵循用户对本会话的启停指令。修改研究规则不会恢复暂停的 Goal。本节适用于三维纸面推导，独立 Lean 工作按其证明对照表推进。

每轮先读 [GOAL_STATUS.json](research/rounds/GOAL_STATUS.json) 首键 `current_gate` 和[关口协议 R8](research/harnessing_gate/GATE_PROTOCOL.md)。在本仓库根目录运行 `python3 research/harnessing_gate/check_gate.py research/rounds`，选题、登记后及发布前均用本地版本。更新状态时保留 `current_gate.mainline_review` 和 `priority_guidance`。沿用原六阶段路线图和同一份日志。

## ⑥.7 的选题

我们已经能在增长的观测窗读出预测电导。为什么再等到每块板真正稳定，读数仍然相同？先从这个问题倒推最短的可信证明，再看上一轮的剩余项。优先找能同时控制整段净变化、解释物理原因的机制。可以直接比较两个时段，也可用稳态方程、耗散或其他有依据的方法。R153 式 (3354) 是一种写法。R154 的动量反演只是待验证的候选。保持原模型、面积归一、固定板先取直流和随后弱耦合的极限次序。

问清楚即使完全消去计划中的那一项，稳态与穿板电导是否仍允许同样大的差。若允许，且这一步也没有解锁整体比较所必需的估计，就把它降为备选，保留有用引理。比如，只排除稀少横模，通常仍允许其余大量横模合计产生有限偏差。若能证明高次响应和二次修正的**合计**已匹配，就无须分别证明每一项趋零。必要的技术细节可以很长，说明其在整条推理中的用途。

在既有 [`GATE_LOG.jsonl`](research/rounds/GATE_LOG.jsonl) 记录中写 `focus` 和一句 `leverage`。结束时据实复评，并在 `main_gap_change` 说明已证的整体变化。选择是否正确、证明是否成功分别报告。检查器显示最近三轮，推导者须按实际工作核对标签。连续三轮主要清边角时主动回到决定项或必要步骤。正面攻难点不限轮数，即使没有新界也可以继续原方法。无需为纠偏另建任务、定时器或请用户选路。

共享方法见[从结论倒推选题](https://github.com/walu7827/hilbert-sixth-fourier/blob/4df32bcc58eae6da03eb133af2f1c39ede706bd4/harnessing_framework/MAINLINE_CONTROL.md#从结论倒推选题)。一维研究材料只读。
