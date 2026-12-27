# Research archive

This folder keeps the working material from which the paper and the Lean proof were developed. Most of it is written in Chinese. **None of it is needed to read the paper or to check the Lean proof**: the paper is self-contained, and the Lean proof builds from [`../lean/`](../lean/) alone.

| Folder or file | Contents |
|---|---|
| [`rounds/`](rounds/) | 153 numbered derivation notes, `ROUND1_*.md` to `ROUND153_*.md`, in the order they were written. The paper's appendices are the edited and corrected form of the parts it uses. Later rounds may correct earlier ones. Also the research status file `GOAL_STATUS.json` and its append-only log `GATE_LOG.jsonl`. |
| [`scripts/`](scripts/) | 235 Python scripts (`check_*.py`, plus two C++ helpers) that test individual formulas of the notes numerically or in exact arithmetic, with their saved outputs (`round*.json`, `*.csv`). They check finite-dimensional or truncated versions of the formulas and are not part of any proof. |
| [`lean-notes/`](lean-notes/) | Planning notes written during the formalization: the minimal proof set (`MINIMAL_PROOF_SET.md`), the proof map, per-topic notes, the earlier Lean README (`README_zh.md`) and the agent instructions used for the Lean work. |
| [`PROJECT_LOG.md`](PROJECT_LOG.md) | The former top-level README: the six-stage research roadmap and the progress log. |
| [`figures/`](figures/) | Roadmap diagrams from the research log. |
| [`harnessing_gate/`](harnessing_gate/) | A small checker for the research status file and log. Run `python3 research/harnessing_gate/check_gate.py research/rounds` from the repository root. |

The six stages of the roadmap in `PROJECT_LOG.md` relate to the paper as follows. Stages ①, ②, ④ and ⑤ (crossing response, positive widths, growing records, thick-slab coefficient) are the content of Theorems 2.1 and 2.2. Stage ③ (stationary states of a finite sample) is used only to explain the other order of limits. Stage ⑥ (infinite time on each slab before the size limit) is open; Section 7 of the paper states where the argument stops.
