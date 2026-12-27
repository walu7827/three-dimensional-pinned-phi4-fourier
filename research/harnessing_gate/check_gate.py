#!/usr/bin/env python3
"""Check that research rounds stay on the ranked main gate.

Usage: python3 research/harnessing_gate/check_gate.py <research_dir> [--log PATH]

Reads <research_dir>/GOAL_STATUS.json (key ``current_gate``) and the
append-only <research_dir>/GATE_LOG.jsonl. Prints ERROR/WARN lines and exits
non-zero if any current ERROR is found. Resolved loop alerts are printed as
HISTORY, never discarded. See GATE_PROTOCOL.md for the rules.
"""
import json
import re
import sys
from pathlib import Path

KINDS = {
    "gate_step": ["plan_step"],
    "blocker_removed": ["plan_step", "used_at"],
    "plan": [],
    "run_only": [],
    "diagnostic": ["anomaly"],
    "honest_stuck": ["tried", "obstruction", "needs"],
    "off_gate": ["user_request"],
}
ADVANCING = {"gate_step", "blocker_removed", "plan"}
DEFAULT_LIMITS = {
    "max_rounds_without_gate_progress": 2,
    "max_diagnostic_rounds_per_anomaly": 2,
}
ROUND_RE = re.compile(r"^ROUND(\d+)(_[A-Z0-9_]+)?\.md$")


class LoopState:
    """Replay obligations, rather than making every past alert permanent."""

    def __init__(self, top_id, limits, history):
        self.top_id, self.limits, self.history = top_id, limits, history
        self.count = dict(off=0, plan=0)
        self.last = {}

    def alert(self, key):
        count, tag = self.count[key], self.last.get(key, "")
        if key == "off" and count > self.limits["max_rounds_without_gate_progress"]:
            return "ERROR", (f"{tag}: {count} consecutive rounds without advancing "
                             f"or directly attempting {self.top_id} "
                             f"(limit {self.limits['max_rounds_without_gate_progress']})")
        if key == "plan" and count > 1:
            return "ERROR", f"{tag}: consecutive plan rounds; next round must take a plan step"
        return None

    def reset(self, key, reason):
        alert = self.alert(key)
        if alert:
            self.history.append(f"{alert[0]} {alert[1]}; resolved by {reason}")
        self.count[key] = 0

    def increment(self, key, tag):
        self.count[key] += 1
        self.last[key] = tag

    def complete(self, kind, on_step, valid_advance, tag):
        # Honest direct work returns to rank 1, but does not claim a theorem.
        if valid_advance or (kind == "honest_stuck" and on_step):
            self.reset("off", f"{tag}: completed rank-1 attempt")
        else:
            self.increment("off", tag)
        if kind == "plan":
            self.increment("plan", tag)
        else:
            self.reset("plan", f"{tag}: completed research attempt")


def check_gate_block(status):
    errors, warns = [], []
    if not isinstance(status, dict) or "current_gate" not in status:
        return ["GOAL_STATUS.json has no current_gate block"], warns, None
    if next(iter(status)) != "current_gate":
        warns.append("current_gate is not the first key of GOAL_STATUS.json")
    gate = status["current_gate"]
    ranked = gate.get("ranked", [])
    if not 1 <= len(ranked) <= 3:
        errors.append(f"current_gate.ranked must have 1-3 items, has {len(ranked)}")
        return errors, warns, gate
    ranks = [g.get("rank") for g in ranked]
    if ranks != list(range(1, len(ranked) + 1)):
        errors.append(f"ranks must be 1..n in order, got {ranks}")
    top = ranked[0]
    for key in ("id", "name", "done_when", "plan_steps"):
        if key not in top:
            errors.append(f"rank-1 gate lacks '{key}'")
    if top.get("mode") in ("run_only", "parked"):
        errors.append("rank-1 gate cannot be run_only or parked")
    if len(top.get("plan_steps", [])) > 10:
        errors.append("rank-1 plan_steps has more than 10 steps")
    for item in gate.get("do_not_do", []):
        if not item.get("source"):
            errors.append(f"do_not_do {item.get('id')} has no source")
    return errors, warns, gate


def check_mainline_review(gate, entries, errors, warns, report):
    """Review priorities, independently of success or the number of attempts."""
    cfg = gate.get("mainline_review")
    if cfg is None:
        return
    top = gate["ranked"][0]
    if (not isinstance(cfg, dict) or type(cfg.get("from_round")) is not int
            or cfg.get("step") not in {s.get("id") for s in top["plan_steps"]}):
        errors.append("mainline_review requires a rank-1 step and integer from_round")
        return
    start = cfg["from_round"]
    previous = cfg.get("previous_rounds", [])
    if (not isinstance(previous, list) or any(type(r) is not int or r >= start for r in previous)
            or previous != sorted(set(previous))):
        errors.append("previous_rounds must list distinct earlier peripheral rounds in order")
        return

    # Replays count each finished research round once. Interrupted declarations
    # give no credit. The actual focus at close overrides the intended focus.
    active, finished, recent = {}, {}, {}
    for e in entries:
        if (e.get("gate") != top["id"] or e.get("plan_step") != cfg["step"]
                or e.get("kind") in ("plan", "run_only", "off_gate")):
            continue
        r, phase = e.get("round"), e.get("phase", "completed")
        # Historical slab records identify the round by their paper filename.
        match = ROUND_RE.match(Path(e.get("record") or "").name)
        if r is None and match:
            r = int(match.group(1))
        if type(r) is not int:
            errors.append("mainline_review needs round or a ROUND<number>_*.md record")
            continue
        if r < start:
            if phase == "completed":
                recent[r] = e
            continue
        if isinstance(phase, str) and phase.startswith("interrupted"):
            active.pop(r, None)
        elif phase == "started":
            active[r] = dict(e)
        elif phase in ("in_progress", "paused", "completed"):
            active.setdefault(r, {}).update(e)
            if phase == "completed":
                finished[r] = active.pop(r)

    minor = list(previous)
    for r in sorted(set(finished) | set(active)):
        row = finished.get(r, active.get(r))
        focus, why = row.get("focus"), row.get("leverage")
        if focus not in ("core", "essential", "peripheral") or not isinstance(why, str) or not why.strip():
            errors.append(f"R{r}: 写 focus 和 leverage，说明成功后能解决哪笔主要损失或哪项必要依赖")
            continue
        if r not in finished:
            label = "暂停，候选" if row.get("phase") == "paused" else "选题"
            report.append(f"R{r} {label} {focus}。{why}")
            if len(minor) >= 3 and focus == "peripheral":
                errors.append(f"R{r}: 已连续三轮主做外围。把精力转回决定项或必要步骤，"
                              "可沿用原方法。用 in_progress 补记实际选择。")
            continue
        if focus == "peripheral":
            minor.append(r)
        else:
            if len(minor) >= 3:
                report.append(f"R{r} 已从连续 {len(minor)} 轮外围工作回到重点。{why}")
            minor.clear()
    # Expose the actual work, including the carry-in rounds, even when the
    # author marks every round core. Labels cannot establish priority.
    recent.update(finished)
    for r in sorted(recent)[-3:]:
        row = recent[r]
        result = row.get("result") or row.get("claim") or row.get("record", "")
        change = row.get("main_gap_change", "")
        report.append(f"R{r} {str(result)[:120]} {str(change)[:120]}")
    report.append("先从结论倒推最短的可信解释，再比较上轮建议。即使上面各步全部成功，"
                  "整体还可能怎样失败？根据实际工作重审分类。若连续三轮在清边角，主动回到决定项。")
    report.append(f"{cfg['step']} 按已完成记录连续以外围为主 {len(minor)} 轮。主项攻关不限轮数。")
    if len(minor) >= 3 and not any(e.get("focus") in ("core", "essential") for e in active.values()):
        warns.append(f"R{minor[-3]} 起最近三轮以外围为主。下一轮优先攻决定项或必要步骤。"
                     "保留有效方法，无须等待用户。")


def check_log(gate, entries, research_dir=None, *, history=None, review=None):
    errors, warns = [], []
    ranked = {g["id"]: g for g in gate.get("ranked", [])}
    top = gate["ranked"][0]
    step_ids = {s["id"] for s in top.get("plan_steps", []) if "id" in s}
    limits = {**DEFAULT_LIMITS, **gate.get("loop_limits", {})}
    dnd = gate.get("do_not_do", [])

    history = [] if history is None else history
    loops = LoopState(top["id"], limits, history)
    diag_count = {}
    seen_records = set()
    for n, e in enumerate(entries, 1):
        errors_before = len(errors)
        tag = f"log line {n} ({e.get('record', '?')})"
        seen_records.add(e.get("record"))
        kind = e.get("kind")
        if kind not in KINDS:
            errors.append(f"{tag}: unknown kind {kind!r}")
            continue
        for f in KINDS[kind]:
            if not e.get(f):
                errors.append(f"{tag}: kind {kind} requires non-empty '{f}'")
        g = e.get("gate")
        if kind != "off_gate" and g not in ranked:
            errors.append(f"{tag}: gate {g!r} is not in current_gate.ranked")
        elif g in ranked:
            mode = ranked[g].get("mode", "research")
            if mode == "parked":
                errors.append(f"{tag}: gate {g} is parked; no work allowed")
            if mode == "run_only" and kind not in ("run_only", "honest_stuck"):
                errors.append(f"{tag}: gate {g} is run_only; kind {kind} not allowed")
            if kind == "run_only" and mode != "run_only":
                errors.append(f"{tag}: kind run_only used on non-run_only gate {g}")
        if kind in ("gate_step", "blocker_removed"):
            if g != top["id"]:
                errors.append(f"{tag}: {kind} must target rank-1 gate {top['id']}")
            elif e.get("plan_step") not in step_ids:
                errors.append(
                    f"{tag}: plan_step {e.get('plan_step')!r} is not in rank-1 plan_steps"
                )

        phase = e.get("phase", "completed")  # legacy logs had no phase
        completed = phase == "completed"
        if not (completed or phase in ("started", "in_progress", "paused")
                or (isinstance(phase, str) and phase.startswith("interrupted"))):
            errors.append(f"{tag}: unknown phase {phase!r}; no completion credit")
        for field, text_key in (("user_resume", "instruction"),
                                ("user_input_received", "answer")):
            if field in e:
                event = e[field]
                if (not isinstance(event, dict) or not isinstance(event.get(text_key), str)
                        or not event[text_key].strip()):
                    errors.append(f"{tag}: {field} requires non-empty user '{text_key}'")

        text = " ".join(str(e.get(k, "")) for k in ("claim", "plan_step", "used_at"))
        for item in dnd:
            for pat in item.get("patterns", []):
                if re.search(pat, text, re.IGNORECASE):
                    warns.append(f"{tag}: claim matches do_not_do {item['id']} ({pat!r})")
                    break

        # Invalid records never earn progress/reset credit. Ordinary user_request
        # text, a run-only job or a start declaration is not a research outcome.
        if len(errors) != errors_before:
            continue
        valid_advance = g == top["id"] and (
            kind == "plan" or (kind in ADVANCING and e.get("plan_step") in step_ids))
        if completed and kind not in ("off_gate", "run_only") and g == top["id"]:
            loops.complete(kind, e.get("plan_step") in step_ids, valid_advance, tag)
        if completed and kind == "diagnostic":
            a = str(e.get("anomaly"))
            diag_count[a] = diag_count.get(a, 0) + 1
            if diag_count[a] > limits["max_diagnostic_rounds_per_anomaly"]:
                errors.append(
                    f"{tag}: anomaly {a!r} diagnosed {diag_count[a]} times "
                    f"(limit {limits['max_diagnostic_rounds_per_anomaly']}); record as "
                    "unresolved and stop"
                )

    check_mainline_review(gate, entries, errors, warns, review if review is not None else [])

    for key in loops.count:
        alert = loops.alert(key)
        if alert:
            (errors if alert[0] == "ERROR" else warns).append(alert[1])

    if not step_ids and not any(e.get("kind") == "plan" for e in entries[-1:]):
        warns.append(f"rank-1 gate {top['id']} has no plan_steps: the next round must be kind 'plan'")

    start = gate.get("log_start_round")
    if research_dir is not None and start is not None:
        for p in sorted(Path(research_dir).glob("ROUND*.md")):
            m = ROUND_RE.match(p.name)
            if m and int(m.group(1)) >= start and p.name not in seen_records:
                errors.append(f"{p.name} has no GATE_LOG.jsonl entry")
    return errors, warns


def load_log(path):
    entries = []
    if path.exists():
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                entries.append(json.loads(line))
    return entries


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    rdir = Path(argv[1])
    log = Path(argv[argv.index("--log") + 1]) if "--log" in argv else rdir / "GATE_LOG.jsonl"
    status = json.loads((rdir / "GOAL_STATUS.json").read_text(encoding="utf-8"))
    errors, warns, gate = check_gate_block(status)
    history, review = [], []
    if gate is not None and not errors:
        e2, w2 = check_log(gate, load_log(log), None if "--log" in argv else rdir,
                         history=history, review=review)
        errors += e2
        warns += w2
    for item in history:
        print("HISTORY", item)
    for item in review:
        print("MAINLINE", item)
    for w in warns:
        print("WARN ", w)
    for e in errors:
        print("ERROR", e)
    if gate and gate.get("ranked"):
        top = gate["ranked"][0]
        print(f"current gate: {top['id']} {top.get('name', '')}")
    print(f"{len(errors)} error(s), {len(warns)} warning(s), {len(history)} resolved historical alert(s)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
