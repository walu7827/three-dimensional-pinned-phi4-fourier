import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import check_gate as cg



SYNTH = {
    "log_start_round": 1,
    "ranked": [
        {"rank": 1, "id": "G1", "mode": "research", "name": "main", "done_when": "x", "plan_steps": []},
        {"rank": 2, "id": "G2", "mode": "run_only", "name": "frozen run", "done_when": "y"},
        {"rank": 3, "id": "G3", "mode": "parked", "name": "later", "done_when": "z"},
    ],
    "do_not_do": [{"id": "DN1", "what": "bounds", "source": "test", "patterns": ["upper bound"]}],
    "loop_limits": {"max_rounds_without_gate_progress": 2, "max_diagnostic_rounds_per_anomaly": 2},
}


def gate(plan=("S1", "S2", "S3")):
    g = json.loads(json.dumps(SYNTH))
    g["ranked"][0]["plan_steps"] = [{"id": s, "step": s} for s in plan]
    return {"current_gate": g}, g


class GateBlock(unittest.TestCase):
    def test_synthetic_status_is_well_formed(self):
        status, _ = gate()
        errors, warns, g = cg.check_gate_block(status)
        self.assertEqual(errors, [])
        self.assertEqual(next(iter(status)), "current_gate")

    def test_rejects_too_many_gates(self):
        status, g = gate()
        g["ranked"] = g["ranked"] * 2
        errors, _, _ = cg.check_gate_block({"current_gate": g})
        self.assertTrue(any("1-3 items" in e for e in errors))


class Rules(unittest.TestCase):
    def setUp(self):
        _, self.g = gate()

    def test_do_not_do_flagged(self):
        _, warns = cg.check_log(self.g, [{"record": "R1", "gate": "G1", "kind": "gate_step",
                                          "plan_step": "S1", "claim": "a new upper bound"}])
        self.assertTrue(any("DN1" in w for w in warns))

    def test_empty_plan_forces_plan_round(self):
        g = json.loads(json.dumps(SYNTH))
        _, warns = cg.check_log(g, [])
        self.assertTrue(any("must be kind 'plan'" in w for w in warns))

    def run_log(self, entries):
        return cg.check_log(self.g, entries)

    def test_honest_stuck_requires_report(self):
        errors, _ = self.run_log([{"record": "R1", "gate": "G1", "kind": "honest_stuck"}])
        self.assertEqual(sum("requires non-empty" in e for e in errors), 3)

    def test_run_only_gate_rejects_new_diagnostics(self):
        errors, _ = self.run_log([{"record": "R1", "gate": "G2", "kind": "diagnostic", "anomaly": "a"}])
        self.assertTrue(any("run_only" in e for e in errors))

    def test_parked_gate_rejected(self):
        errors, _ = self.run_log([{"record": "R1", "gate": "G3", "kind": "plan"}])
        self.assertTrue(any("parked" in e for e in errors))

    def test_off_gate_needs_user_words(self):
        errors, _ = self.run_log([{"record": "R1", "kind": "off_gate"}])
        self.assertTrue(any("user_request" in e for e in errors))
        errors, _ = self.run_log([{"record": "R1", "kind": "off_gate", "user_request": "请先做X"}])
        self.assertEqual(errors, [])

    def test_run_only_does_not_reset_drift_counter(self):
        d = {"gate": "G1", "kind": "diagnostic"}
        entries = [dict(d, record="R1", anomaly="a"), {"record": "R2", "gate": "G2", "kind": "run_only"},
                   dict(d, record="R3", anomaly="b"), dict(d, record="R4", anomaly="c")]
        errors, _ = self.run_log(entries)
        self.assertTrue(any("(R4)" in e and "without advancing" in e for e in errors))


class Replay(unittest.TestCase):
    """Synthetic event sequences, independent of any project's current result."""

    def setUp(self):
        _, self.g = gate()

    def run_log(self, entries):
        return cg.check_log(self.g, entries)

    def stuck(self, record, **fields):
        return dict(gate="G1", kind="honest_stuck", record=record, plan_step="S1",
                    tried="actual source", obstruction="estimate", needs="new mechanism",
                    **fields)

    def step(self, **fields):
        return dict(gate="G1", kind="gate_step", record="next", plan_step="S1", **fields)

    def test_repeated_direct_attempts_need_no_user_reply(self):
        for legacy_config in ({}, {"max_consecutive_honest_stuck": 2}):
            with self.subTest(legacy_config=legacy_config):
                self.g["loop_limits"].update(legacy_config)
                history = []
                entries = [self.stuck(str(i)) for i in range(5)]
                result = cg.check_log(self.g, entries, history=history)
                self.assertEqual(result, ([], []))
                self.assertEqual(history, [])

    def test_start_or_interruption_does_not_credit_progress(self):
        entries = [{"gate": "G1", "kind": "diagnostic", "anomaly": str(i)} for i in range(3)]
        for phase in ("started", "in_progress", "paused", "interrupted_by_user"):
            with self.subTest(phase=phase):
                errors, _ = self.run_log(entries + [self.step(phase=phase)])
                self.assertTrue(any("without advancing" in e for e in errors))

    def test_malformed_record_of_user_input_is_rejected(self):
        for value in (None, "continue", {}, {"answer": " "}, {"answer": True}):
            with self.subTest(value=value):
                errors, _ = self.run_log([self.stuck("bad", user_input_received=value)])
                self.assertTrue(any("requires non-empty user" in e for e in errors))

    def test_schema_errors_survive_valid_resume(self):
        errors, _ = self.run_log([{"gate": "G1", "kind": "honest_stuck"},
                                 self.stuck("resume", user_resume={"instruction": "Continue"})])
        self.assertEqual(sum("requires non-empty" in e for e in errors), 3)

    def test_invalid_step_or_phase_cannot_credit_progress(self):
        entries = [{"gate": "G1", "kind": "diagnostic", "anomaly": str(i)} for i in range(3)]
        for fields in ({"plan_step": "unknown"}, {"phase": "typo"}):
            bad = {**self.step(), **fields}
            errors, _ = self.run_log(entries + [bad])
            self.assertTrue(any("without advancing" in e for e in errors))
            self.assertGreater(len(errors), 1)

    def test_direct_failed_attempt_returns_to_rank_one(self):
        history = []
        entries = [{"gate": "G1", "kind": "diagnostic", "anomaly": str(i)} for i in range(3)]
        errors, warns = cg.check_log(self.g, entries + [self.stuck("direct")], history=history)
        self.assertEqual((errors, warns), ([], []))
        self.assertTrue(any("without advancing" in h for h in history))

    def test_stuck_without_valid_step_does_not_claim_return_to_rank_one(self):
        entries = [dict(self.stuck(str(i)), plan_step="unknown") for i in range(3)]
        errors, _ = self.run_log(entries)
        self.assertTrue(any("without advancing" in e for e in errors))

    def test_user_resume_does_not_erase_diagnostic_budget(self):
        entries = [{"gate": "G1", "kind": "diagnostic", "anomaly": "same"} for _ in range(3)]
        entries.append(self.stuck("resume", user_resume={"instruction": "Continue"}))
        errors, _ = self.run_log(entries)
        self.assertTrue(any("diagnosed 3 times" in e for e in errors))

    def test_started_diagnostic_does_not_consume_completed_budget(self):
        entries = [{"gate": "G1", "kind": "diagnostic", "anomaly": "same"} for _ in range(2)]
        entries.append(dict(entries[0], phase="started"))
        errors, _ = self.run_log(entries)
        self.assertEqual(errors, [])

    def test_plans_survive_side_work_but_resolve_after_actual_attempt(self):
        entries = [{"gate": "G1", "kind": "plan"},
                   {"kind": "off_gate", "user_request": "Check sync"},
                   {"gate": "G1", "kind": "plan"}]
        errors, _ = self.run_log(entries)
        self.assertTrue(any("consecutive plan" in e for e in errors))
        history = []
        errors, _ = cg.check_log(self.g, entries + [self.stuck("attempt")], history=history)
        self.assertEqual(errors, [])
        self.assertTrue(any("consecutive plan" in h for h in history))

    def test_cli_distinguishes_current_errors_and_resolved_history(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "GOAL_STATUS.json").write_text(json.dumps({"current_gate": self.g}))
            entries = [{"gate": "G1", "kind": "diagnostic", "anomaly": str(i)} for i in range(3)]
            log = root / "GATE_LOG.jsonl"
            log.write_text("\n".join(map(json.dumps, entries)))
            command = [sys.executable, str(Path(cg.__file__)), str(root)]
            failed = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(failed.returncode, 1)
            entries.extend(self.stuck(str(i)) for i in range(5))
            log.write_text("\n".join(map(json.dumps, entries)))
            passed = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(passed.returncode, 0)
            self.assertIn("HISTORY ERROR", passed.stdout)
            self.assertIn("0 error(s), 0 warning(s)", passed.stdout)


if __name__ == "__main__":
    unittest.main()
