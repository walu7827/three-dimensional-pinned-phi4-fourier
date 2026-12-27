import unittest

from check_gate import check_log


def row(r, focus="core", phase="completed", **fields):
    return dict(gate="L3.2", plan_step="P3", kind="gate_step", round=r,
                phase=phase, focus=focus, leverage="Estimate total loss", **fields)


class PriorityReview(unittest.TestCase):
    def setUp(self):
        self.gate = dict(ranked=[dict(rank=1, id="L3.2", plan_steps=[dict(id="P3")])],
                         mainline_review=dict(step="P3", from_round=1))
        self.small = [row(i, "peripheral") for i in range(1, 4)]

    def check(self, entries):
        return check_log(self.gate, entries)

    def test_same_hard_method_can_fail_indefinitely(self):
        entries = [dict(row(i), kind="honest_stuck", tried="same method",
                        obstruction="open", needs="bound", main_gap_change="无进展")
                   for i in range(1, 51)]
        self.assertEqual(self.check(entries), ([], []))

    def test_even_successful_minor_work_prompts_refocus(self):
        self.assertEqual(self.check(self.small[:2]), ([], []))
        errors, warnings = self.check(self.small)
        self.assertFalse(errors)
        self.assertIn("外围", warnings[0])
        errors, _ = self.check(self.small + [row(4, "peripheral", "started")])
        self.assertTrue(any("决定项" in x for x in errors))

    def test_same_method_can_refocus_without_erasing_history(self):
        for focus in ("essential", "core"):
            log = self.small + [row(4, "peripheral", "started"),
                                row(4, focus, "in_progress")]
            self.assertEqual(self.check(log), ([], []))
            self.assertEqual(self.check(log + [row(4, focus), row(5, "peripheral")]), ([], []))

    def test_actual_work_overrides_intent_and_can_be_reported(self):
        log = self.small[:2] + [row(3, "core", "started"), row(3, "peripheral")]
        errors, warnings = self.check(log)
        self.assertFalse(errors)
        self.assertTrue(warnings)
        # A fourth actual drift must also be reportable.
        self.assertFalse(self.check(log + [row(4, "peripheral")])[0])

    def test_interruption_does_not_reset_and_no_double_count(self):
        log = self.small[:2] + [row(3, "core", "started"), row(3, "core", "interrupted"),
                                row(3, "peripheral", "started")]
        self.assertEqual(self.check(log), ([], []))
        self.assertTrue(self.check(log + [row(3, "peripheral")])[1])

    def test_carried_rounds_and_inheritance(self):
        self.gate["mainline_review"].update(from_round=547, previous_rounds=[544, 545, 546])
        end = row(547)
        del end["focus"], end["leverage"]
        self.assertTrue(self.check([row(546)])[1])
        self.assertEqual(self.check([row(547, phase="started"), end]), ([], []))

    def test_review_shows_last_three_actual_results_even_when_all_claim_core(self):
        self.gate["mainline_review"].update(from_round=3, previous_rounds=[1, 2])
        entries = [row(i, result=f"actual-work-{i}") for i in range(1, 5)]
        report = []
        self.assertEqual(check_log(self.gate, entries, review=report), ([], []))
        text = " ".join(report)
        self.assertNotIn("actual-work-1", text)
        for i in (2, 3, 4):
            self.assertIn(f"actual-work-{i}", text)

    def test_slab_history_display_does_not_reclassify_legacy_rounds(self):
        self.gate["mainline_review"].update(from_round=154)
        log = [dict(gate="L3.2", plan_step="P3", kind="gate_step",
                    record=f"ROUND{r}_PAPER.md", claim=f"work-{r}") for r in range(150, 155)]
        log[-1]["phase"] = "started"
        log.append(dict(log[-1], phase="paused", focus="core", leverage="compare total"))
        report = []
        self.assertEqual(check_log(self.gate, log, review=report), ([], []))
        text = " ".join(report)
        self.assertIn("暂停", text)
        self.assertNotIn("work-150", text)
        for r in (151, 152, 153):
            self.assertIn(f"work-{r}", text)
        self.assertIn("外围为主 0 轮", text)

    def test_slab_filenames_enforce_priority_on_resume(self):
        log = [dict(gate="L3.2", plan_step="P3", kind="gate_step",
                    record=f"ROUND{r}_PAPER.md", claim="local", focus="peripheral",
                    leverage="remove one family") for r in range(154, 158)]
        log[-1]["phase"] = "started"
        self.assertTrue(self.check(log)[0])
        log.append(dict(log[-1], phase="in_progress", focus="core", leverage="compare total"))
        self.assertEqual(self.check(log), ([], []))

    def test_missing_explanation_and_unconfigured_projects(self):
        e = dict(row(1), leverage=" ")
        self.assertTrue(self.check([e])[0])
        del self.gate["mainline_review"]
        self.assertEqual(self.check([e]), ([], []))


if __name__ == "__main__":
    unittest.main()
