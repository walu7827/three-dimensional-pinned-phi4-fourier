import SlabHeat3D.M4GradeLocB

/-!
# M4: one test grade, all terms bounded

growing.tex, le:gr-identities read by the test: `grade_full` leaves, beside its errors, the four
terms `b_0j!φ(𝒫Z-B_locZ)` (`grade_loc_bound`), `b_0j!φ(𝒫Z_{P_*})` (the last insertion, gr-sum
second line: `‖Z_{i,P_*}‖≤2^{-P_*}√(sup Y)`, `gr_sum_first2`), the selected drift
`3nεj!∑h(E𝖯Z)` (`sel_grade`) and the Gram two-leg term `3ε·nε(j+2)!⟨𝖱h,∑𝖣Z_h⟩`
(`gram_sum_level`). `grade_total` bounds the grade by the sum of the four bounds and the errors.
-/

namespace SlabHeat3D
open Finset

/-- **A grade bounded by its four remaining terms.** -/
theorem grade_total {X L1 L2 S G e : ℝ} (b0 jf : ℝ)
    (h : |X-(b0*jf*L1-b0*jf*L2-S-G)| ≤ e) {B1 B2 BS BG : ℝ}
    (h1 : |L1| ≤ B1) (h2 : |L2| ≤ B2) (hS : |S| ≤ BS) (hG : |G| ≤ BG) :
    |X| ≤ e+|b0*jf| *(B1+B2)+BS+BG := by
  have e1 : X=(X-(b0*jf*L1-b0*jf*L2-S-G))+(b0*jf*(L1-L2)-S-G) := by ring
  have m1 : |b0*jf*(L1-L2)| ≤ |b0*jf| *(B1+B2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
  have t1 := abs_add_le (X-(b0*jf*L1-b0*jf*L2-S-G)) (b0*jf*(L1-L2)-S-G)
  have t2 := abs_sub (b0*jf*(L1-L2)-S) G
  have t3 := abs_sub (b0*jf*(L1-L2)) S
  rw [e1]; linarith

/-- **The last insertion in the test**: `|φ(b_0𝒫Z_{P_*})|` with `‖𝒫Z_{P_*}‖≤p‖Z_{P_*}‖+q` and
`‖Z_{P_*}‖≤2^{-P_*}√Y`. -/
theorem last_ins_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E →L[ℝ] ℝ) {cφ p q Y : ℝ}
    (hφ : ∀ W,|φ W| ≤ cφ*‖W‖) (hc : 0 ≤ cφ) (hp : 0 ≤ p) (Pc : E →L[ℝ] E) (ZP : E)
    (hP : ‖Pc ZP‖ ≤ p*‖ZP‖+q) (P : ℕ) (hZ : ‖ZP‖ ≤ (2:ℝ)^(-(P:ℤ))*Real.sqrt Y) :
    |φ (Pc ZP)| ≤ cφ*(p*((2:ℝ)^(-(P:ℤ))*Real.sqrt Y)+q) :=
  (hφ _).trans (mul_le_mul_of_nonneg_left (hP.trans (by nlinarith)) hc)

end SlabHeat3D
