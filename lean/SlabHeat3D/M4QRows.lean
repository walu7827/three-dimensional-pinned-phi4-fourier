import SlabHeat3D.M4QLocal
import SlabHeat3D.Sep194Rows

/-!
# M4: quantitative approximation of a prescribed row by physical rows

Quantitative form of the R22 step `rows194` ("Approximate a prescribed energy row by a finite
combination of physical rows"): instead of an existence statement for each accuracy, the row
`pick A b` is approximated by `oldRow192 U L` with `L` the cut product `pick((A_r)(chart_r))`,
`r+r`-near, with explicit error `(1+1/ν)(δ_A‖chart‖+(‖A‖+δ_A)δ_c)` from the two truncation errors
(`rows_q`). With `trunc_coord`, `drift_trunc`, `root_trunc` these errors are `e^{-cr}`.
-/

namespace SlabHeat3D
open Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

include p a s in
/-- **Quantitative `rows194`.** -/
theorem rows_q (A Ar Cr : Matrix J J ℝ) {r : ℕ} (nA : near192 site192 site192 r Ar)
    (nC : near192 site192 site192 r Cr) {cA δA δC : ℝ} (hA : ‖A‖ ≤ cA) (eA : ‖A-Ar‖ ≤ δA)
    (eC : ‖shortChart U-Cr‖ ≤ δC) (b : Bool) :
    near192 id site192 (r+r) (pick194 (Ar*Cr) b) ∧
      ‖pick194 A b-oldRow192 U (pick194 (Ar*Cr) b)‖ ≤
        (δA*forwardCost ν 1+(cA+δA)*δC)*(1+1/ν) := by
  refine ⟨pick_near194 (near_product192 nA nC) b,?_⟩
  refine (error194 p a s A (Ar*Cr) b).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have e : A*shortChart U-Ar*Cr=(A-Ar)*shortChart U+Ar*(shortChart U-Cr) := by
    rw [sub_mul,mul_sub]; abel
  rw [e]
  have hAr : ‖Ar‖ ≤ cA+δA := by
    have := norm_sub_le A (A-Ar); rw [sub_sub_cancel] at this; linarith
  refine (norm_add_le _ _).trans (add_le_add ((l2_opNorm_mul _ _).trans ?_) ((l2_opNorm_mul _ _).trans ?_))
  · exact mul_le_mul eA (chart_norm192 p a s) (norm_nonneg _) ((norm_nonneg _).trans eA)
  · exact mul_le_mul hAr eC (norm_nonneg _) ((norm_nonneg _).trans hAr)

/-- **The chart cut at `r` steps.** -/
theorem chart_trunc :
    ∃ t>0,∃ L>0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4) (r : ℕ),
      ‖shortChart (hartreeEnergyRoot n M p zero_le_one a s)-cutJ (shortChart (hartreeEnergyRoot n M p zero_le_one a s)) r‖ ≤
        L*Real.exp (-t*r/2)*(2*(2*(1+1/(t/2)))^3) := by
  obtain ⟨t,ht,L,hL,h⟩ := EulerSum.roots_decay215 p
  refine ⟨t,ht,L,hL,fun n M _ ε a s r => trunc_coord _ ht hL.le ?_ r⟩
  intro x y hxy
  rw [short_chart_entry]
  cases x with
  | inl i => cases y with
    | inl k => simpa [chartEntry,coordDist,coordSite] using (h n M a s i k).1
    | inr k => simp only [chartEntry,abs_zero]; exact mul_nonneg hL.le (Real.exp_pos _).le
  | inr i => cases y with
    | inl k => simp only [chartEntry,abs_zero]; exact mul_nonneg hL.le (Real.exp_pos _).le
    | inr k =>
      have hne : i ≠ k := by
        rintro rfl; simp [coordDist,coordSite,slab_distance_self] at hxy
      simp only [chartEntry,Matrix.one_apply_ne hne,if_neg hne,abs_zero]
      exact mul_nonneg hL.le (Real.exp_pos _).le

end

end SlabHeat3D
