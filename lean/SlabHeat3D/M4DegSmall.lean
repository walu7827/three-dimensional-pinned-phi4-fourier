import SlabHeat3D.M4DiagNegl

/-!
# M4: the smallness conditions at degree `O(mStar n)`

The comparisons used in le:gr-identities (`diag_q`, `diagonal_star_comparison`) need
`ε·e^{C(k+4)^4}≤1/10` and produce `ρ=e^{C(k+4)^4}`. Along slabs with `k+4≤A(mStar n+1)`,
`e^{C(k+4)^4}` is coarse (`coarse_deg_exp`) and so `ε·e^{C(k+4)^4}→0` for negligible `ε`
(`eventually_small`).
-/

namespace SlabHeat3D.EulerSum
open Filter
noncomputable section

variable (nS : ℕ → ℕ)

/-- **`e^{C(k+4)^4}` is coarse at degree `O(mStar n)`.** -/
theorem coarse_deg_exp (hn : Tendsto nS atTop atTop) (kS : ℕ → ℕ) {A C : ℝ} (hC : 0 ≤ C)
    (hk : ∀ᶠ j in atTop,(kS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1)) :
    Coarse nS (fun j => Real.exp (C*((kS j:ℝ)+4)^4)) := by
  refine (coarse_mStar_exp nS hn (C:=C*A^4) (by positivity)).mono ?_
  filter_upwards [hk] with j hj
  rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ?_
  have h4 := pow_le_pow_left₀ (by positivity) hj 4
  rw [mul_pow] at h4
  have := mul_le_mul_of_nonneg_left h4 hC
  linarith

/-- A negligible quantity is eventually below any `η>0`. -/
theorem negl_eventually_le (hn : Tendsto nS atTop atTop) {f : ℕ → ℝ} (hf : Negl nS f) {η : ℝ} (hη : 0<η) :
    ∀ᶠ j in atTop,|f j| ≤ η := by
  have := (hf.tendsto hn).abs
  rw [abs_zero] at this
  exact (this.eventually (ge_mem_nhds hη))

/-- **`ε e^{C(k+4)^4}≤η` eventually.** -/
theorem eventually_small (hn : Tendsto nS atTop atTop) (kS : ℕ → ℕ) {A C : ℝ} (hC : 0 ≤ C)
    (hk : ∀ᶠ j in atTop,(kS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1)) (εS : ℕ → ℝ) (hε : Negl nS εS)
    {η : ℝ} (hη : 0<η) :
    ∀ᶠ j in atTop,εS j*Real.exp (C*((kS j:ℝ)+4)^4) ≤ η := by
  filter_upwards [negl_eventually_le nS hn (hε.mul_coarse hn (coarse_deg_exp nS hn kS hC hk)) hη] with j hj
  exact (le_abs_self _).trans hj

/-- Monotonicity in the degree offset: `(k+a)^4≤(k+4)^4` for `a≤4`. -/
theorem exp_deg_mono {C : ℝ} (hC : 0 ≤ C) (k a : ℕ) (ha : a ≤ 4) :
    Real.exp (C*((k+a:ℕ):ℝ)^4) ≤ Real.exp (C*((k:ℝ)+4)^4) := by
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 4) hC)
  have : (a:ℝ) ≤ 4 := by exact_mod_cast ha
  push_cast; linarith

end
end SlabHeat3D.EulerSum
