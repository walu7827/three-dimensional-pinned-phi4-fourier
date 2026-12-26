import SlabHeat3D.M4LevelRemNegl

/-!
# M4: the endpoint errors of the interval step are negligible

`slab_ends` (le:dir-ends) compares the weight at the two ends of an interval with `(1\pm κτ/4)^j`, up to
`j3^jK(‖Z‖‖𝖢_jZ‖+‖𝖢_jZ‖^2)`. Along the recursion `\sqrt n‖𝖢_jZ‖\le G` with `G` coarse (`rec_slab_F`), so
with `‖Z‖\le F` the error is at most `endErrB=j3^jK(F G/\sqrt n+G^2/n)` (`end_le`), which is negligible
for `j=2i+4`, `i+4\le A(m_*+1)` (`negl_endErrB`): the factor `3^j` multiplies only `n^{-1/2}`.
These are the inputs `A_1,A_0` of `interval_energy`.
-/

namespace SlabHeat3D
open Filter Topology EulerSum

/-- The endpoint error bound. -/
noncomputable def endErrB (j : ℕ) (n : ℕ) (K F G : ℝ) : ℝ := j*3^j*(K*(F*(G/Real.sqrt n)+(G/Real.sqrt n)^2))

theorem end_le {j n : ℕ} {K F G x y : ℝ} (hK : 0 ≤ K) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ F)
    (hy : y ≤ G/Real.sqrt n) :
    j*3^j*(K*(x*y+y^2)) ≤ endErrB j n K F G := by
  unfold endErrB
  have h1 : x*y ≤ F*(G/Real.sqrt n) := mul_le_mul hx hy hy0 (hx0.trans hx)
  have h2 : y^2 ≤ (G/Real.sqrt n)^2 := pow_le_pow_left₀ hy0 hy 2
  have : K*(x*y+y^2) ≤ K*(F*(G/Real.sqrt n)+(G/Real.sqrt n)^2) := mul_le_mul_of_nonneg_left (by linarith) hK
  exact mul_le_mul_of_nonneg_left this (by positivity)

variable {nS : ℕ → ℕ}

theorem negl_inv_sqrt (hn : Tendsto nS atTop atTop) : Negl nS (fun k => 1/Real.sqrt (nS k)) := by
  refine (negl_rpow (nS:=nS) (1/2) (by norm_num)).mono ?_
  filter_upwards [npos_eventually hn] with k hk
  have h0 : (0:ℝ) < nS k := by linarith
  rw [Real.sqrt_eq_rpow,one_div,← Real.rpow_neg h0.le]

/-- **The endpoint errors are negligible.** -/
theorem negl_endErrB (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) {A K : ℝ}
    (hk : ∀ᶠ k in atTop,(iS k:ℝ)+4 ≤ A*((mStar (nS k):ℝ)+1)) {FS GS : ℕ → ℝ}
    (hK : 0 ≤ K) (hF0 : ∀ k,0 ≤ FS k) (hG0 : ∀ k,0 ≤ GS k) (hF : Coarse nS FS) (hG : Coarse nS GS) :
    Negl nS (fun k => endErrB (2*iS k+4) (nS k) K (FS k) (GS k)) := by
  have hc3 : Coarse nS (fun k => (3:ℝ)^(2*iS k+4)) := coarse_wpow hn iS (by norm_num) 4 hk
  have hjj : Coarse nS (fun k => ((2*iS k+4:ℕ):ℝ)) := by
    refine (coarse_wpow hn iS (σ:=2) (by norm_num) 4 hk).mono (Eventually.of_forall fun k => ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.lt_two_pow_self).le
  have hs := negl_inv_sqrt hn
  have X : Coarse nS (fun k => ((2*iS k+4:ℕ):ℝ)*3^(2*iS k+4)*K*(FS k*GS k+GS k^2)) :=
    ((hjj.mul hn hc3).mul hn (Coarse.const hn K)).mul hn ((hF.mul hn hG).add hn (hG.pow hn 2))
  refine (hs.mul_coarse hn X).mono ?_
  filter_upwards [npos_eventually hn] with k hk
  have h0 : (0:ℝ) < nS k := by linarith
  have hs1 : 1 ≤ Real.sqrt (nS k) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (show 1 ≤ nS k by exact_mod_cast hk)
  have hsq : Real.sqrt (nS k)^2=nS k := Real.sq_sqrt h0.le
  have hs0 : 0<Real.sqrt (nS k) := by linarith
  have hpos : 0 ≤ endErrB (2*iS k+4) (nS k) K (FS k) (GS k) := by
    unfold endErrB; have := hF0 k; have := hG0 k; positivity
  have hX0 : 0 ≤ ((2*iS k+4:ℕ):ℝ)*3^(2*iS k+4)*K*(FS k*GS k+GS k^2) := by
    have := hF0 k; have := hG0 k; positivity
  rw [abs_of_nonneg hpos,abs_of_nonneg (mul_nonneg (by positivity) hX0)]
  unfold endErrB
  have hq : (GS k/Real.sqrt (nS k))^2 ≤ GS k^2/Real.sqrt (nS k) := by
    rw [div_pow,hsq]
    have : Real.sqrt (nS k) ≤ nS k := by nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) hs0 this
  have e : 1/Real.sqrt (nS k)*(((2*iS k+4:ℕ):ℝ)*3^(2*iS k+4)*K*(FS k*GS k+GS k^2))=
      ((2*iS k+4:ℕ):ℝ)*3^(2*iS k+4)*(K*(FS k*(GS k/Real.sqrt (nS k))+GS k^2/Real.sqrt (nS k))) := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hK) (by positivity)

end SlabHeat3D
