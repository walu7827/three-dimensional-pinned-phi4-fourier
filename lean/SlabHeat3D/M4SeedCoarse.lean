import SlabHeat3D.M4SlabSizes

/-!
# M4: the level-zero seeds of the test are coarse

For `b_0=nε^2\le\ell_1` the rise seed `x_{00}=|nε|\sqrt{4n^{-1}Q R}\,X_χ‖G‖` equals
`\sqrt{b_0}\sqrt{4QR}\,X_χ‖G‖` and is coarse once `R`, `C` and `X_χ‖G‖` are (`coarse_x00`). The source
`S_0=(nε\,\mathrm{riseL})G` has `X_χ‖S_0‖/\sqrt n\le\sqrt{b_0}\,ρ_1X_χ‖G‖` (`coarse_src_div`).
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set
noncomputable section

variable {nS : ℕ → ℕ}

theorem abs_neps_div (n : ℕ) (hn : 0<n) {ε : ℝ} (hε : 0 ≤ ε) :
    |(n:ℝ)*ε| = Real.sqrt ((n:ℝ)*ε^2)*Real.sqrt n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_of_nonneg (by positivity),← Real.sqrt_mul (by positivity),
    show (n:ℝ)*ε^2*n=((n:ℝ)*ε)^2 by ring,Real.sqrt_sq (by positivity)]

/-- **The rise seed is coarse.** -/
theorem coarse_x00 (hn : Tendsto nS atTop atTop) (ν : ℝ) {ℓ1 : ℝ} (hℓ : 0 ≤ ℓ1)
    (εS CS BS XS GS : ℕ → ℝ) (hε0 : ∀ j,0 ≤ εS j) (hnε : ∀ j,(nS j:ℝ)*εS j^2 ≤ ℓ1)
    (hC0 : ∀ j,0<CS j) (hC : Coarse nS CS) (hB0 : ∀ j,0 ≤ BS j) (hB : Coarse nS BS)
    (hXG : Coarse nS (fun j => XS j*GS j)) :
    Coarse nS (fun j => x00 (nS j) ν (εS j) (CS j) (BS j) (XS j) (GS j)) := by
  have hQ : Coarse nS (fun j => 4*riseQ ν (CS j)*BS j) :=
    ((Coarse.const hn 4).mul hn (((Coarse.const hn (8*(physRowConst ν*physRowConst ν))).mul hn ((Coarse.const hn 13).mul hn
      (coarse_mixed hn ν hC0 hC))).mono (Eventually.of_forall fun j => le_of_eq (by unfold riseQ; ring_nf)))).mul hn hB
  refine (((Coarse.const hn (Real.sqrt ℓ1)).mul hn (Coarse.sqrt' hn hQ)).mul hn hXG).mono ?_
  filter_upwards [npos_eventually hn] with j h1
  have hp : 0 < nS j := by exact_mod_cast (show (0:ℝ) < nS j by linarith)
  have n0 : (0:ℝ) < nS j := by exact_mod_cast hp
  have hQ0 : 0 ≤ riseQ ν (CS j) := by
    unfold riseQ
    exact mul_nonneg (by norm_num) (mul_nonneg (by have := physRowConst_nonneg ν; positivity)
      (mul_nonneg (by norm_num) (EulerSum.mixed_cost_pos (ν:=ν) (hC0 j)).le))
  have e : x00 (nS j) ν (εS j) (CS j) (BS j) (XS j) (GS j) =
      Real.sqrt ((nS j:ℝ)*εS j^2)*Real.sqrt (4*riseQ ν (CS j)*BS j)*(XS j*GS j) := by
    unfold x00
    rw [abs_neps_div _ hp (hε0 j)]
    have : ((((1:ℕ):ℝ)+1)^2*(nS j:ℝ)⁻¹*riseQ ν (CS j))*BS j = (4*riseQ ν (CS j)*BS j)/nS j := by
      push_cast; field_simp; ring
    rw [this,Real.sqrt_div' _ n0.le]
    have : 0 < Real.sqrt (nS j) := Real.sqrt_pos.2 n0
    field_simp
  rw [e,abs_mul _ (XS j*GS j),abs_mul _ (XS j*GS j)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  gcongr
  exact hnε j

/-- **The source of the test over `√n` is coarse.** -/
theorem coarse_src_div (hn : Tendsto nS atTop atTop) (ν : ℝ) {ℓ1 : ℝ}
    (εS XS S0S GS : ℕ → ℝ) (hε0 : ∀ j,0 ≤ εS j) (hnε : ∀ j,(nS j:ℝ)*εS j^2 ≤ ℓ1)
    (hX0 : ∀ j,0 ≤ XS j) (hS : ∀ j,S0S j ≤ |(nS j:ℝ)*εS j| *(raiseCost ν 1*GS j)) (hS00 : ∀ j,0 ≤ S0S j) (hG0 : ∀ j,0 ≤ GS j)
    (hXG : Coarse nS (fun j => XS j*GS j)) :
    Coarse nS (fun j => XS j*S0S j/Real.sqrt (nS j)) := by
  refine ((Coarse.const hn (Real.sqrt ℓ1*raiseCost ν 1)).mul hn hXG).mono ?_
  filter_upwards [npos_eventually hn] with j h1
  have hp : 0 < nS j := by exact_mod_cast (show (0:ℝ) < nS j by linarith)
  have n0 : (0:ℝ) < nS j := by exact_mod_cast hp
  have hs : 0 < Real.sqrt (nS j) := Real.sqrt_pos.2 n0
  have hr : 0 ≤ raiseCost ν 1 := Real.sqrt_nonneg _
  have hG := hG0 j
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (hX0 j) (hS00 j)) hs.le),
    abs_of_nonneg (by have := Real.sqrt_nonneg ℓ1; have := hX0 j; positivity)]
  rw [div_le_iff₀ hs]
  calc XS j*S0S j ≤ XS j*(|(nS j:ℝ)*εS j| *(raiseCost ν 1*GS j)) := mul_le_mul_of_nonneg_left (hS j) (hX0 j)
    _ = Real.sqrt ((nS j:ℝ)*εS j^2)*raiseCost ν 1*(XS j*GS j)*Real.sqrt (nS j) := by
        rw [abs_neps_div _ hp (hε0 j)]; ring
    _ ≤ Real.sqrt ℓ1*raiseCost ν 1*(XS j*GS j)*Real.sqrt (nS j) := by
        have := hX0 j
        gcongr
        exact hnε j

end
end SlabHeat3D
