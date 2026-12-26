import SlabHeat3D.M4DampRead

/-!
# M4: the artificial damping summed over the levels

The artificial damping of level `i` is read pointwise as `A_i\,|s_i|\,g_i(r)` with
`g_i=‖\sqrt{j!}Z_i‖` (`damp_read_le`). The penalties vanish through `i=k` and are
`s_{k+h}=s_*(h)` beyond it; `damp_levels` bounds `s_*(h)\int g_{k+h}`. `damp_total` integrates
and sums: `\int_0^B∑_{i\le k+H}A_i|s_i|g_i\le∑_{h=1}^HA_{k+h}\,R_h`, with `R_h` the right side
of `damp_levels` (directional.tex, pr:dir-energy).
-/

namespace SlabHeat3D.FiniteMin
open Finset MeasureTheory intervalIntegral

/-- The right side of `damp_levels` at level `h`. -/
noncomputable def dampR (j : ℕ → ℝ) (C e B l0 : ℝ) (h : ℕ) : ℝ :=
  Real.sqrt (2*B*j h)*(Real.sqrt (2*C)^(h-1)*Real.exp (5/2-(3/2)*(7/5:ℝ)^(h-1))*Real.sqrt l0+
    Real.exp ((7/5:ℝ)^(h-1))*(h*(max 1 (Real.sqrt (2*C)))^h*Real.sqrt e))

/-- **The artificial damping summed over the levels.** -/
theorem damp_total {j : ℕ → ℝ} {C δ e B : ℝ} {k H : ℕ} (hC : 0 ≤ C) (hδ1 : δ ≤ 1) (he : 0 ≤ e)
    (hB : 0 ≤ B) {ℓ : ℕ → ℝ} (sc : ℕ → ℝ) (A : ℕ → ℝ) (hA : ∀ i,0 ≤ A i) (g : ℕ → ℝ → ℝ)
    (hg : ∀ i,Continuous (g i)) (hg0 : ∀ i u,0 ≤ g i u)
    (hsc0 : ∀ i ≤ k,sc i=0) (hsc : ∀ h,1 ≤ h → h ≤ H → sc (k+h)=penS j h)
    (hj : ∀ h,1 ≤ h → h ≤ H → 0 < j h) (hℓ : ∀ h,0 ≤ ℓ h)
    (hrec : ∀ h,1 ≤ h → h ≤ H → penS j h*(∫ u in (0)..B,g (k+h) u^2)+(1-δ)*ℓ h ≤ (1+δ)*ℓ (h-1)+e)
    (hL : ∀ h,1 ≤ h → h ≤ H → ℓ h ≤ C*j h*(∫ u in (0)..B,g (k+h) u^2)) :
    ∫ u in (0)..B,∑ i ∈ range (k+H+1),A i*(|sc i| * g i u) ≤
      ∑ x ∈ range H,A (k+(x+1))*dampR j C e B (ℓ 0) (x+1) := by
  have hint : ∀ i,IntervalIntegrable (fun u => A i*(|sc i| * g i u)) volume 0 B := fun i =>
    ((continuous_const.mul (continuous_const.mul (hg i))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_finset_sum fun i _ => hint i]
  rw [show k+H+1=(k+1)+H by ring,Finset.sum_range_add]
  have h0 : ∑ x ∈ range (k+1),∫ u in (0)..B,A x*(|sc x| * g x u)=0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [hsc0 i (by simpa [Nat.lt_succ_iff] using hi)]; simp
  rw [h0,zero_add]
  have hd := damp_levels (g:=fun h => g (k+h)) hC hδ1 he hB (fun h => hg _) (fun h u => hg0 _ u) hj hℓ hrec hL
  refine Finset.sum_le_sum fun x hx => ?_
  have hx' : x+1 ≤ H := by simpa using hx
  have e1 : k+1+x=k+(x+1) := by ring
  rw [e1,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    hsc (x+1) (by omega) hx']
  have hp : 0 ≤ penS j (x+1) := by
    unfold penS; exact mul_nonneg (hj (x+1) (by omega) hx').le (Real.exp_pos _).le
  rw [abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (hd (x+1) (by omega) hx') (hA _)

end SlabHeat3D.FiniteMin
