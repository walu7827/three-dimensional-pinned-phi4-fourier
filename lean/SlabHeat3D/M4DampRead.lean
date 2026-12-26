import SlabHeat3D.M4DirPenalty
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# M4: the artificial damping read in the read-back

technical.tex lists the artificial damping among the uncancelled terms of the read-back; its cost is
the last bound of pr:dir-energy: "passing to `s_{k+h}\int\|Z_{k+h}\|` costs a further
`C\sqrt{B_*s_{k+h}}`". The passage is Cauchy–Schwarz in time, `\int_0^B g\le\sqrt{B\int_0^Bg^2}`
(`integral_sq_le`), after which `penalty_levels` bounds `s_h\sqrt{Bv_h}` (`damp_levels`).
-/

namespace SlabHeat3D.FiniteMin
open Finset MeasureTheory intervalIntegral

/-- Cauchy–Schwarz in time: `(\int_0^Bg)^2\le B\int_0^Bg^2`. -/
theorem integral_sq_le {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hB : 0 ≤ B) :
    (∫ u in (0)..B,g u)^2 ≤ B*∫ u in (0)..B,g u^2 := by
  rcases eq_or_lt_of_le hB with h0|hB0
  · subst h0; simp
  set a := (∫ u in (0)..B,g u)/B
  have hi : ∀ f : ℝ → ℝ,Continuous f → IntervalIntegrable f volume 0 B := fun f hf =>
    hf.intervalIntegrable _ _
  have h0 : 0 ≤ ∫ u in (0)..B,(g u-a)^2 :=
    intervalIntegral.integral_nonneg hB fun u _ => sq_nonneg _
  have e : ∫ u in (0)..B,(g u-a)^2=(∫ u in (0)..B,g u^2)-2*a*(∫ u in (0)..B,g u)+a^2*B := by
    have : ∀ u,(g u-a)^2=(g u^2-(2*a)*g u)+a^2 := fun u => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add ((hi _ (hg.pow 2)).sub ((hi _ hg).const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub (hi _ (hg.pow 2)) ((hi _ hg).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    ring
  rw [e] at h0
  have ha : a*B=∫ u in (0)..B,g u := div_mul_cancel₀ _ hB0.ne'
  rw [← ha] at h0 ⊢
  have h1 : a^2*B ≤ ∫ u in (0)..B,g u^2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hB0.le
  nlinarith

theorem integral_le_sqrt {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ u,0 ≤ g u) {B : ℝ} (hB : 0 ≤ B) :
    ∫ u in (0)..B,g u ≤ Real.sqrt (B*∫ u in (0)..B,g u^2) := by
  have h0 : 0 ≤ ∫ u in (0)..B,g u := intervalIntegral.integral_nonneg hB fun u _ => hg0 u
  rw [← Real.sqrt_sq h0]
  exact Real.sqrt_le_sqrt (integral_sq_le hg hB)

/-- **The damping of the penalized levels.** Under the two inequalities of le:gr-sum on levels
`1≤h≤H`, with `v_h=\int_0^Bg_h^2`: `s_h\int_0^Bg_h` is bounded as in `penalty_levels`. -/
theorem damp_levels {j : ℕ → ℝ} {C δ e B : ℝ} {H : ℕ} (hC : 0 ≤ C) (hδ1 : δ ≤ 1) (he : 0 ≤ e)
    (hB : 0 ≤ B) {ℓ : ℕ → ℝ} (g : ℕ → ℝ → ℝ) (hg : ∀ h,Continuous (g h)) (hg0 : ∀ h u,0 ≤ g h u)
    (hj : ∀ h,1 ≤ h → h ≤ H → 0 < j h) (hℓ : ∀ h,0 ≤ ℓ h)
    (hrec : ∀ h,1 ≤ h → h ≤ H → penS j h*(∫ u in (0)..B,g h u^2)+(1-δ)*ℓ h ≤ (1+δ)*ℓ (h-1)+e)
    (hL : ∀ h,1 ≤ h → h ≤ H → ℓ h ≤ C*j h*(∫ u in (0)..B,g h u^2)) :
    ∀ h,1 ≤ h → h ≤ H → penS j h*∫ u in (0)..B,g h u ≤ Real.sqrt (2*B*j h)*
      (Real.sqrt (2*C)^(h-1)*Real.exp (5/2-(3/2)*(7/5:ℝ)^(h-1))*Real.sqrt (ℓ 0)+
        Real.exp ((7/5:ℝ)^(h-1))*(h*(max 1 (Real.sqrt (2*C)))^h*Real.sqrt e)) := by
  intro h h1 hH
  have hp := penalty_levels (j:=j) (v:=fun h => ∫ u in (0)..B,g h u^2) hC hδ1 he hB hj hℓ hrec hL h h1 hH
  have hs : 0 ≤ penS j h := by
    unfold penS; have := hj h h1 hH; positivity
  refine le_trans ?_ hp
  exact mul_le_mul_of_nonneg_left (integral_le_sqrt (hg h) (hg0 h) hB) hs

end SlabHeat3D.FiniteMin
