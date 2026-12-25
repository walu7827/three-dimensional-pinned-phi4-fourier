import Mathlib

/-!
# M4, pr:dir-energy: integrating the energy inequality

directional.tex, proof of pr:dir-energy: "`\mathcal H'(r)+ξ_1\sum_ij_iN^S_i(r)\le Cχ(r)^2+η_*`" holds
for `r` in `(r_0',r_1)` except at the kink `t=r_1-r=T_1` of the weight; integrating over `[r_0',r_1]`
gives `\mathcal H(r_1)-\mathcal H(r_0')\le\int(Cχ^2+η_*-ξ_1\sum j_iN_i)` (`deriv_le_integrate`).
-/

open Set intervalIntegral MeasureTheory

namespace SlabHeat3D.FiniteMin

theorem deriv_le_integrate_Ioo {H H' φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn H (Icc a b))
    (hd : ∀ x ∈ Ioo a b,HasDerivAt H (H' x) x ∧ H' x ≤ φ x) (hφ : IntegrableOn φ (Icc a b)) :
    H b-H a ≤ ∫ y in a..b,φ y :=
  sub_le_integral_of_hasDeriv_right_of_le hab hc (fun x hx => (hd x hx).1.hasDerivWithinAt) hφ
    (fun x hx => (hd x hx).2)

/-- **Integrating a derivative bound with one exceptional point.** -/
theorem deriv_le_integrate {H H' φ : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : ContinuousOn H (Icc a b))
    (hd : ∀ x ∈ Ioo a b,x ≠ c → HasDerivAt H (H' x) x ∧ H' x ≤ φ x) (hφ : Continuous φ) :
    H b-H a ≤ ∫ y in a..b,φ y := by
  by_cases hm : c ∈ Ioo a b
  · have h1 := deriv_le_integrate_Ioo (H:=H) (H':=H') hm.1.le (hc.mono (Icc_subset_Icc le_rfl hm.2.le))
      (fun x hx => hd x ⟨hx.1,hx.2.trans hm.2⟩ hx.2.ne) hφ.integrableOn_Icc
    have h2 := deriv_le_integrate_Ioo (H:=H) (H':=H') hm.2.le (hc.mono (Icc_subset_Icc hm.1.le le_rfl))
      (fun x hx => hd x ⟨hm.1.trans hx.1,hx.2⟩ hx.1.ne') hφ.integrableOn_Icc
    rw [← integral_add_adjacent_intervals (hφ.intervalIntegrable a c) (hφ.intervalIntegrable c b)]
    linarith
  · exact deriv_le_integrate_Ioo hab hc (fun x hx => hd x hx fun h => hm (h ▸ hx)) hφ.integrableOn_Icc

/-- **Iterating the leg-by-leg comparison** ("Iterating `j` times costs `C^jη_*`"): if
`a_{k+1}\ge qa_k-η` for `k<j` with `q\ge1`, then `a_j\ge q^ja_0-jq^jη`. -/
theorem iterate_lower {a : ℕ → ℝ} {q η : ℝ} (hq : 1 ≤ q) (hη : 0 ≤ η) :
    ∀ j,(∀ k < j,q*a k-η ≤ a (k+1)) → q^j*a 0-j*q^j*η ≤ a j
  | 0,_ => by simp
  | j+1,h => by
    have ih := iterate_lower hq hη j fun k hk => h k (by omega)
    have hj := h j (by omega)
    have hq0 : 0 ≤ q := by linarith
    have : q*(q^j*a 0-j*q^j*η) ≤ q*a j := mul_le_mul_of_nonneg_left ih hq0
    have hp : q^j ≤ q^(j+1) := pow_le_pow_right₀ hq (by omega)
    have h1 : 0 ≤ η*q^(j+1) := mul_nonneg hη (by positivity)
    have h2 : 1*η ≤ q^(j+1)*η := mul_le_mul_of_nonneg_right (one_le_pow₀ hq) hη
    have e : q*(q^j*a 0-j*q^j*η)=q^(j+1)*a 0-j*q^(j+1)*η := by ring
    push_cast
    linarith

/-- The same from above: if `a_{k+1}\le qa_k+η` with `0\le q\le1`, then `a_j\le q^ja_0+jη`. -/
theorem iterate_upper {a : ℕ → ℝ} {q η : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1) (hη : 0 ≤ η) :
    ∀ j,(∀ k < j,a (k+1) ≤ q*a k+η) → a j ≤ q^j*a 0+j*η
  | 0,_ => by simp
  | j+1,h => by
    have ih := iterate_upper hq0 hq hη j fun k hk => h k (by omega)
    have hj := h j (by omega)
    have : q*a j ≤ q*(q^j*a 0+j*η) := mul_le_mul_of_nonneg_left ih hq0
    have h3 : q*(j*η) ≤ j*η := by
      have : 0 ≤ (j:ℝ)*η := mul_nonneg (Nat.cast_nonneg j) hη
      nlinarith
    rw [pow_succ]; push_cast
    nlinarith

end SlabHeat3D.FiniteMin
