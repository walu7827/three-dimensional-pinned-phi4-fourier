import SlabHeat3D.M4NewErrSUnif

/-!
# M4: the old-leg error, uniformly in the time

In `desc_slab_S` the old-leg error `oldB` is taken at the near cut `min(U_*,nr)`. Its near-time part
`U e^{Uκ}e^{-μR/2}` grows with the cut, while the delay part `X·delay(U)` decreases. Split off the
delay part (`oldB_split`); for `nr\ge U_*` it is `X·delay(U_*)`, and for `nr<U_*` the recursion is
still small, `X\le rK\le(U_*/n)K` (`rec_small_r`), while `delay\le1` (`oldB_unif`). Both are
negligible, uniformly in `r`.
-/

namespace SlabHeat3D
open EulerSum
noncomputable section

theorem oldB_split (ν : ℝ) (n d : ℕ) (C R Ut Cl κ μ X A B : ℝ) :
    oldB ν n d C R Ut Cl κ μ X A B=oldB ν n d C R Ut Cl κ μ 0 A B+
      ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*
        (√(physRowConst ν)*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*delay193 Ut))) := by
  unfold oldB; ring

theorem oldB0_mono (ν : ℝ) (n d : ℕ) {C R U U' Cl κ μ A B : ℝ} (hc : 0<C) (hU : 0 ≤ U) (hUU : U ≤ U') (hCl : 0 ≤ Cl)
    (hκ : 0 ≤ κ) (hμ : 0<μ) (hAb : 0 ≤ A*brk n 0) :
    oldB ν n d C R U Cl κ μ 0 A B ≤ oldB ν n d C R U' Cl κ μ 0 A B := by
  unfold oldB
  have hP := physRowConst_nonneg ν
  have hM := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hU' : 0 ≤ U' := hU.trans hUU
  have h1 : U*(Cl*Real.exp (U*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3) ≤
      U'*(Cl*Real.exp (U'*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3) := by
    have e : Real.exp (U*κ) ≤ Real.exp (U'*κ) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hUU hκ)
    have : 0 ≤ Cl*Real.exp (U*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3 := by positivity
    calc _ ≤ U'*(Cl*Real.exp (U*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3) := by gcongr
      _ ≤ _ := by gcongr
  have hF : 0 ≤ (((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2 := by positivity
  simp only [mul_zero,zero_mul,add_zero]
  gcongr

/-- **The old-leg error at the cut `min(U_*,nr)`**, uniformly in `r`. -/
theorem oldB_unif (ν : ℝ) (n d : ℕ) {C R Ut r Cl κ μ X Xb K A B : ℝ} (hc : 0<C) (hn : 0<n) (hU : 0 ≤ Ut)
    (hr : 0 ≤ r) (hCl : 0 ≤ Cl) (hκ : 0 ≤ κ) (hμ : 0<μ) (hX0 : 0 ≤ X) (hXb : X ≤ Xb) (hK : 0 ≤ K)
    (hXr : n*r < Ut → X ≤ r*K) (hAb : 0 ≤ A*brk n 0) :
    oldB ν n d C R (min Ut (n*r)) Cl κ μ X A B ≤ oldB ν n d C R Ut Cl κ μ 0 A B+
      ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*
        (√(physRowConst ν)*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*(13*(Xb*delay193 Ut+Ut/n*K)))) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hm0 : 0 ≤ min Ut (n*r) := le_min hU (mul_nonneg hn'.le hr)
  rw [oldB_split]
  have hF : 0 ≤ (((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2 := by positivity
  have hP : 0 ≤ √(physRowConst ν^3)*EulerSum.mixedCost44 ν C :=
    mul_nonneg (Real.sqrt_nonneg _) (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have a1 := oldB0_mono ν n d (R:=R) (Cl:=Cl) (A:=A) (B:=B) hc hm0 (min_le_left Ut (n*r)) hCl hκ hμ hAb
  have hd0 : 0 ≤ delay193 Ut := (delay193_pos hU).le
  have a2 : X*delay193 (min Ut (n*r)) ≤ Xb*delay193 Ut+Ut/n*K := by
    rcases le_or_gt Ut (n*r) with h|h
    · rw [min_eq_left h]
      have := mul_le_mul_of_nonneg_right hXb hd0
      have : 0 ≤ Ut/n*K := by positivity
      linarith
    · rw [min_eq_right h.le]
      have d1 : delay193 (n*r) ≤ 1 := by
        have := delay193_anti (le_refl 0) (mul_nonneg hn'.le hr); simpa [delay193] using this
      have hXr' := hXr h
      have hrU : r ≤ Ut/n := by rw [le_div_iff₀ hn']; linarith
      have : X*delay193 (n*r) ≤ X := by
        have := mul_le_mul_of_nonneg_left d1 hX0; linarith
      have : r*K ≤ Ut/n*K := mul_le_mul_of_nonneg_right hrU hK
      have : 0 ≤ Xb*delay193 Ut := mul_nonneg (hX0.trans hXb) hd0
      linarith
  have a3 : √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*delay193 (min Ut (n*r))) ≤
      √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*(13*(Xb*delay193 Ut+Ut/n*K)) := by
    have := mul_le_mul_of_nonneg_left a2 (mul_nonneg hP (by norm_num : (0:ℝ) ≤ 13))
    nlinarith
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a3 (Real.sqrt_nonneg (physRowConst ν))) hF
  linarith

end
end SlabHeat3D
