import SlabHeat3D.M4WeakIter

/-!
# M4: the number of steps of le:gr-weak

growing.tex, proof of le:gr-weak: "use … `A_i=C_1(k+1)^5(11/10)^{h'}` …, up
to the last index with `A_i≤L_n/4`. This takes at most `20log(2+L_n)` steps
… the product in front of it is at most `n^{-1}` because the last `A_i`
exceeds `L_n/4.4` while `A_j=o(L_n)`."

`weak_params`: for `1≤4A_0` and `20A_0≤L_n`, the first `H` with `A_H>L_n/4`
has `A_{h'}≤L_n/4` before it, `e^{5A_0-5A_H}≤e^{-L_n}` and
`H≤1+20log(2+L_n)`.
-/

namespace SlabHeat3D

theorem weak_params {A0 Ln : ℝ} (hA : 1 ≤ 4*A0) (hAL : 20*A0 ≤ Ln) :
    ∃ HH : ℕ,1 ≤ HH ∧ (∀ h' < HH,A0*(11/10:ℝ)^h' ≤ Ln/4) ∧
      Real.exp (5*A0-5*(A0*(11/10:ℝ)^HH)) ≤ Real.exp (-Ln) ∧ (HH:ℝ) ≤ 1+20*Real.log (2+Ln) := by
  classical
  have hA0 : 0<A0 := by linarith
  have ex : ∃ h : ℕ,Ln/4<A0*(11/10:ℝ)^h := by
    obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (Ln/4/A0) (by norm_num : (1:ℝ)<11/10)
    exact ⟨h,by rw [div_lt_iff₀ hA0] at hh; linarith⟩
  set HH := Nat.find ex
  have hHH : Ln/4<A0*(11/10:ℝ)^HH := Nat.find_spec ex
  have hmin : ∀ h' < HH,A0*(11/10:ℝ)^h' ≤ Ln/4 := fun h' hh' => not_lt.mp (Nat.find_min ex hh')
  have h1 : 1 ≤ HH := by
    by_contra h0
    have : HH=0 := by omega
    rw [this,pow_zero,mul_one] at hHH
    linarith
  refine ⟨HH,h1,hmin,Real.exp_le_exp.mpr (by linarith),?_⟩
  have hl := FiniteMin.weak_steps_le hA (HH-1) (hmin (HH-1) (by omega))
  have : ((HH-1:ℕ):ℝ)=HH-1 := by rw [Nat.cast_sub h1]; simp
  rw [this] at hl
  linarith

end SlabHeat3D
