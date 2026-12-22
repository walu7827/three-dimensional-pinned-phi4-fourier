import SlabHeat3D.M4WeakGrowth

/-!
# M4: `A_0=C_1(k+1)^5` absorbs `log E_i`

growing.tex, proof of le:gr-weak / technical.tex: "start at `j≤4k+12` and use
`A_{j+2h}=C_1(k+1)^5(11/10)^h`". For a constant growing like
`exp(K(i+2)^4)`, the starting index `i_0≤2k+6` and `h` further steps:
`(i_0+h+2)^4≤8^4(k+1)^4(h+1)^4` and `(h+1)^4≤c(11/10)^h`
(`pow4_le_geom`, from `x^4/4!≤e^x` and `log(11/10)≥1/11`). Hence
`E_{i_0+h}(2+L)≤exp(A_h/2)` for one `C_1` (`weak_absorb`).
-/

namespace SlabHeat3D
noncomputable section

theorem pow4_le_geom (h : ℕ) : ((h:ℝ)+1)^4 ≤ 2811080*(11/10:ℝ)^h := by
  have hl : (1:ℝ)/11 ≤ Real.log (11/10) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<11/10 by norm_num)
    norm_num at this ⊢; linarith
  set y := (h:ℝ)*Real.log (11/10)
  have hh : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have hy : (h:ℝ)/11 ≤ y := by simp only [y]; nlinarith
  have hy0 : 0 ≤ (h:ℝ)/11 := by positivity
  have ey : Real.exp y=(11/10:ℝ)^h := by
    rw [show y=(h:ℕ)*Real.log (11/10) from rfl,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have e4 := Real.pow_div_factorial_le_exp _ (hy0.trans hy) 4
  rw [ey] at e4
  have f4 : ((h:ℝ)/11)^4 ≤ y^4 := pow_le_pow_left₀ hy0 hy 4
  have g1 : (1:ℝ) ≤ (11/10)^h := one_le_pow₀ (by norm_num)
  norm_num [Nat.factorial] at e4
  have k8 : ((h:ℝ)+1)^4 ≤ 8*((h:ℝ)^4+1) := by
    nlinarith [sq_nonneg ((h:ℝ)-1),sq_nonneg ((h:ℝ)^2-1),sq_nonneg (h:ℝ),mul_nonneg hh (sq_nonneg ((h:ℝ)-1))]
  have : (h:ℝ)^4 ≤ 14641*24*(11/10:ℝ)^h := by
    have : (h:ℝ)^4=14641*((h:ℝ)/11)^4 := by ring
    nlinarith
  nlinarith

/-- **`A_0=C_1(k+1)^5` absorbs `log E_i`**: for `f` of growth `exp(K(i+2)^4)`,
`f_{i_0+h}(2+L)≤exp(C_1(k+1)^5(11/10)^h/2)` whenever `i_0≤2k+6`. -/
theorem weak_absorb {f : ℕ → ℝ} (hf : ExpGrowth f) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C1 : ℝ, 0<C1 ∧ ∀ k i0 h : ℕ, i0 ≤ 2*k+6 →
      f (i0+h)*(2+L) ≤ Real.exp (C1*((k:ℝ)+1)^5*(11/10:ℝ)^h/2) := by
  obtain ⟨K,hK,hf⟩ := hf
  refine ⟨2*(K*4096*2811080+(2+L)),by positivity,fun k i0 h hi => ?_⟩
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hh : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have hi' : (i0:ℝ) ≤ 2*k+6 := by exact_mod_cast hi
  have hk1 : (1:ℝ) ≤ (k:ℝ)+1 := by linarith
  have hk5 : ((k:ℝ)+1)^4 ≤ ((k:ℝ)+1)^5 := pow_le_pow_right₀ hk1 (by norm_num)
  have hk5' : (1:ℝ) ≤ ((k:ℝ)+1)^5 := one_le_pow₀ hk1
  have hg := pow4_le_geom h
  have g1 : (1:ℝ) ≤ (11/10)^h := one_le_pow₀ (by norm_num)
  set G := (11/10:ℝ)^h
  set P := ((k:ℝ)+1)^5
  -- `(i_0+h+2)^4 ≤ 8^4(k+1)^4(h+1)^4`
  have b1 : ((i0+h:ℕ):ℝ)+2 ≤ 8*((k:ℝ)+1)*((h:ℝ)+1) := by push_cast; nlinarith
  have b2 : (((i0+h:ℕ):ℝ)+2)^4 ≤ 4096*(((k:ℝ)+1)^4*((h:ℝ)+1)^4) := by
    have := pow_le_pow_left₀ (by positivity) b1 4
    calc _ ≤ (8*((k:ℝ)+1)*((h:ℝ)+1))^4 := this
      _ = _ := by ring
  have b3 : (((i0+h:ℕ):ℝ)+2)^4 ≤ 4096*2811080*(P*G) := by
    have hp4 : 0 ≤ ((h:ℝ)+1)^4 := by positivity
    calc _ ≤ 4096*(((k:ℝ)+1)^4*((h:ℝ)+1)^4) := b2
      _ ≤ 4096*(P*(2811080*G)) := by gcongr
      _ = _ := by ring
  have hlog : 2+L ≤ Real.exp ((2+L)*(P*G)) := by
    have : 2+L ≤ (2+L)*(P*G) := le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hk5' g1)
    exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  calc f (i0+h)*(2+L) ≤ Real.exp (K*(((i0+h:ℕ):ℝ)+2)^4)*Real.exp ((2+L)*(P*G)) :=
        mul_le_mul (hf _).2 hlog (by linarith) (Real.exp_pos _).le
    _ = Real.exp (K*(((i0+h:ℕ):ℝ)+2)^4+(2+L)*(P*G)) := (Real.exp_add _ _).symm
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left b3 hK
        nlinarith

end
end SlabHeat3D
