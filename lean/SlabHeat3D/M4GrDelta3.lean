import SlabHeat3D.M4GrDelta

/-!
# M4: the full relative error of le:gr-sum along the sequence

In `gr_sum_slab_coarse3` the relative error is `δ=D_s(1+T)^{-1/6}+6K_t/c_0+T^{-2}/c_0`. With
`K_t=C_k(1+T)^{-1/6}` (`kernel_tail`) and `T^{-2}\le2(1+T)^{-1/6}` for `T\ge1`, it is at most
`D'(1+T)^{-1/6}`; so at `T=T_*` the conditions of `gr_sum_slab_coarse3` hold eventually
(`gr_delta_seq3`), as in `gr_delta_seq`.
-/

namespace SlabHeat3D
open Filter Topology

variable {nS : ℕ → ℕ}

theorem ratio_anti {δ δ' : ℝ} (h0 : 0 ≤ δ) (h : δ ≤ δ') : (1-δ')/(1+δ') ≤ (1-δ)/(1+δ) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem inv_sq_le_rpow {T : ℝ} (hT : 1 ≤ T) : T^(-2:ℝ) ≤ 2*(1+T)^(-(1:ℝ)/6) := by
  have hT0 : 0 < T := by linarith
  have e1 : T^(-2:ℝ)=(T^2)⁻¹ := by rw [Real.rpow_neg hT0.le]; norm_cast
  have h1 : (T^2)⁻¹ ≤ 2*(1+T)⁻¹ := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    rw [mul_inv,inv_inv]
    nlinarith
  have h2 : (1+T)^(-(1:ℝ)) ≤ (1+T)^(-(1:ℝ)/6) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h2
  rw [e1]; linarith

/-- **The full relative error along the sequence.** -/
theorem gr_delta_seq3 (hn : Tendsto nS atTop atTop) {Ds Ck cl0 : ℝ} (hDs : 0 ≤ Ds) (hCk : 0 ≤ Ck) (hcl0 : 0<cl0) :
    ∀ᶠ k in atTop,(Ds*(1+Tst (nS k))^(-(1:ℝ)/6)+6*(Ck*(1+Tst (nS k))^(-(1:ℝ)/6))/cl0+Tst (nS k)^(-2:ℝ)/cl0)<1 ∧
      ∀ i ≤ mTest (nS k),1/2 ≤ ((1-(Ds*(1+Tst (nS k))^(-(1:ℝ)/6)+6*(Ck*(1+Tst (nS k))^(-(1:ℝ)/6))/cl0+Tst (nS k)^(-2:ℝ)/cl0))/
        (1+(Ds*(1+Tst (nS k))^(-(1:ℝ)/6)+6*(Ck*(1+Tst (nS k))^(-(1:ℝ)/6))/cl0+Tst (nS k)^(-2:ℝ)/cl0)))^i := by
  have hD' : 0 ≤ Ds+6*Ck/cl0+2/cl0 := by positivity
  filter_upwards [gr_delta_seq hn hD'] with k ⟨h1,h2⟩
  set T := Tst (nS k)
  have hT : 1 ≤ T := Real.one_le_exp (by
    have := cutU_nonneg (nS k); have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); positivity)
  set x := (1+T)^(-(1:ℝ)/6)
  have hx : 0 ≤ x := Real.rpow_nonneg (by linarith) _
  have hT2 := inv_sq_le_rpow hT
  have hT20 : 0 ≤ T^(-2:ℝ) := Real.rpow_nonneg (by linarith) _
  set δ := Ds*x+6*(Ck*x)/cl0+T^(-2:ℝ)/cl0
  have hδ0 : 0 ≤ δ := by positivity
  have hδ : δ ≤ (Ds+6*Ck/cl0+2/cl0)*x := by
    have : T^(-2:ℝ)/cl0 ≤ 2*x/cl0 := div_le_div_of_nonneg_right hT2 hcl0.le
    have e : (Ds+6*Ck/cl0+2/cl0)*x=Ds*x+6*(Ck*x)/cl0+2*x/cl0 := by ring
    rw [e]; simp only [δ]; linarith
  refine ⟨by linarith,fun i hi => (h2 i hi).trans ?_⟩
  exact pow_le_pow_left₀ (by
    rw [le_div_iff₀ (by positivity)]; nlinarith) (ratio_anti hδ0 hδ) i

end SlabHeat3D
