import SlabHeat3D.M4KernelG0

/-!
# M4: the return tail between the two cuts

growing.tex, le:gr-identities: the descent kernel is completed from `U_*` and the multiplier is cut
at `T_*`; the return between the cuts is relative (`ret_tail_le`) with the size
`K_t=∫_{T}^{T_d}‖K(t)‖dt`. By the decay `‖K(t)‖\le C(1+t)^{-7/6}` (`kernel_decay_q` with `B=1`,
`T_d\le n`) this is `K_t\le6C(1+T)^{-1/6}` (`kernel_tail`), so `6K_t/c_0` is `O(T_*^{-1/6})`,
the same order as the relative error `δ_1=CT_*^{-1/6}` of the paper.
-/

namespace SlabHeat3D
open Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

theorem int_decay76 {T Td : ℝ} (hT : 0 ≤ T) (h : T ≤ Td) :
    ∫ t in T..Td,(1+t)^(-((7:ℝ)/6)) ≤ 6*(1+T)^(-(1:ℝ)/6) := by
  rw [intervalIntegral.integral_comp_add_left (fun x => x^(-((7:ℝ)/6))) 1]
  rw [integral_rpow (Or.inr ⟨by norm_num,?_⟩)]
  · have h1 : (0:ℝ) ≤ (1+Td)^(-(1:ℝ)/6) := Real.rpow_nonneg (by linarith) _
    have e1 : -((7:ℝ)/6)+1=-(1:ℝ)/6 := by norm_num
    rw [e1]
    have e2 : ((1+Td)^(-(1:ℝ)/6)-(1+T)^(-(1:ℝ)/6))/(-(1:ℝ)/6)=6*((1+T)^(-(1:ℝ)/6)-(1+Td)^(-(1:ℝ)/6)) := by
      field_simp; ring
    rw [e2]
    linarith
  · intro h0
    rcases Set.mem_uIcc.1 h0 with h0|h0 <;> linarith [h0.1,h0.2]

/-- **The return tail between the cuts.** -/
theorem kernel_tail {ν A : ℝ} (p : 0<ν) (ha : 0≤A) :
    ∃ E Ck : ℝ,0<E ∧ 3*E<ν^4 ∧ 0 ≤ Ck ∧ ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) {T Td : ℝ},0 ≤ T → T ≤ Td → Td ≤ n →
      (∫ t in T..Td,‖EulerSum.kernel197 (hartreeEnergyRoot n M p zero_le_one hε hs) t true‖) ≤
        Ck*(1+T)^(-(1:ℝ)/6) := by
  obtain ⟨E,c,hE,hE4,hc,h⟩ := EulerSum.kernel_decay_q p ha
  set C := (readingScale ν)^2*(1/ν^2)^2*Real.exp (c*(1+1))
  have hC : 0 ≤ C := by positivity
  refine ⟨E,6*C,hE,hE4,by positivity,fun n M _ hA ε hε hεE hs T Td hT hTd hTn => ?_⟩
  set f := fun t => ‖EulerSum.kernel197 (hartreeEnergyRoot n M p zero_le_one hε hs) t true‖
  have hR : 0 ≤ 6*C*(1+T)^(-(1:ℝ)/6) := mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  by_cases hi : IntervalIntegrable f MeasureTheory.volume T Td
  · have hg : IntervalIntegrable (fun t => C*(1+t)^(-((7:ℝ)/6))) MeasureTheory.volume T Td := by
      refine (continuousOn_const.mul ?_).intervalIntegrable
      refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun x hx => Or.inl ?_
      rcases Set.mem_uIcc.1 hx with hx|hx <;> linarith [hx.1]
    calc (∫ t in T..Td,f t) ≤ ∫ t in T..Td,C*(1+t)^(-((7:ℝ)/6)) := by
          refine intervalIntegral.integral_mono_on hTd hi hg fun t ht => ?_
          have := h 1 zero_le_one n M hA ε hε hεE hs t (hT.trans ht.1) (by linarith [ht.2]) true
          simp only [f,C]; linarith
      _ = C*∫ t in T..Td,(1+t)^(-((7:ℝ)/6)) := intervalIntegral.integral_const_mul _ _
      _ ≤ C*(6*(1+T)^(-(1:ℝ)/6)) := mul_le_mul_of_nonneg_left (int_decay76 hT hTd) hC
      _ = _ := by ring
  · rw [intervalIntegral.integral_undef hi]; exact hR

end
end SlabHeat3D
