import SlabHeat3D.M4RecSmall

/-!
# M4: the weighted new-leg error, uniformly in the time

`desc_slab_S` gives `newErrS` at the time `r` with the window `min(T,nr)`. For a nonnegative kernel
majorant it is at most its value at the end `B` of the time range with the full window `T`
(`newErrS_unif`): the near part grows with the window, the tail `∫_{min(T,nr)}^{nr}g_0` is
empty for `nr<T` and at most `∫_T^{nB}g_0` otherwise.
-/

namespace SlabHeat3D
open Set
noncomputable section

theorem newErrS_unif (n i : ℕ) {b0 s r B T Zs Zd Cd C0 σ : ℝ} (g0 : ℝ → ℝ) (hg : Continuous g0)
    (hg0 : ∀ t ∈ Set.Icc 0 (n*B),0 ≤ g0 t) (hn : 0<n) (hs : 0 ≤ s) (hr : 0 ≤ r) (hrB : r ≤ B) (hT : 0 ≤ T) (hTB : T ≤ n*B)
    (hZs : 0 ≤ Zs) (hZd : 0 ≤ Zd) (hCd : 0 ≤ Cd) (hC0 : 0 ≤ C0) (hσ : 0 ≤ σ) :
    newErrS n i b0 s r (min T (n*r)) Zs Zd Cd C0 g0 σ ≤ newErrS n i b0 s B T Zs Zd Cd C0 g0 σ := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  set T1 := min T (n*r)
  have hT1 : 0 ≤ T1 := le_min hT (mul_nonneg hn'.le hr)
  have hT1T : T1 ≤ T := min_le_left _ _
  set w := 6*((2*i+4:ℕ):ℝ)*σ^(2*i+4-1)
  have hw : 0 ≤ w := by positivity
  have hG : ∀ t ∈ Set.Icc 0 (n*B),0 ≤ 6*((2*i+4:ℕ)*(σ^(2*i+4-1)*g0 t)) := fun t ht => by have := hg0 t ht; positivity
  have cG : Continuous fun t => 6*((2*i+4:ℕ)*(σ^(2*i+4-1)*g0 t)) := by fun_prop
  have ii : ∀ a b,IntervalIntegrable (fun t => 6*((2*i+4:ℕ)*(σ^(2*i+4-1)*g0 t))) MeasureTheory.volume a b :=
    fun a b => cG.intervalIntegrable _ _
  -- the near part
  have a1 : T1*(6*((2*i+4:ℕ)*(σ^(2*i+4-1)*(C0*(Real.sqrt (2*Zs*(T1*Cd))+T1*Cd))))) ≤
      T*(6*((2*i+4:ℕ)*(σ^(2*i+4-1)*(C0*(Real.sqrt (2*Zs*(T*Cd))+T*Cd))))) := by
    have q : Real.sqrt (2*Zs*(T1*Cd))+T1*Cd ≤ Real.sqrt (2*Zs*(T*Cd))+T*Cd :=
      add_le_add (Real.sqrt_le_sqrt (by gcongr)) (by gcongr)
    have : 0 ≤ Real.sqrt (2*Zs*(T1*Cd))+T1*Cd := by positivity
    have : 0 ≤ 6*((2*i+4:ℕ)*(σ^(2*i+4-1)*(C0*(Real.sqrt (2*Zs*(T1*Cd))+T1*Cd)))) := by positivity
    calc _ ≤ T*(6*((2*i+4:ℕ)*(σ^(2*i+4-1)*(C0*(Real.sqrt (2*Zs*(T1*Cd))+T1*Cd))))) := by gcongr
      _ ≤ _ := by gcongr
  -- the tail
  have a2 : (∫ t in T1..n*r,6*((2*i+4:ℕ)*(σ^(2*i+4-1)*g0 t))) ≤ ∫ t in T..n*B,6*((2*i+4:ℕ)*(σ^(2*i+4-1)*g0 t)) := by
    rcases le_or_gt T (n*r) with h|h
    · have e : T1=T := min_eq_left h
      rw [e]
      have hrB' : n*r ≤ n*B := mul_le_mul_of_nonneg_left hrB hn'.le
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii T (n*r)) (ii (n*r) (n*B))]
      have := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) hrB' (fun t ht => hG t ⟨(mul_nonneg hn'.le hr).trans ht.1,ht.2⟩)
      linarith
    · have e : T1=n*r := min_eq_right h.le
      rw [e,intervalIntegral.integral_same]
      exact intervalIntegral.integral_nonneg hTB (fun t ht => hG t ⟨hT.trans ht.1,ht.2⟩)
  -- the shift
  have a3 : (∫ t in (0)..T1,6*((2*i+4:ℕ)*(σ^(2*i+4-1)*g0 t)))*(s*T1/n*Zs+T1/n*Zd) ≤
      (∫ t in (0)..T,6*((2*i+4:ℕ)*(σ^(2*i+4-1)*g0 t)))*(s*T/n*Zs+T/n*Zd) := by
    have i1 : (∫ t in (0)..T1,6*((2*i+4:ℕ)*(σ^(2*i+4-1)*g0 t))) ≤ ∫ t in (0)..T,6*((2*i+4:ℕ)*(σ^(2*i+4-1)*g0 t)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 T1) (ii T1 T)]
      have := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) hT1T (fun t ht => hG t ⟨hT1.trans ht.1,ht.2.trans hTB⟩)
      linarith
    have i0 : 0 ≤ ∫ t in (0)..T1,6*((2*i+4:ℕ)*(σ^(2*i+4-1)*g0 t)) := intervalIntegral.integral_nonneg hT1 (fun t ht => hG t ⟨ht.1,ht.2.trans (hT1T.trans hTB)⟩)
    have s1 : s*T1/n*Zs+T1/n*Zd ≤ s*T/n*Zs+T/n*Zd := by gcongr
    have : 0 ≤ s*T1/n*Zs+T1/n*Zd := by positivity
    exact mul_le_mul i1 s1 this (i0.trans i1)
  unfold newErrS
  have := mul_le_mul_of_nonneg_right a2 hZs
  gcongr

end
end SlabHeat3D
