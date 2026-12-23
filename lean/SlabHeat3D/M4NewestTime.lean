import SlabHeat3D.M4NewestRet

/-!
# M4: the time assembly of the newest descent (le:gr-identities)

growing.tex, le:gr-identities: "Below `U_*` ... removing the scalar damping costs `s_mU_*/n`
and removing the time shift of the previous level costs `U_*/n` times the coarse bound on the
derivative ... the kernel is completed from `U_*` to `n` at cost `U_*^{-c}`". In the time
`t=n(r-u)` the newest term is `∫_0^{nr}e^{-st/n}R(t)Z(r-t/n)dt` (`newest_time_change`); against
`(∫_0^TR)Z(r)` it differs by the tail `∫_T^{nr}‖R‖` and the two short-time replacements
(`time_assemble`).
-/

namespace SlabHeat3D
open MeasureTheory intervalIntegral Set

section abstract
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **The change of time** `t=n(r-u)`. -/
theorem newest_time_change (f : ℝ → V) {n : ℝ} (hn : 0<n) (r : ℝ) :
    ∫ u in (0)..r,f (n*(r-u))=n⁻¹ • ∫ t in (0)..n*r,f t := by
  have h := intervalIntegral.integral_comp_sub_mul (a:=0) (b:=r) (f:=f) hn.ne' (n*r)
  simp only [mul_zero,sub_zero,sub_self] at h
  rw [← h]
  refine integral_congr fun u _ => ?_
  congr 1; ring

/-- **The time assembly**: `‖∫_0^{N}e^{-st/n}R(t)Z(r-t/n)-(∫_0^TR)Z(r)‖≤
(∫_T^N g)Z_s+(∫_0^Tg)(sT/n·Z_s+T/n·Z_d)`, `N=nr≥T`. -/
theorem time_assemble (R : ℝ → V →L[ℝ] V) (hR : Continuous R) (Z : ℝ → V) (hZ : Continuous Z)
    {n r s T Zs Zd : ℝ} (g : ℝ → ℝ) (hg : Continuous g) (hn : 0<n) (hT : 0 ≤ T) (hTN : T ≤ n*r) (hs : 0 ≤ s)
    (hRg : ∀ t ∈ Icc 0 (n*r),‖R t‖ ≤ g t) (hZs : ∀ u ∈ Icc 0 r,‖Z u‖ ≤ Zs)
    (hZd : ∀ u ∈ Icc 0 r,‖Z u-Z r‖ ≤ (r-u)*Zd) (hZd0 : 0 ≤ Zd) :
    ‖(∫ t in (0)..n*r,Real.exp (-(s*t/n)) • R t (Z (r-t/n)))-(∫ t in (0)..T,R t) (Z r)‖ ≤
      (∫ t in T..n*r,g t)*Zs+(∫ t in (0)..T,g t)*(s*T/n*Zs+T/n*Zd) := by
  have hr : 0 ≤ r := by
    by_contra h; push Not at h; nlinarith
  have cF : Continuous fun t => Real.exp (-(s*t/n)) • R t (Z (r-t/n)) :=
    ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const n).neg).smul
      (hR.clm_apply (hZ.comp (continuous_const.sub (continuous_id.div_const n)))))
  rw [← integral_add_adjacent_intervals (cF.intervalIntegrable (μ:=volume) 0 T) (cF.intervalIntegrable (μ:=volume) T (n*r)),
    ContinuousLinearMap.intervalIntegral_apply ((hR.intervalIntegrable (μ:=volume) 0 T))]
  have hsub := integral_sub (cF.intervalIntegrable (μ:=volume) 0 T)
    ((hR.clm_apply (continuous_const (y:=Z r))).intervalIntegrable (μ:=volume) 0 T)
  have mem : ∀ t ∈ Icc 0 (n*r),r-t/n ∈ Icc 0 r := fun t ht => by
    constructor
    · have : t/n ≤ r := by rw [div_le_iff₀ hn]; linarith [ht.2]
      linarith
    · have : 0 ≤ t/n := div_nonneg ht.1 hn.le
      linarith
  have tail : ‖∫ t in T..n*r,Real.exp (-(s*t/n)) • R t (Z (r-t/n))‖ ≤ (∫ t in T..n*r,g t)*Zs := by
    rw [← intervalIntegral.integral_mul_const]
    refine norm_integral_le_of_norm_le hTN (Filter.Eventually.of_forall fun t ht => ?_) ((hg.mul continuous_const).intervalIntegrable _ _)
    have ht' : t ∈ Icc 0 (n*r) := ⟨hT.trans ht.1.le,ht.2⟩
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    have e1 : Real.exp (-(s*t/n)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ s*t/n := div_nonneg (mul_nonneg hs ht'.1) hn.le
      linarith)
    calc Real.exp (-(s*t/n))*‖R t (Z (r-t/n))‖ ≤ 1*(g t*Zs) := by
          gcongr
          exact ((R t).le_opNorm _).trans (mul_le_mul (hRg t ht') (hZs _ (mem t ht'))
            (norm_nonneg _) ((norm_nonneg _).trans (hRg t ht')))
      _=g t*Zs := one_mul _
  have head : ‖∫ t in (0)..T,(Real.exp (-(s*t/n)) • R t (Z (r-t/n))-R t (Z r))‖ ≤
      (∫ t in (0)..T,g t)*(s*T/n*Zs+T/n*Zd) := by
    rw [← intervalIntegral.integral_mul_const]
    refine norm_integral_le_of_norm_le hT (Filter.Eventually.of_forall fun t ht => ?_) ((hg.mul continuous_const).intervalIntegrable _ _)
    have ht' : t ∈ Icc 0 (n*r) := ⟨ht.1.le,ht.2.trans hTN⟩
    have e : Real.exp (-(s*t/n)) • R t (Z (r-t/n))-R t (Z r)=
        R t ((Real.exp (-(s*t/n))-1) • Z (r-t/n)+(Z (r-t/n)-Z r)) := by
      rw [map_add,map_smul,sub_smul,one_smul,map_sub]; abel
    rw [e]
    have hst : 0 ≤ s*t/n := div_nonneg (mul_nonneg hs ht'.1) hn.le
    have e1 : |Real.exp (-(s*t/n))-1| ≤ s*T/n := by
      rw [abs_sub_comm,abs_of_nonneg (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hst)])]
      have := Real.add_one_le_exp (-(s*t/n))
      have : s*t/n ≤ s*T/n := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hs) hn.le
      linarith
    have e2 : ‖Z (r-t/n)-Z r‖ ≤ T/n*Zd := by
      refine (hZd _ (mem t ht')).trans ?_
      have : r-(r-t/n) ≤ T/n := by
        have : t/n ≤ T/n := div_le_div_of_nonneg_right ht.2 hn.le
        linarith
      exact mul_le_mul_of_nonneg_right this hZd0
    have hb : ‖(Real.exp (-(s*t/n))-1) • Z (r-t/n)+(Z (r-t/n)-Z r)‖ ≤ s*T/n*Zs+T/n*Zd := by
      refine (norm_add_le _ _).trans (add_le_add ?_ e2)
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul e1 (hZs _ (mem t ht')) (norm_nonneg _) (div_nonneg (mul_nonneg hs hT) hn.le)
    exact ((R t).le_opNorm _).trans (mul_le_mul (hRg t ht') hb (norm_nonneg _) ((norm_nonneg _).trans (hRg t ht')))
  calc _ ≤ ‖∫ t in (0)..T,(Real.exp (-(s*t/n)) • R t (Z (r-t/n))-R t (Z r))‖+
        ‖∫ t in T..n*r,Real.exp (-(s*t/n)) • R t (Z (r-t/n))‖ := by
          rw [show ∀ a b c : V,a+b-c=(a-c)+b from fun a b c => by abel,← hsub]
          exact norm_add_le _ _
    _ ≤ _ := by linarith [tail,head]

end abstract
end SlabHeat3D
