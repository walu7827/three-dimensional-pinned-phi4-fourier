import SlabHeat3D.M4TwoStep

/-!
# M4: the time-square of the two-leg decay

growing.tex, proof of le:gr-identities: the time-square average over the previous level "costs
`[n^{-1}∫_0^{B_*n}(1+t+h)^{-1/10}dt]^{1/2}≤C√(1+B_*)n^{-1/20}`". `brk_sq_int`:
`∫_0^N((1+t+h₀)^{-1/20}+n^{-1/20})^2dt≤5(1+B)n^{9/10}` for `N≤nB`, `n≥1`.
-/

namespace SlabHeat3D
open MeasureTheory intervalIntegral Set

theorem rpow_tenth_int {N : ℝ} (hN : 0 ≤ N) :
    ∫ t in (0)..N,(1+t)^(-((1:ℝ)/10)) ≤ (10/9)*(1+N)^((9:ℝ)/10) := by
  rw [intervalIntegral.integral_comp_add_left (fun x => x^(-((1:ℝ)/10))) 1,
    integral_rpow (Or.inr ⟨by norm_num,by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have h1 : (0:ℝ) ≤ (1+0)^(-((1:ℝ)/10)+1) := by positivity
  rw [show -((1:ℝ)/10)+1=9/10 by norm_num] at h1 ⊢
  norm_num at h1 ⊢
  nlinarith

theorem brk_sq_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    brk n u^2 ≤ 2*((1+u)^(-((1:ℝ)/10))+(n:ℝ)^(-((1:ℝ)/10))) := by
  unfold brk
  have e1 : ((1+u)^(-((1:ℝ)/20)))^2=(1+u)^(-((1:ℝ)/10)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith)]; norm_num
  have e2 : ((n:ℝ)^(-((1:ℝ)/20)))^2=(n:ℝ)^(-((1:ℝ)/10)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  nlinarith [sq_nonneg ((1+u)^(-((1:ℝ)/20))-(n:ℝ)^(-((1:ℝ)/20)))]

theorem brk_cont (n : ℕ) {h0 : ℝ} (hh : 0 ≤ h0) :
    ContinuousOn (fun t => brk n (t+h0)^2) (Ici 0) := by
  unfold brk
  refine ContinuousOn.pow (ContinuousOn.add ?_ continuousOn_const) 2
  refine ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_id.add continuousOn_const)) fun t ht => ?_
  left; have : (0:ℝ) ≤ t := ht; linarith

/-- **The time-square of the two-leg decay.** -/
theorem brk_sq_int {n : ℕ} (hn : 0<n) {N B h0 : ℝ} (hN : 0 ≤ N) (hNB : N ≤ n*B) (hh : 0 ≤ h0) :
    ∫ t in (0)..N,brk n (t+h0)^2 ≤ 5*(1+B)*(n:ℝ)^((9:ℝ)/10) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hB : 0 ≤ B := by
    by_contra h; push Not at h; nlinarith
  have hi1 : IntervalIntegrable (fun t => brk n (t+h0)^2) volume 0 N :=
    ((brk_cont n hh).mono (by rw [uIcc_of_le hN]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hc2 : ContinuousOn (fun t : ℝ => 2*((1+t)^(-((1:ℝ)/10))+(n:ℝ)^(-((1:ℝ)/10)))) (uIcc 0 N) := by
    rw [uIcc_of_le hN]
    refine continuousOn_const.mul (ContinuousOn.add ?_ continuousOn_const)
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun t ht => ?_
    left; linarith [ht.1]
  have hmono := intervalIntegral.integral_mono_on hN hi1 hc2.intervalIntegrable fun t ht => by
    refine (brk_sq_le n (by linarith [ht.1])).trans ?_
    have : (1+(t+h0))^(-((1:ℝ)/10)) ≤ (1+t)^(-((1:ℝ)/10)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) (by linarith) (by norm_num)
    linarith
  refine hmono.trans ?_
  have hi2 : IntervalIntegrable (fun t : ℝ => (1+t)^(-((1:ℝ)/10))) volume 0 N := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hN]
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun t ht => ?_
    left; linarith [ht.1]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi2 intervalIntegral.intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  have h1 := rpow_tenth_int hN
  have h2 : (1+N)^((9:ℝ)/10) ≤ (1+B)*(n:ℝ)^((9:ℝ)/10) := by
    have : 1+N ≤ (1+B)*n := by nlinarith
    calc (1+N)^((9:ℝ)/10) ≤ ((1+B)*n)^((9:ℝ)/10) := Real.rpow_le_rpow (by linarith) this (by norm_num)
      _ = (1+B)^((9:ℝ)/10)*(n:ℝ)^((9:ℝ)/10) := Real.mul_rpow (by linarith) (by positivity)
      _ ≤ (1+B)*(n:ℝ)^((9:ℝ)/10) := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have h3 : N*(n:ℝ)^(-((1:ℝ)/10)) ≤ B*(n:ℝ)^((9:ℝ)/10) := by
    have e : (n:ℝ)^((9:ℝ)/10)=n*(n:ℝ)^(-((1:ℝ)/10)) := by
      rw [show (9:ℝ)/10=1+(-((1:ℝ)/10)) by norm_num,Real.rpow_add (by positivity),Real.rpow_one]
    rw [e]
    have : 0 ≤ (n:ℝ)^(-((1:ℝ)/10)) := by positivity
    nlinarith
  have : 0 ≤ (n:ℝ)^((9:ℝ)/10) := by positivity
  nlinarith

end SlabHeat3D
