import SlabHeat3D.PhysicalReturnMaximum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace SlabHeat3D
open Matrix MeasureTheory Set
open scoped Matrix Interval BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

private theorem decay_integral {T N : ℝ} (hT : 0≤T) (hle : T≤N) :
    (∫ t in T..N,(1+t)^(-(7/6):ℝ))=
      6*((1+T)^(-(1/6):ℝ)-(1+N)^(-(1/6):ℝ)) := by
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x^(-(7/6):ℝ)) 1]
  rw [integral_rpow (Or.inr ⟨by norm_num,by rw [uIcc_of_le (by linarith : 1+T≤1+N)]; intro h; linarith only [h.1,hT]⟩)]
  norm_num; ring

/-- Explicit S4-to-return tail. The pointwise S4 decay is an input only
to this implication and is not asserted for unrestricted aspect ratios. -/
theorem physical_fourth_tail_of_position_decay {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
    (X Y : Matrix J J ℝ) {T b K : ℝ} (hT : 0≤T) (hb : T≤b) (hK : 0≤K)
    (decay : ∀ t ∈ Icc T b,positionMaximum (hartreeEnergyRoot n M hν hg hε hs) (hartreeEnergyRoot n M hν hg hε hs)⁻¹ t≤K*(1+t)^(-(7/6):ℝ)) :
    let U := hartreeEnergyRoot n M hν hg hε hs
    |∫ t in T..b,fourthTensorPair (energyR2 U⁻¹ X) (fourthHarmonicFlow U t (energyR2 U⁻¹ Y))|≤
      (288/ν^4)*(quadraticTensorNorm X*quadraticTensorNorm Y)*K*(1+T)^(-(1/6):ℝ) := by
  intro U
  let c := (48/ν^4)*(quadraticTensorNorm X*quadraticTensorNorm Y)
  let f := fun t => fourthTensorPair (energyR2 U⁻¹ X) (fourthHarmonicFlow U t (energyR2 U⁻¹ Y))
  have cf : Continuous f := by
    have flow : Continuous (fun t => fourthHarmonicFlow U t (energyR2 U⁻¹ Y)) :=
      continuous_iff_continuousAt.mpr (fun t => (fourth_harmonic_flow_derivative U _ t).continuousAt)
    unfold f fourthTensorPair; fun_prop
  have hc : 0≤c := by unfold c quadraticTensorNorm; positivity
  have cd : ContinuousOn (fun t : ℝ => (1+t)^(-(7/6):ℝ)) (uIcc T b) := by
    rw [uIcc_of_le hb]; exact (continuousOn_const.add continuousOn_id).rpow_const (fun t ht => Or.inl (by change (1:ℝ)+t≠0; linarith only [hT,ht.1]))
  have sub := intervalIntegral.integral_mono_on hb (cf.abs.intervalIntegrable _ _)
    ((continuousOn_const.mul cd).intervalIntegrable (μ:=volume)) (g:=fun t => (c*K)*(1+t)^(-(7/6):ℝ))
    (fun t ht => (physical_fourth_covariance_bound hν hg hε hs X Y (hT.trans ht.1)).trans
      (by change c*_≤(c*K)*_; rw [mul_assoc c K]; exact mul_le_mul_of_nonneg_left (decay t ht) hc))
  apply (intervalIntegral.abs_integral_le_integral_abs hb).trans (sub.trans _)
  rw [intervalIntegral.integral_const_mul,decay_integral hT hb]
  have r : 0≤(1+b)^(-(1/6):ℝ) := Real.rpow_nonneg (by linarith) _
  calc
    _ ≤ (c*K)*(6*(1+T)^(-(1/6):ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [r]) (mul_nonneg hc hK)
    _ = _ := by dsimp only [c]; ring

end
end SlabHeat3D
