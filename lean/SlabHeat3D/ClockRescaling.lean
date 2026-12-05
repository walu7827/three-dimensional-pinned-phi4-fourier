import SlabHeat3D.ClockContraction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

/-- R6 §5. The weight z²t exp(-zt) dt becomes y exp(-y) dy.
Both endpoints and the time argument of the frequency mean change. -/
theorem record_average_rescale {z : ℝ} (hz : 0<z) (a b : ℝ) (f : ℝ → ℝ → ℂ) :
    recordAverage z a b f=
      ∫ y in z*a..z*b,(middleWeight y:ℂ)*frequencyMean f (y/z) := by
  let g := fun y => (middleWeight y:ℂ)*frequencyMean f (y/z)
  have eq (t : ℝ) : (recordWeight z t:ℂ)*frequencyMean f t=(z:ℂ)*g (z*t) := by
    unfold g recordWeight middleWeight
    rw [mul_div_cancel_left₀ _ hz.ne',neg_mul]
    push_cast
    ring
  unfold recordAverage
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left g hz.ne',
    Complex.real_smul,Complex.ofReal_inv,←mul_assoc,mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr hz.ne'),one_mul]

theorem periodic_inner_rescale (n M : ℕ) [NeZero M] {ν ε α U : ℝ}
    (p : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hU : 0≤U) (y l : ℝ) :
    periodicInner ν (hartreeEnergyRoot n M p oneSpring he hs) U (y/(α*ε^2)) l=
      ∫ u in Set.Ioc 0 U,clockContraction n M p he (y/α) l u := by
  have e : l/(y/(α*ε^2))=l*ε^2/(y/α) := by
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    ring
  rw [periodicInner,intervalIntegral.integral_of_le hU,e]
  simp only [clockContraction,dif_pos hs]

end
end SlabHeat3D
