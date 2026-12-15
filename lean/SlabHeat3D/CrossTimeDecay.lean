import SlabHeat3D.WaveConvolutionCross
import SlabHeat3D.BareWeightedKernel

/-! # M3, Proposition pr:gap: the fixed-time cross bound `C(1+t)^{-7/3}`

Paper (proof of Proposition pr:gap): "its operator norm is bounded by the
product of two Fourier suprema, hence by `C(1+|t|)^{-7/3}`."

The two integrated legs carry `e^{±itΩ}/Ω²` (`bareWeightedLeg`), whose
Fourier coefficients decay like `(1+t)^{-7/6}` (`bare_weighted_decay`).
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real ComplexConjugate

/-- **The fixed-time cross bound.** -/
theorem cross_time_decay {ν : ℝ} (hν : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0≤t → ∀ s {a b : SlabWave → ℂ} (ha : Continuous a) (hb : Continuous b),
      ‖∫ k,a k.1*b k.2.1*bareWeightedLeg ν t s k.2.2*bareWeightedLeg ν t s (k.1+k.2.1-k.2.2) ∂freeLaw‖ ≤
        C*(1+t)^(-(7:ℝ)/3)*(‖(memLp_wave ha).toLp a‖*‖(memLp_wave hb).toLp b‖) := by
  obtain ⟨C,cp,hC⟩ := bare_weighted_decay hν
  refine ⟨C^2,by positivity,fun t ht s a b ha hb => ?_⟩
  have wp := dispersion_weight_pos ht
  have hat (n : RelativeStep) : ‖waveHat (bareWeightedLeg ν t s) n‖ ≤ C/dispersionWeight t := by
    rw [le_div_iff₀ wp,mul_comm]; exact hC t ht s n
  have e := cross_conv_le ha hb (bare_weighted_cont hν t s) (bare_weighted_cont hν t s) hat hat
  refine e.trans (le_of_eq ?_)
  have : C/dispersionWeight t*(C/dispersionWeight t)=C^2*(1+t)^(-(7:ℝ)/3) := by
    unfold dispersionWeight
    rw [div_mul_div_comm,← Real.rpow_add (by linarith),div_eq_mul_inv,← Real.rpow_neg (by linarith)]
    rw [show -((7:ℝ)/6+7/6)=-(7:ℝ)/3 by norm_num]; ring
  rw [this]

end
end SlabHeat3D
