import SlabHeat3D.TentTransform
import SlabHeat3D.RecordDensity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped FourierTransform Interval
open Real (sinc)

open scoped InnerProductSpace

theorem tent_fourier : 𝓕 unitTent=fun w : ℝ => (sinc (2*π*w/2):ℂ)^2 := by
  have c : Continuous (𝓕 unitTent) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ unit_tent_integrable
  have d : Continuous (fun w : ℝ => (sinc (2*π*w/2):ℂ)^2) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp
      ((continuous_const.mul continuous_id').div_const _))).pow _
  apply Continuous.ext_on (dense_compl_singleton 0) c d
  intro w hw
  have nw : w≠0 := hw
  have e := tent_transform_nonzero (-(2*π*w)) (neg_ne_zero.mpr
    (mul_ne_zero (by positivity) nw))
  rw [neg_div,Real.sinc_neg] at e
  dsimp only
  rw [Real.fourier_real_eq_integral_exp_smul,←e]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,portPhase,show -2*π*x*w=-(2*π*w)*x by ring]

theorem tent_inversion (s : ℝ) :
    (∫ w : ℝ,portPhase (2*π*w) s*(sinc (2*π*w/2):ℂ)^2)=unitTent s := by
  have a := (integrable_comp_mul_left_iff _ (by positivity : 2*π≠0)).2 sinc_square_integrable
  have b : Integrable (𝓕 unitTent) := by
    rw [tent_fourier]
    simp_rw [←Complex.ofReal_pow]
    exact a.ofReal (𝕜:=ℂ)
  have e := unit_tent_integrable.fourierInv_fourier_eq b (unit_tent_cont.continuousAt (x:=s))
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,tent_fourier] at e
  refine (integral_congr_ae ?_).trans e
  filter_upwards with w
  rw [smul_eq_mul,portPhase,show -2*π*w* -s=2*π*w*s by ring]

end
end SlabHeat3D
