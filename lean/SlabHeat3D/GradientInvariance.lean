import SlabHeat3D.GradientDerivative
import SlabHeat3D.StaticLawTests
import SlabHeat3D.GradientCovariance
namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "E" => gradientEndpoint ν g ε c h
local notation "Z" => Measure.prod ρ P
local notation "N" => gradientNoiseRecord (n:=n) (M:=M)

include hν hg he hc hh
/-- Use the constant second test, then determine the measure by its
characteristic function. This avoids assuming invariance separately. -/
theorem diffusion_stationary (short : GradientShortLimit ν g ε c h)
    (T : ℝ≥0) (s : ℝ) (hs : s ∈ W T) :
    MeasurePreserving (fun z : Ph × Ω => E (N T z.2) s z.1) Z ρ := by
  letI := static_probability hν hg he c hc hh
  have m : Measurable (fun z : Ph × Ω => E (N T z.2) s z.1) :=
    (continuous_gradient_endpoint hg he c hc hh s).measurable.comp
      (measurable_fst.prodMk ((gradient_noise_measurable T).comp measurable_snd))
  refine ⟨m,?_⟩
  letI := Measure.isProbabilityMeasure_map (μ:=Z) m.aemeasurable
  apply static_law_of_tests
  intro f hf
  rw [integral_map m.aemeasurable hf.1.continuous.measurable.aestronglyMeasurable]
  have e := diffusion_finite_identity hν hg he c hc hh short s.toNNReal hf (Function.HasTemperateGrowth.const 1)
  have zero (x : Ph) : fderiv ℝ (fun _ : Ph => (1:ℝ)) x=0 := (hasFDerivAt_const _ _).fderiv
  simp only [diffusionCorrelation,diffusionRate,gradientPair,positionD,momentumD,
    zero,ContinuousLinearMap.zero_apply,mul_zero,add_zero,Finset.sum_const_zero,
    integral_zero,mul_one,sub_eq_zero] at e
  refine Eq.trans ?_ e.symm
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [gradient_horizon_real hg he c hc hh _ _ hs]
  rfl

theorem gradient_covariance_of_short_limit (short : GradientShortLimit ν g ε c h) :
    GradientCovarianceBound ν g ρ :=
  gradient_covariance_of_finite_identity hν hg he c hc hh P N
    (diffusion_stationary hν hg he c hc hh short)
    (fun T _ _ hf hl => diffusion_finite_identity hν hg he c hc hh short T hf hl)

end
end SlabHeat3D
