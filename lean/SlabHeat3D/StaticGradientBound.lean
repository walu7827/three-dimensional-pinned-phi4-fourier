import SlabHeat3D.HeatAmplitude
import SlabHeat3D.HeatShiftParts
import SlabHeat3D.HeatScoreAverage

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
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "Y" => gradientState ν g ε c h
local notation "Z" => Measure.prod ρ P
local notation "γ" => gradientNormals n M
local notation "v" => gradientVectorPhase
local notation "J" => Set.Ioo (-1:ℝ) 1
local notation "Q" => Measure.prod (Measure.prod ρ γ) P
local notation "R" => heatScore ν g ε c h
local notation "U" => heatValue ν g ε c h

include hν hg he hc hh

/-- Weak full Laplacian in the proof of R7 (58), before cancellation
of the drift. The first derivative is moved to the Gibbs density and
the second is evaluated by the full Gaussian covariance. -/
theorem gradient_heat_limit : GradientHeatLimit ν g ε c h := by
  intro f l hf hl t _
  let G := fun r => -(∫ z,U f t r z*R l z.1.1 (v z.1.2) ∂Q)
  have z : G 0=0 := neg_eq_zero.mpr (heat_centered_score hν hg he c hc hh hf hl t)
  have d : HasDerivAt G
      (-diffusionRate ν g ε c h t f l t-diffusionDriftTerm ν g ε c h f l t) 0 := by
    rw [←heat_score_average hν hg he c hc hh hf hl t]
    obtain ⟨u,a⟩ := heat_transport_bounds hν hg he c hc hh hf t
    have k := heat_score_bound hν hg he c hc hh hl
    exact (heat_integral_derivative (heat_bound_mul u k) (heat_bound_mul a k)
      (fun y s => (heat_value_deriv hg he c hc hh hf t y s).mul_const _) (by norm_num : (0:ℝ) ∈ J)).neg
  have e := heat_amplitude_limit
    (fun _ hr => heat_correlation_derivative hν hg he c hc hh hf hl t hr) z d
  unfold gaussianCorrelation
  rw [mul_zero,Real.sqrt_zero]
  exact e

theorem gradient_short_limit : GradientShortLimit ν g ε c h :=
  gradient_short_of_heat hν hg he c hc hh (gradient_heat_limit hν hg he c hc hh)

theorem static_diffusion_stationary (t : ℝ≥0) :
    MeasurePreserving (fun z : Ph × Ω => Y t z.1 z.2) Z ρ :=
  diffusion_stationary hν hg he c hc hh (gradient_short_limit hν hg he c hc hh)
    t t ⟨t.coe_nonneg,le_rfl⟩

theorem static_diffusion_identity (t : ℝ≥0) {f l : Ph → ℝ} (hf : TG f) (hl : TG l) :
    (∫ x,f x*l x ∂ρ)-(∫ z,f (Y t z.1 z.2)*l z.1 ∂Z)=
      ∫ s in Set.Ioc (0:ℝ) t,diffusionRate ν g ε c h t f l s :=
  diffusion_finite_identity hν hg he c hc hh (gradient_short_limit hν hg he c hc hh) t hf hl

/-- The spatial estimate used in R21 §2, with no auxiliary hypothesis. -/
theorem static_gradient_covariance : GradientCovarianceBound ν g ρ :=
  gradient_covariance_of_heat hν hg he c hc hh (gradient_heat_limit hν hg he c hc hh)

end
end SlabHeat3D
