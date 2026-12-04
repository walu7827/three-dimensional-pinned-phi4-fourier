import SlabHeat3D.GradientGaussianStep
namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "A" => gradientTransition ν g ε c h

/-- Weak Laplacian term left in R7 (58). For the transported test the
Gibbs integration by parts must give minus the gradient pairing minus
the drift term. Only a Gaussian translation acts over the short interval. -/
def GradientHeatLimit (ν g ε : ℝ) (c : Conf) (h : ℝ) : Prop :=
  ∀ (f l : Ph → ℝ),TG f → TG l → ∀ t : ℝ≥0,0<t →
    Tendsto (fun s : ℝ =>
      (gaussianCorrelation ν g ε c h f l t s-gaussianCorrelation ν g ε c h f l t 0)/s)
      (𝓝[>] 0) (𝓝 (-diffusionRate ν g ε c h t f l t-diffusionDriftTerm ν g ε c h f l t))

include hν hg he hc hh
theorem gradient_short_of_heat (heat : GradientHeatLimit ν g ε c h) :
    GradientShortLimit ν g ε c h := by
  intro f l hf hl t ht
  have z : A f l t 0=gaussianCorrelation ν g ε c h f l t 0 := by
    rw [←translated_eq_gaussian hν hg he c hc hh hf hl t le_rfl]
    unfold gradientTransition translatedCorrelation
    simp only [gradient_state_zero hg he c hc hh,gradientTranslation,sub_self,add_zero]
  have a := (diffusion_drift_average hν hg he c hc hh hf hl t).add (heat f l hf hl t ht)
  rw [add_comm,sub_add_cancel] at a
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [translated_eq_gaussian hν hg he c hc hh hf hl t (le_of_lt (show 0<s from hs)),z]
  ring

/-- In particular no independent assumption on stationarity remains. -/
theorem gradient_covariance_of_heat (heat : GradientHeatLimit ν g ε c h) :
    GradientCovarianceBound ν g ρ :=
  gradient_covariance_of_short_limit hν hg he c hc hh
    (gradient_short_of_heat hν hg he c hc hh heat)

end
end SlabHeat3D
