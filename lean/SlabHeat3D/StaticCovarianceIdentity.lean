import SlabHeat3D.StaticSemigroup
import SlabHeat3D.StaticTimeIntegral

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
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
local notation "Z" => Measure.prod ρ P
local notation "N" => gradientNoiseRecord (n:=n) (M:=M)
local notation "F" => heatTransport ν g ε c h

local notation "T" => staticSemigroup ν g ε c h
include hν hg he hc hh

theorem static_pair_integrable {f l : Ph → ℝ} (hf : TG f) (hl : TG l) (t : ℝ≥0) :
    Integrable (fun z => gradientPair ν g ε c h f l t z.1 (N t z.2)) Z := by
  have a := (stationary_gradient_cost hν hg he c hc hh measurePreserving_fst
    (static_diffusion_stationary hν hg he c hc hh t) hf hl t.coe_nonneg).1
  have d := (continuous_gradient_pair (ν:=ν) («T»:=t) hg he c hc hh hf hl).comp
    ((continuous_const (y:=(t:ℝ))).prodMk continuous_id)
  have m : Measurable (fun z : Ph × Ω => (z.1,N t z.2)) :=
    measurable_fst.prodMk ((gradient_noise_measurable t).comp measurable_snd)
  apply a.mono' (d.measurable.comp m).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs]
  exact gradient_pair_bound hν hg he c hc hh hf l _ _ ⟨t.coe_nonneg,le_rfl⟩

theorem static_rate_semigroup {f l : Ph → ℝ} (hf : TG f) (hl : TG l) (t : ℝ≥0) :
    diffusionRate ν g ε c h t f l t=
      ∫ x,∑ i,(positionD i (T t f) x*positionD i l x+
        momentumD i (T t f) x*momentumD i l x) ∂ρ := by
  letI := static_probability hν hg he c hc hh
  unfold diffusionRate
  rw [integral_prod _ (static_pair_integrable hν hg he c hc hh hf hl t)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  obtain ⟨a,d⟩ := static_semigroup_derivative hν hg he c hc hh hf t x
  let G := fun w => fderiv ℝ (F f t w) x
  have i (q : Ph) : Integrable (fun w => G w q) P :=
    (ContinuousLinearMap.apply ℝ ℝ q).integrable_comp a
  let q := fun j : I => ((Pi.single j 1,0) : Ph)
  let p := fun j : I => momentumDirection j
  change (∫ w,∑ j,(G w (q j)*positionD j l x+G w (p j)*momentumD j l x) ∂P)=
    ∑ j,(fderiv ℝ (T t f) x (q j)*positionD j l x+
      fderiv ℝ (T t f) x (p j)*momentumD j l x)
  have m (j : I) : Integrable (fun w => G w (q j)*positionD j l x+
      G w (p j)*momentumD j l x) P :=
    ((i (q j)).mul_const _).add ((i (p j)).mul_const _)
  rw [d.fderiv,integral_finset_sum _ (fun j _ => m j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_add ((i (q j)).mul_const _) ((i (p j)).mul_const _),
    integral_mul_const,integral_mul_const,ContinuousLinearMap.integral_apply a,
    ContinuousLinearMap.integral_apply a]

/-- R7 §2, the covariance identity on the full half-line with the
derivatives of the averaged semigroup, and absolute integrability. -/
theorem static_semigroup_covariance {f l : Ph → ℝ} (hf : TG f) (hl : TG l) :
    let D := fun s : ℝ => ∫ x,∑ i,
      (positionD i (T s.toNNReal f) x*positionD i l x+
       momentumD i (T s.toNNReal f) x*momentumD i l x) ∂ρ
    IntegrableOn D (Set.Ioi 0) ∧
    (∫ x,f x*l x ∂ρ)-(∫ x,f x ∂ρ)*(∫ x,l x ∂ρ)=∫ s in Set.Ioi (0:ℝ),D s := by
  simpa only [static_rate_semigroup hν hg he c hc hh hf hl] using
    And.intro (static_rate_integrable hν hg he c hc hh hf hl)
      (static_covariance_integral hν hg he c hc hh hf hl)

end
end SlabHeat3D
