import SlabHeat3D.StaticGradientBound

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
local notation "P" => gradientNoiseLaw n M
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "Y" => gradientState ν g ε c h
local notation "Z" => Measure.prod ρ P
local notation "N" => gradientNoiseRecord (n:=n) (M:=M)
local notation "R" => heatScore ν g ε c h

local notation "D" => diffusionRate ν g ε c h

include hν hg he hc hh
theorem static_rate_integrable {f l : Ph → ℝ} (hf : TG f) (hl : TG l) :
    IntegrableOn (fun s : ℝ => D s.toNNReal f l s.toNNReal) (Set.Ioi 0) := by
  have a : ContinuousOn (fun s : ℝ => D s.toNNReal f l s.toNNReal) (Set.Ioi 0) := by
    intro s hs
    let t := s.toNNReal+1
    have p : 0<s := hs
    have e : s<(t:ℝ) := by simp [t,Real.coe_toNNReal _ p.le]
    have u := (diffusion_continuous hν hg he c hc hh t hf hl).2.congr
      (fun r hr => (diffusion_rate_horizon hg he c hc hh t f l hr).symm)
    exact (u.continuousAt (Icc_mem_nhds p e)).continuousWithinAt
  have k := (gradient_cost_integral hν hg
    (positionSize ρ f) (momentumSize ρ f) (positionSize ρ l) (momentumSize ρ l)).1
  apply k.integrable.mono' (a.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have p : 0<s := hs
  have st : s ∈ W (s.toNNReal:ℝ) := ⟨p.le,(Real.coe_toNNReal _ p.le).symm.le⟩
  rw [Real.norm_eq_abs,←diffusion_rate_horizon hg he c hc hh s.toNNReal f l st]
  exact stationary_gradient_pair hν hg he c hc hh P (N s.toNNReal) st
    (diffusion_stationary hν hg he c hc hh (gradient_short_limit hν hg he c hc hh) _ _ st) hf hl

theorem static_covariance_integral {f l : Ph → ℝ} (hf : TG f) (hl : TG l) :
    (∫ x,f x*l x ∂ρ)-(∫ x,f x ∂ρ)*(∫ x,l x ∂ρ)=
      ∫ s in Set.Ioi (0:ℝ),D s.toNNReal f l s.toNNReal := by
  have a := gradient_correlation_limit hν hg he c hc hh P N
    (diffusion_stationary hν hg he c hc hh (gradient_short_limit hν hg he c hc hh)) hf hl
  have d := intervalIntegral_tendsto_integral_Ioi 0
    (static_rate_integrable hν hg he c hc hh hf hl) (tendsto_natCast_atTop_atTop («R»:=ℝ))
  apply tendsto_nhds_unique ((a.const_sub (∫ x,f x*l x ∂ρ)).congr ?_) d
  intro k
  have e := static_diffusion_identity hν hg he c hc hh (k:ℝ≥0) hf hl
  change (∫ x,f x*l x ∂ρ)-(∫ z,f (Y k z.1 z.2)*l z.1 ∂Z)=_
  rw [e,NNReal.coe_natCast,intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤k)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  exact diffusion_rate_horizon hg he c hc hh k f l ⟨hs.1.le,by simpa using hs.2⟩

end
end SlabHeat3D
