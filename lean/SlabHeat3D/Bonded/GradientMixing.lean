import SlabHeat3D.GradientMixing
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientComparison
import SlabHeat3D.Bonded.GradientCoupling
import SlabHeat3D.Bonded.GradientCurve
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientExistence
import SlabHeat3D.Bonded.GradientInput
import SlabHeat3D.Bonded.GradientMixCost
import SlabHeat3D.Bonded.GradientPair
import SlabHeat3D.Bonded.GradientPath
import SlabHeat3D.Bonded.HartreePhysicalDrift
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.IntegratedBareHeat
import SlabHeat3D.Bonded.LatticePolynomial
import SlabHeat3D.Bonded.Nonexplosion
import SlabHeat3D.Bonded.PotentialWork
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.PreparedMoment
import SlabHeat3D.Bonded.QuarticHessian
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.SlabHeatOrder
import SlabHeat3D.Bonded.SlabParabolic
import SlabHeat3D.Bonded.SlabStiffnessRows
import SlabHeat3D.Bonded.StaticInterpolation
import SlabHeat3D.Bonded.StaticNormalization
import SlabHeat3D.Bonded.StaticParts
import SlabHeat3D.Bonded.StaticScore
import SlabHeat3D.Bonded.SupportPairs
import SlabHeat3D.Bonded.Trajectory
namespace SlabHeat3D.Bonded
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open scoped ContDiff NNReal
variable {T : ℝ≥0}
local notation "J" => Set.Icc (0:ℝ) (T:ℝ)
local notation "R" => ThermalRecord n M T
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)

open ProbabilityTheory
local notation "ρ" => staticLaw ν g ε c h
local notation "E" => gradientEndpoint ν g ε c h
local notation "TG" => Function.HasTemperateGrowth
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

include hν hg he hc hh
theorem gradient_endpoint_contraction (w : R) (x y : Ph) {s : ℝ} (hs : s ∈ J) :
    ‖E w s x-E w s y‖≤gradientMixRate ν s*‖x-y‖ := by
  have a := gradient_same_drive hν hg he c hc hh
    (gradient_path_record hg he c hc hh w x) (gradient_path_record hg he c hc hh w y) hs
  unfold gradientEndpoint gradientMixRate
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,a.2,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Prod.norm_def,Prod.fst_sub,Prod.snd_sub,add_mul]
  refine max_le (a.1.trans ?_) ?_
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_left ..) (Real.exp_pos _).le).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (mul_le_mul_of_nonneg_left (le_max_right ..) (Real.exp_pos _).le).trans
      (le_add_of_nonneg_left (by positivity))

theorem gradient_correlation_decay {f l : Ph → ℝ} (hf : TG f) (hl : TG l) :
    ∃ C : ℝ,∀ (T : ℝ≥0) (w : Ω → ThermalRecord n M T) (s : ℝ),s ∈ W T →
      MeasurePreserving (fun z : Ph × Ω => E (w z.2) s z.1) ((ρ).prod P) ρ →
      |(∫ z,f (E (w z.2) s z.1)*l z.1 ∂((ρ).prod P))-(∫ a,f a ∂ρ)*(∫ a,l a ∂ρ)|≤
        gradientMixRate ν s*C := by
  letI := static_probability hν hg he c hc hh
  obtain ⟨A,ha,bd⟩ := gradient_mix_cost hf hl
  refine ⟨4*(∫ a,A a ∂ρ),?_⟩
  intro L w s hs hy
  let Z := (ρ).prod P
  let μ := (ρ).prod Z
  let U := fun z : Ph × Ω => E (w z.2) s z.1
  let X := fun z : Ph × (Ph × Ω) => (z.1,z.2.2)
  have hx : MeasurePreserving X μ Z := (MeasurePreserving.id ρ).prod measurePreserving_snd
  have hz : MeasurePreserving Prod.snd μ Z := measurePreserving_snd
  have h₁ : MeasurePreserving Prod.fst Z ρ := measurePreserving_fst
  have u : MeasurePreserving U Z ρ := hy
  have mf := hf.1.continuous.measurable
  have ml := hl.1.continuous.measurable
  have iA := static_integrable hν hg he c hc hh ha
  have m {k : Ph → ℝ} (hk : TG k) : MemLp k 2 ρ :=
    (memLp_two_iff_integrable_sq hk.1.continuous.aestronglyMeasurable).mpr
      (static_integrable hν hg he c hc hh (hk.pow 2))
  have a := ((m hf).comp_measurePreserving (u.comp hx)).integrable_mul
    ((m hl).comp_measurePreserving (h₁.comp hx))
  have d := ((m hf).comp_measurePreserving (u.comp hz)).integrable_mul
    ((m hl).comp_measurePreserving (h₁.comp hx))
  have first : (∫ z,f (U (X z))*l z.1 ∂μ)=∫ z,f (U z)*l z.1 ∂Z :=
    hx.hasLaw.integral_comp ((mf.comp u.measurable).mul
      (ml.comp measurable_fst)).aestronglyMeasurable
  have second : (∫ z,f (U z.2)*l z.1 ∂μ)=(∫ a,f a ∂ρ)*(∫ a,l a ∂ρ) := by
    rw [←u.hasLaw.integral_comp mf.aestronglyMeasurable,mul_comm]
    simpa only [mul_comm] using (integral_prod_mul (μ:=ρ) (ν:=Z) l (fun z => f (U z)))
  have ia {v : Ph × (Ph × Ω) → Ph} (p : MeasurePreserving v μ ρ) :
      Integrable (fun z => A (v z)) μ ∧ (∫ z,A (v z) ∂μ)=∫ a,A a ∂ρ :=
    ⟨p.integrable_comp_of_integrable iA,p.hasLaw.integral_comp iA.aestronglyMeasurable⟩
  have a₁ := ia (h₁.comp hx)
  have a₂ := ia (h₁.comp hz)
  have a₃ := ia (u.comp hx)
  have a₄ := ia (u.comp hz)
  let B := fun z => A (X z).1+A z.2.1+A (U (X z))+A (U z.2)
  have bi : Integrable B μ := ((a₁.1.add a₂.1).add a₃.1).add a₄.1
  have be : (∫ z,B z ∂μ)=4*(∫ a,A a ∂ρ) := by
    change (∫ z,A ((Prod.fst ∘ X) z)+A ((Prod.fst ∘ Prod.snd) z)+
      A ((U ∘ X) z)+A ((U ∘ Prod.snd) z) ∂μ)=_
    erw [integral_add ((a₁.1.add a₂.1).add a₃.1) a₄.1,
      integral_add (a₁.1.add a₂.1) a₃.1,integral_add a₁.1 a₂.1,a₁.2,a₂.2,a₃.2,a₄.2]
    ring
  change |(∫ z,f (U z)*l z.1 ∂Z)-_|≤_
  rw [←first,←second,←integral_sub (show Integrable (fun z => f (U (X z))*l z.1) μ from a)
    (show Integrable (fun z => f (U z.2)*l z.1) μ from d),←be,←integral_const_mul,
    ←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (bi.const_mul _) (ae_of_all _ _)
  intro z
  rw [Real.norm_eq_abs,←sub_mul]
  exact bd z.1 z.2.1 _ _ _ (by unfold gradientMixRate; positivity)
    (gradient_endpoint_contraction hν hg he c hc hh (w z.2.2) _ _ hs)

end
end SlabHeat3D.Bonded
