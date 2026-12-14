import SlabHeat3D.HeatStaticParts
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientComparison
import SlabHeat3D.Bonded.GradientCorrelation
import SlabHeat3D.Bonded.GradientCoupling
import SlabHeat3D.Bonded.GradientCovariance
import SlabHeat3D.Bonded.GradientCurve
import SlabHeat3D.Bonded.GradientDerivative
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientDriftAverage
import SlabHeat3D.Bonded.GradientDriftLimit
import SlabHeat3D.Bonded.GradientEnvelope
import SlabHeat3D.Bonded.GradientEvolution
import SlabHeat3D.Bonded.GradientExistence
import SlabHeat3D.Bonded.GradientGaussianStep
import SlabHeat3D.Bonded.GradientHeatLimit
import SlabHeat3D.Bonded.GradientInput
import SlabHeat3D.Bonded.GradientInvariance
import SlabHeat3D.Bonded.GradientMixCost
import SlabHeat3D.Bonded.GradientMixing
import SlabHeat3D.Bonded.GradientPair
import SlabHeat3D.Bonded.GradientPairContinuity
import SlabHeat3D.Bonded.GradientPath
import SlabHeat3D.Bonded.GradientPathMoments
import SlabHeat3D.Bonded.GradientRestart
import SlabHeat3D.Bonded.GradientShortBounds
import SlabHeat3D.Bonded.GradientStationary
import SlabHeat3D.Bonded.GradientTimeCost
import SlabHeat3D.Bonded.GradientTransition
import SlabHeat3D.Bonded.GradientWindow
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
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "H" => staticEnergy ν g ε c h

local notation "u" => staticWeight ν g ε c h
local notation "m" => staticMass ν g ε c h

/-- Log-density product rule, with the sign of the Gibbs score. -/
def heatScore (ν g ε : ℝ) (c : Conf) (h : ℝ) (l : Ph → ℝ) (x : Ph) : Ph →L[ℝ] ℝ :=
  fderiv ℝ l x-l x • fderiv ℝ (staticEnergy ν g ε c h) x

local notation "R" => heatScore ν g ε c h
include hν hg he hc hh

theorem static_weight_of_integrable {f : Ph → ℝ} (a : Integrable f ρ) :
    Integrable (fun x => u x*f x) := by
  rw [staticLaw,integrable_withDensity_iff_integrable_smul'
    ((static_weight_continuous ν g ε c h).measurable.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at a
  have p := static_mass_pos hν hg he c hc hh
  apply (a.const_mul m).congr
  refine ae_of_all _ fun x => ?_
  have q : 0≤u x/m := div_nonneg (Real.exp_pos _).le p.le
  change m*((ENNReal.ofReal (u x/m)).toReal • f x)=u x*f x
  rw [ENNReal.toReal_ofReal q,smul_eq_mul,←mul_assoc,mul_div_cancel₀ _ p.ne']

/-- Whole-space integration by parts for the actual transported test.
Only the three displayed products need be integrable. -/
theorem heat_static_parts (a : Ph) {l F : Ph → ℝ} (hl : TG l) (hf : Differentiable ℝ F)
    (i : Integrable (fun x => F x*l x) ρ)
    (j : Integrable (fun x => fderiv ℝ F x a*l x) ρ)
    (k : Integrable (fun x => F x*R l x a) ρ) :
    (∫ x,fderiv ℝ F x a*l x ∂ρ)=-(∫ x,F x*R l x a ∂ρ) := by
  letI : (volume : Measure Conf).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  letI : (volume : Measure Ph).IsAddHaarMeasure := by
    change ((volume : Measure Conf).prod volume).IsAddHaarMeasure
    infer_instance
  have hd := (static_energy_growth ν g ε c h).1.differentiable (by simp)
  have dl := hl.1.differentiable (by simp)
  have ew : u=fun x => Real.exp (-(H x)) := by
    funext x
    simp only [staticWeight,staticEnergy,energy,neg_sub]
    congr 1
    ring
  have du : Differentiable ℝ u := by rw [ew]; exact hd.neg.exp
  let B := fun x => u x*l x
  have d (x : Ph) : fderiv ℝ B x a=u x*R l x a := by
    have e : fderiv ℝ u x a= -(u x*fderiv ℝ H x a) := by
      rw [ew,fderiv_exp (f:=fun y => -(H y)) (hd x).neg,fderiv_fun_neg]
      simp
    unfold B
    rw [fderiv_fun_mul (du x) (dl x)]
    change u x*fderiv ℝ l x a+l x*fderiv ℝ u x a=u x*(fderiv ℝ l x a-l x*fderiv ℝ H x a)
    rw [e]
    ring
  have eq (G : Ph → ℝ) (x : Ph) : u x*(G x*l x)=B x*G x := by unfold B; ring
  have eq' (x : Ph) : u x*(F x*R l x a)=fderiv ℝ B x a*F x := by rw [d]; ring
  have ib := static_weight_of_integrable hν hg he c hc hh i
  have jb := static_weight_of_integrable hν hg he c hc hh j
  have kb := static_weight_of_integrable hν hg he c hc hh k
  rw [static_expectation hν hg he c hc hh,static_expectation hν hg he c hc hh]
  simp_rw [eq F] at ib
  simp_rw [eq (fun x => fderiv ℝ F x a)] at jb ⊢
  simp_rw [eq'] at kb ⊢
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable kb jb ib
    (fun x _ => (du x).mul (dl x)) (fun x _ => hf x),neg_div]

end
end SlabHeat3D.Bonded
