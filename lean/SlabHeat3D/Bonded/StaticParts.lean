import SlabHeat3D.StaticParts
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.HartreePhysicalDrift
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.LatticePolynomial
import SlabHeat3D.Bonded.Nonexplosion
import SlabHeat3D.Bonded.PotentialWork
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.PreparedMoment
import SlabHeat3D.Bonded.QuarticHessian
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.StaticInterpolation
import SlabHeat3D.Bonded.StaticNormalization
import SlabHeat3D.Bonded.Trajectory
namespace SlabHeat3D.Bonded
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "J₀" => Set.Icc (0:ℝ) 1
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ J₀)
local notation "w" => staticWeight ν g ε c
local notation "Z" => staticMass ν g ε c
local notation "μ" => staticLaw ν g ε c

def staticEnergy (ν g ε : ℝ) (c : Conf) (h : ℝ) (x : Ph) :=
  energy ν g ε x-(h-1)*tiltEnergy ε c x.1

local notation "H" => staticEnergy ν g ε c h

theorem static_energy_growth (ν g ε : ℝ) (c : Conf) (h : ℝ) :
    TG (staticEnergy ν g ε c h) :=
  (phase_energy_temperate ν g ε).sub ((Function.HasTemperateGrowth.const _).mul (tilt_growth ε c))

include hν hg he hc hh

theorem static_integrable {f : Ph → ℝ} (hf : TG f) : Integrable f (μ h) := by
  rw [staticLaw,integrable_withDensity_iff_integrable_smul'
    ((static_weight_continuous ν g ε c h).measurable.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply ((static_weight_integrable hν hg he c hc hh hf).div_const (Z h)).congr
  apply ae_of_all
  intro x
  have hn : 0≤w h x/Z h := div_nonneg (Real.exp_pos _).le (static_mass_pos hν hg he c hc hh).le
  change w h x*f x/Z h=(ENNReal.ofReal (w h x/Z h)).toReal • f x
  rw [ENNReal.toReal_ofReal hn,smul_eq_mul]
  ring

/-- Integration by parts on the whole interpolation, with its own partition function. -/
theorem static_parts (v : Ph) {f : Ph → ℝ} (hf : TG f) :
    (∫ x,fderiv ℝ f x v ∂μ h)=∫ x,f x*fderiv ℝ (H) x v ∂μ h := by
  letI : (volume : Measure Conf).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  letI : (volume : Measure Ph).IsAddHaarMeasure := by
    change ((volume : Measure Conf).prod volume).IsAddHaarMeasure
    infer_instance
  have ht := static_energy_growth ν g ε c h
  have hd := ht.1.differentiable (by simp)
  have ew : (w h)=fun x => Real.exp (-(H x)) := by
    funext x
    simp only [staticWeight,staticEnergy,energy,neg_sub]
    congr 1
    ring
  have dw (x : Ph) : fderiv ℝ (w h) x v= -(w h x*fderiv ℝ (H) x v) := by
    rw [ew,fderiv_exp (f:=fun y => -(H y)) (hd x).neg,fderiv_fun_neg]
    simp
  have hi : Integrable (fun x => fderiv ℝ (w h) x v*f x) := by
    apply (static_weight_integrable hν hg he c hc hh
      (hf.mul (phase_direction_temperate ht v))).neg.congr
    apply ae_of_all
    intro x
    change -(w h x*(f x*fderiv ℝ (H) x v))=fderiv ℝ (w h) x v*f x
    rw [dw]
    ring
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi
    (static_weight_integrable hν hg he c hc hh (phase_direction_temperate hf v))
    (static_weight_integrable hν hg he c hc hh hf)
    (fun x _ => by rw [ew]; exact (hd x).neg.exp)
    (fun x _ => hf.1.differentiable (by simp) x)
  rw [static_expectation hν hg he c hc hh,static_expectation hν hg he c hc hh,e,←integral_neg]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [dw]
  ring


end
end SlabHeat3D.Bonded
