import SlabHeat3D.StaticInterpolation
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

def staticWeight (ν g ε : ℝ) (c : Conf) (h : ℝ) (x : Ph) :=
  Real.exp (-hamiltonian ν g ε x.1 x.2+(h-1)*tiltEnergy ε c x.1)

def staticMass (ν g ε : ℝ) (c : Conf) (h : ℝ) := ∫ x,staticWeight ν g ε c h x

def staticLaw (ν g ε : ℝ) (c : Conf) (h : ℝ) : Measure Ph :=
  volume.withDensity fun x => ENNReal.ofReal (staticWeight ν g ε c h x/staticMass ν g ε c h)

theorem static_weight_continuous (ν g ε : ℝ) (c : Conf) (h : ℝ) :
    Continuous (staticWeight ν g ε c h) := by
  unfold staticWeight hamiltonian potential tiltEnergy
  fun_prop

include he in
theorem static_weight_domination (ν g : ℝ) (c : Conf) (hc : ∀ i,0≤c i)
    {h : ℝ} (hh : h ∈ J₀) (x : Ph) :
    staticWeight ν g ε c h x≤weight ν g 0 x.1 x.2 := by
  have e : hamiltonian ν g ε x.1 x.2=hamiltonian ν g 0 x.1 x.2+
      ∑ i,ε*x.1 i^4/4 := by
    simp only [hamiltonian,potential,zero_mul,zero_div,add_zero,Finset.sum_add_distrib]
    ring
  rw [staticWeight,weight,Real.exp_le_exp,e]
  have t : (h-1)*tiltEnergy ε c x.1≤∑ i,ε*x.1 i^4/4 := by
    rw [tiltEnergy,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have u := mul_nonneg (sub_nonneg.mpr hh.2)
      (mul_nonneg he (mul_nonneg (hc i) (sq_nonneg (x.1 i))))
    have v := mul_nonneg hh.1 (mul_nonneg he (show 0≤x.1 i^4 by positivity))
    linarith only [u,v]
  linarith only [t]

include hν hg he in
theorem static_weight_integrable (c : Conf) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ J₀)
    {f : Ph → ℝ} (hf : TG f) :
    Integrable (fun x => staticWeight ν g ε c h x*f x) := by
  apply (physical_temperate_integrable hν hg (le_refl (0:ℝ)) hf).2.mono
    (((static_weight_continuous ν g ε c h).mul hf.1.continuous).aestronglyMeasurable)
  apply ae_of_all
  intro x
  simp only [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
  rw [abs_of_pos (show 0<staticWeight ν g ε c h x from Real.exp_pos _),
    abs_of_pos (show 0<weight ν g 0 x.1 x.2 from Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (static_weight_domination he ν g c hc hh x) (abs_nonneg _)


end
end SlabHeat3D.Bonded
