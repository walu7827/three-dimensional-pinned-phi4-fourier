import SlabHeat3D.StaticScore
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
import SlabHeat3D.Bonded.StaticParts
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

local notation "H" => staticEnergy ν g ε c h

theorem static_energy_direction (x v : Ph) :
    fderiv ℝ (H) x v=fderiv ℝ (energy ν g ε) x v-
      (h-1)*(∑ j,ε*(3*c j*x.1 j-x.1 j^3)*v.1 j) := by
  have a := (smooth_energy (n:=n) (M:=M) ν g ε).differentiable (by simp) x
  have b := (tilt_growth ε c).1.differentiable (by simp) x
  unfold staticEnergy
  rw [fderiv_fun_sub a (b.const_mul _),(b.hasFDerivAt.const_mul (h-1)).fderiv,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,tilt_phase_direction]

theorem static_position_score (x : Ph) (i : I) :
    fderiv ℝ (H) x (Pi.single i 1,0) =
      (K *ᵥ x.1) i+3*(1-h)*ε*c i*x.1 i+h*ε*x.1 i^3 := by
  rw [static_energy_direction]
  change positionD i (energy ν g ε) x-_=_
  rw [physical_quartic_force_difference,physical_harmonic_stiffness_force]
  simp [Pi.single_apply,mul_ite]
  ring

theorem static_momentum_score (x : Ph) (i : I) :
    fderiv ℝ (H) x (0,Pi.single i 1) = x.2 i := by
  rw [static_energy_direction]
  simpa using momentumD_energy ν g ε i x

include hν hg he hc hh in
theorem static_momentum_recursion (i : I) (k : ℕ) :
    (∫ x,x.2 i^(k+2) ∂μ h)=((k:ℝ)+1)*(∫ x,x.2 i^k ∂μ h) := by
  let L : Ph →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ Conf Conf)
  have a (x : Ph) : fderiv ℝ (fun y : Ph => y.2 i^(k+1)) x (0,Pi.single i 1)=
      ((k:ℝ)+1)*x.2 i^k := by
    change fderiv ℝ (fun y => L y^(k+1)) x _=_
    rw [(L.hasFDerivAt.pow _).fderiv]
    simp [L]
  have e := static_parts hν hg he c hc hh (0,Pi.single i 1)
    (f:=fun x => x.2 i^(k+1)) ((phase_momentum_temperate i).pow _)
  simp_rw [a,static_momentum_score,←pow_succ] at e
  rwa [←integral_const_mul,eq_comm]


end
end SlabHeat3D.Bonded
