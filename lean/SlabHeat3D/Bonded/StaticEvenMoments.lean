import SlabHeat3D.StaticEvenMoments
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
import SlabHeat3D.Bonded.StaticMaximum
import SlabHeat3D.Bonded.StaticNormalization
import SlabHeat3D.Bonded.StaticParts
import SlabHeat3D.Bonded.StaticScore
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

include hν hg he hc hh in
theorem static_position_even_moment (k : ℕ) (j : I) :
    (∫ x,x.1 j^(2*k) ∂μ h)≤∏ l ∈ Finset.range k,(((2*l:ℕ)+1:ℝ)/ν^2) := by
  letI := static_probability hν hg he c hc hh
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    obtain ⟨i,hi⟩ := static_position_recursion hν hg he c hc hh k
    rw [Finset.prod_range_succ,←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (mul_comm _ _).le.trans ((hi j).trans
      ((mul_le_mul_of_nonneg_left (ih i) (by positivity)).trans_eq (mul_comm _ _)))

include hν hg he hc hh in
theorem static_momentum_even_moment (k : ℕ) (j : I) :
    (∫ x,x.2 j^(2*k) ∂μ h)=∏ l ∈ Finset.range k,((2*l:ℕ)+1:ℝ) := by
  letI := static_probability hν hg he c hc hh
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,static_momentum_recursion hν hg he c hc hh,ih,Finset.prod_range_succ,mul_comm]

include hν hg he hc hh in
theorem static_even_moments (k : ℕ) (j : I) :
    (∫ x,x.1 j^(2*k) ∂μ h)≤momentScale ν k^k ∧
    (∫ x,x.2 j^(2*k) ∂μ h)≤momentScale ν k^k := by
  have a (l : ℕ) (hl : l ∈ Finset.range k) :
      ((2*l:ℕ)+1:ℝ)≤2*k+1 := by
    push_cast
    gcongr
    exact (Finset.mem_range.mp hl).le
  have b : 0≤1/ν^2 := by positivity
  constructor
  · apply (static_position_even_moment hν hg he c hc hh k j).trans
    have t := Finset.prod_le_prod (s:=Finset.range k)
      (f:=fun l => ((2*l:ℕ)+1:ℝ)/ν^2) (g:=fun _ => momentScale ν k)
      (fun _ _ => by positivity) (fun l hl => by
        dsimp only
        rw [div_eq_mul_one_div,mul_comm,momentScale]
        exact mul_le_mul (by linarith) (a l hl) (by positivity) (by positivity))
    simpa using t
  · rw [static_momentum_even_moment hν hg he c hc hh]
    have t := Finset.prod_le_prod (s:=Finset.range k)
      (f:=fun l => ((2*l:ℕ)+1:ℝ)) (g:=fun _ => momentScale ν k)
      (fun _ _ => by positivity) (fun l hl =>
        (a l hl).trans (le_mul_of_one_le_left (by positivity) (by linarith)))
    simpa using t


end
end SlabHeat3D.Bonded
