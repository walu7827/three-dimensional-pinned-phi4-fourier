import SlabHeat3D.StaticMaximum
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

include hν hg he hc hh

/-- The two additional terms in the interpolated force have a good sign
after testing with an odd power, uniformly up to both endpoints. -/
theorem static_maximum_test (i : I) (k : ℕ) :
    (K *ᵥ fun j => ∫ x,x.1 i^(2*k+1)*x.1 j ∂μ h) i ≤
      ((2*k:ℕ)+1:ℝ)*(∫ x,x.1 i^(2*k) ∂μ h) := by
  let m := 2*k+1
  let v : Ph := (Pi.single i 1,0)
  let H := staticEnergy ν g ε c h
  have hf := (phase_position_temperate i).pow m
  have e := static_parts hν hg he c hc hh v (f:=fun x => x.1 i^m) hf
  dsimp only [v] at e
  simp_rw [position_power_direction,Pi.single_eq_same,mul_one] at e
  rw [integral_const_mul] at e
  have hi (j : I) : Integrable (fun x => K i j*(x.1 i^m*x.1 j)) (μ h) :=
    (static_integrable hν hg he c hc hh (hf.mul (phase_position_temperate j))).const_mul _
  have a : Integrable (fun x => x.1 i^m*fderiv ℝ H x v) (μ h) :=
    static_integrable hν hg he c hc hh
      (hf.mul (phase_direction_temperate (static_energy_growth ν g ε c h) v))
  have b := integral_mono (integrable_finset_sum _ (fun j _ => hi j)) a (by
    intro x
    dsimp only [H,v]
    rw [static_position_score]
    have t : (∑ j,K i j*(x.1 i^m*x.1 j))=x.1 i^m*(K *ᵥ x.1) i := by
      rw [mulVec,dotProduct,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [t,show x.1 i^m=x.1 i^(2*k)*x.1 i from pow_succ _ _]
    have p : 0≤x.1 i^(2*k) := by rw [pow_mul]; positivity
    have q := mul_nonneg p (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (show (0:ℝ)≤3 by norm_num) (sub_nonneg.mpr hh.2)) he) (hc i))
      (sq_nonneg (x.1 i)))
    have r := mul_nonneg p (mul_nonneg (mul_nonneg hh.1 he)
      (show 0≤x.1 i^4 by positivity))
    linarith only [q,r])
  rw [integral_finset_sum _ (fun j _ => hi j)] at b
  simp_rw [integral_const_mul] at b
  simpa [m,Nat.cast_add] using b.trans_eq e.symm

/-- R7 §2. Choose a maximizer at the new even exponent. Hölder makes
the column of mixed moments maximal at the same site. -/
theorem static_position_recursion (k : ℕ) :
    ∃ i : I,∀ j : I,ν^2*(∫ x,x.1 j^(2*(k+1)) ∂μ h)≤
      ((2*k:ℕ)+1:ℝ)*(∫ x,x.1 i^(2*k) ∂μ h) := by
  let m := 2*k+1
  let U := fun i : I => ∫ x,x.1 i^(m+1) ∂μ h
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ U Finset.univ_nonempty
  have hm (j : I) : U j≤U i := hi j (Finset.mem_univ _)
  let V := fun j : I => ∫ x,x.1 i^m*x.1 j ∂μ h
  have ev : V i=U i := by simp only [V,U,pow_succ _ m]
  have even : Even (m+1) := ⟨k+1,by unfold m; omega⟩
  have ha (j : I) : Integrable (fun x => |x.1 j|^(m+1)) (μ h) := by
    simp_rw [even.pow_abs]
    exact static_integrable hν hg he c hc hh ((phase_position_temperate j).pow _)
  have hb (j : I) : V j≤V i := by
    rw [ev]
    have t := mixed_power_le_max (f:=fun x : Ph => x.1 i) (g:=fun x => x.1 j) m
      (ha i) (ha j) (by simpa only [even.pow_abs] using hm j)
      (static_integrable hν hg he c hc hh
        (((phase_position_temperate i).pow m).mul (phase_position_temperate j)))
    simpa only [even.pow_abs] using t
  have d := open_hartree_minimum ν g 0 hg 0 (-V) i
    (fun j => neg_le_neg (hb j))
  simp only [mulVec_neg,Pi.neg_apply,zero_mul,mul_zero,add_zero,mul_neg,neg_le_neg_iff] at d
  refine ⟨i,fun j => ?_⟩
  rw [show 2*(k+1)=m+1 by unfold m; omega]
  exact (mul_le_mul_of_nonneg_left (hm j) (sq_nonneg ν)).trans
    ((ev ▸ d : ν^2*U i≤(K *ᵥ V) i).trans (static_maximum_test hν hg he c hc hh i k))


end
end SlabHeat3D.Bonded
