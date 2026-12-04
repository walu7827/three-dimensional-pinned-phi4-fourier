import SlabHeat3D.CubicGreen
import SlabHeat3D.PositionSquare
import SlabHeat3D.NativeHartreeEnergy
import SlabHeat3D.TrajectoryGenerator
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)

def cubicDirection (c z : Conf) (x : Ph) := ∑ i,z i*centeredCubic c i x
def linearPosition (y : Conf) (x : Ph) := y ⬝ᵥ x.1

theorem cubic_direction_growth (c z : Conf) : Function.HasTemperateGrowth (cubicDirection c z) :=
  trial_sum_growth Finset.univ z (centered_cubic_growth c)

theorem linear_position_growth (y : Conf) : Function.HasTemperateGrowth (linearPosition y) :=
  trial_sum_growth Finset.univ y phase_position_temperate

include hν hg he in
theorem cubic_direction_square (c z : Conf) (hc : ∀ i,0≤c i ∧ c i≤1/ν^2) :
    (∫ x,cubicDirection c z x^2 ∂G)≤24/ν^6*∑ i,z i^2 := by
  unfold cubicDirection
  rw [position_weighted_square hν hg he z (centered_cubic_growth c)]
  apply symmetric_envelope_bound z _ _ (centered_cubic_green hν hg he c hc)
  · intro i j
    rw [bare_green_swap hν hg i j]
  · intro i
    rw [←Finset.mul_sum,bare_green_mass hν hg]
    ring

theorem true_direction_score (ν g ε : ℝ) (c z : Conf) (x : Ph) :
    fderiv ℝ (energy ν g ε) x (z,0)=
      linearPosition (hartreeMatrix ν g ε c *ᵥ z) x+ε*cubicDirection c z x := by
  have a (i : I) : positionD i (energy ν g ε) x =
      (hartreeMatrix ν g ε c *ᵥ x.1) i+ε*centeredCubic c i x := by
    rw [physical_quartic_force_difference,physical_harmonic_stiffness_force]
    simp only [hartreeMatrix,add_mulVec,Pi.add_apply,mulVec_diagonal,centeredCubic]
    ring
  rw [fderiv_phase_sum,linearPosition,dotProduct_comm,
    open_hartree_pair_symmetric ν g ε c x.1 z]
  simp only [a,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,cubicDirection,
    dotProduct,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem position_difference_direction {f h : Ph → ℝ}
    (hf : Function.HasTemperateGrowth f) (hh : Function.HasTemperateGrowth h)
    (a : ℝ) (x v : Ph) :
    fderiv ℝ (fun y => f y-a*h y) x v=fderiv ℝ f x v-a*fderiv ℝ h x v := by
  have df := hf.1.differentiable (by simp) x
  have dh := hh.1.differentiable (by simp) x
  change fderiv ℝ (fun y => f y-a • h y) x v=_
  have dm : DifferentiableAt ℝ (fun y => a • h y) x := dh.const_smul a
  rw [fderiv_fun_sub df dm,fderiv_fun_const_smul dh]
  rfl

theorem linear_position_direction (y z : Conf) (x : Ph) :
    fderiv ℝ (linearPosition y) x (z,0)=y ⬝ᵥ z := by
  have d (i : I) : fderiv ℝ (fun u : Ph => u.1 i) x (z,0)=z i := by
    simpa using position_power_direction i 1 x z
  unfold linearPosition dotProduct
  rw [trial_sum_direction _ _ phase_position_temperate]
  simp_rw [d]

theorem cubic_position_direction (c z : Conf) (x : Ph) :
    fderiv ℝ (cubicDirection c z) x (z,0)=3*∑ i,z i^2*(x.1 i^2-c i) := by
  unfold cubicDirection
  rw [trial_sum_direction _ _ (centered_cubic_growth c),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have d : fderiv ℝ (fun u : Ph => u.1 i) x (z,0)=z i := by
    simpa using position_power_direction i 1 x z
  unfold centeredCubic
  rw [position_difference_direction (f:=fun u : Ph => u.1 i^3)
    ((phase_position_temperate i).pow 3) (phase_position_temperate i),
    position_power_direction,d]
  norm_num
  ring


end
end SlabHeat3D
