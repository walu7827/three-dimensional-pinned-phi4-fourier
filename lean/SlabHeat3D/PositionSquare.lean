import SlabHeat3D.PositionWard
import SlabHeat3D.TrialCombination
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

include hν hg he in
theorem position_weighted_square (z : Conf) {f : I → Ph → ℝ}
    (hf : ∀ i, Function.HasTemperateGrowth (f i)) :
    (∫ x,(∑ i,z i*f i x)^2 ∂G)=∑ i,∑ j,z i*z j*(∫ x,f i x*f j x ∂G) := by
  have t (i j) : Integrable (fun x => z i*z j*(f i x*f j x)) G :=
    (position_test_integrable hν hg he ((hf i).mul (hf j))).const_mul _
  have e (x : Ph) : (∑ i,z i*f i x)^2=∑ i,∑ j,z i*z j*(f i x*f j x) := by
    rw [sq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => t i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => t i j)]
  simp_rw [integral_const_mul]

theorem symmetric_envelope_bound {α : Type*} [Fintype α] (z : α → ℝ)
    (A D : α → α → ℝ) (h : ∀ i j,|A i j|≤D i j)
    (hs : ∀ i j,D j i=D i j) (d : ℝ) (hd : ∀ i, (∑ j,D i j)=d) :
    (∑ i,∑ j,z i*z j*A i j)≤d*∑ i,z i^2 := by
  have t (i j) : z i*z j*A i j≤z i^2*D i j/2+z j^2*D j i/2 := by
    have v := mul_le_mul_of_nonneg_right (abs_le.mp (h i j)).2 (sq_nonneg (z i+z j))
    have w := mul_le_mul_of_nonneg_right (abs_le.mp (h i j)).1 (sq_nonneg (z i-z j))
    rw [hs i j]
    linarith only [v,w]
  have e : (∑ i,∑ j,z i^2*D i j/2)=d*(∑ i,z i^2)/2 := by
    simp_rw [←Finset.sum_div,←Finset.mul_sum,hd,←Finset.sum_mul,mul_comm _ d]
  apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => t i j).trans
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => z j^2*D j i/2),e]
  linarith


end
end SlabHeat3D
