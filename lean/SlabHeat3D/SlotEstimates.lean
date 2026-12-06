import SlabHeat3D.SlotSizes
import SlabHeat3D.TwoPositionReturn
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

theorem slot_metric_abs {X : Type*} [Fintype X] {k : ℕ} {V : ℝ} (hv : 0<V)
    (a b : SlotArray X k) : |slotMetric V a b|≤slotSize V a*slotSize V b := by
  refine le_of_sq_le_sq ?_ ?_
  swap
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [sq_abs,mul_pow,slot_size_sq hv,slot_size_sq hv,slot_metric_self,slot_metric_self]
  have t : slotPair a b ^ 2≤slotSq a*slotSq b := sum_mul_sq_le_sq_mul_sq univ a b
  unfold slotMetric
  rw [div_pow,mul_pow]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t
    (sq_nonneg (k.factorial:ℝ))) (sq_nonneg V)).trans_eq (by ring)

/-- Degree parameter k counts the legs after removing a marked head. -/
def raiseCost (ν : ℝ) (k : ℕ) := √(((k:ℝ)+1)^2*(k+2:ℝ)*(k+3:ℝ)/ν^6)
def pairCost (ν : ℝ) (k : ℕ) :=
  √(((k+1).factorial:ℝ)*((((k:ℝ)+1)*(k+2:ℝ)*(k+3:ℝ))^2/ν^2))

open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "V" => slabVolume n M

theorem physical_raise_size (a : SlotArray J (d+1)) :
    slotSize V (slotRaise (U)⁻¹ a)≤raiseCost ν d*slotSize V a := by
  refine le_of_sq_le_sq ?_ ?_
  swap
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [slot_size_sq slab_volume_pos,mul_pow,slot_size_sq slab_volume_pos,raiseCost,Real.sq_sqrt (by positivity)]
  exact physical_slot_factorial_bound hν hg he hs a

theorem physical_return_size (b : SlotArray J (d+3)) :
    slotSize V (slotAdjoint (U)⁻¹ b)≤pairCost ν d*√(sameSiteSq (U)⁻¹ b/V) := by
  refine le_of_sq_le_sq ?_ ?_
  swap
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hv : 0<V := slab_volume_pos
  have p : 0≤sameSiteSq (U)⁻¹ b := by unfold sameSiteSq; positivity
  rw [slot_size_sq hv,slot_metric_self,mul_pow,pairCost,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (physical_slot_return_bound hν hg he hs b) (by positivity)


end
end SlabHeat3D
