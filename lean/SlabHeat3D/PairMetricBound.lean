import SlabHeat3D.PairActionForm
import SlabHeat3D.PairReadBound
import SlabHeat3D.SectorMetric
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {X : Type*} {d : ℕ}
local notation "J" => SlabCoord X

variable [Fintype X] [DecidableEq X]
local notation "row" => energyPositionRow

omit [DecidableEq X] in
theorem pair_read_cs (A : Matrix X X ℝ) (a b : SlotArray J (d+2)) :
    (∑ t,∑ i,pairRead A a t i*pairRead A b t i)^2≤
      (∑ t,∑ i,(pairRead A a t i)^2)*(∑ t,∑ i,(pairRead A b t i)^2) := by
  simpa only [Fintype.sum_prod_type] using sum_mul_sq_le_sq_mul_sq univ
    (fun p : (Fin d → J) × X => pairRead A a p.1 p.2) (fun p => pairRead A b p.1 p.2)

theorem pair_metric_bound (A : Matrix X X ℝ) {L V : ℝ} (hv : 0<V)
    (h : ∀ b : SlotArray J (d+2),(∑ t,∑ i,(pairRead A b t i)^2)≤L^2*slotSq b)
    {a b : SlotArray J (d+2)} (ha : SlotSymmetric a) (hb : SlotSymmetric b) :
    |slotMetric V a (pairAction A b)|≤
      ((((d:ℝ)+2)*((d:ℝ)+1)/2)*L^2)*slotSize V a*slotSize V b := by
  have s : 0≤slotSize V a := Real.sqrt_nonneg _
  have t : 0≤slotSize V b := Real.sqrt_nonneg _
  have r := (pair_read_cs A a b).trans (mul_le_mul (h a) (h b)
    (by positivity) (by unfold slotSq; positivity))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,slotMetric,pair_action_form A ha hb,div_pow,mul_pow,mul_pow,
    mul_pow,mul_pow,slot_size_sq hv,slot_size_sq hv,slot_metric_self,slot_metric_self]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left r (sq_nonneg (((d:ℝ)+2)*(d+1:ℝ)/2)))
    (sq_nonneg ((d+2).factorial:ℝ))) (sq_nonneg V)).trans_eq ?_
  ring

def pairPrice (ν : ℝ) (d : ℕ) := (((d:ℝ)+2)*((d:ℝ)+1)/2)*(1/ν^2)^2


end
end SlabHeat3D
