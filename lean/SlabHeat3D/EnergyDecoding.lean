import SlabHeat3D.EnergySlots
import SlabHeat3D.MarkedSlots
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

def decodeEnergy (A : Matrix I I ℝ) : (J → ℝ) →ₗ[ℝ] Ph where
  toFun y := (A *ᵥ (fun i => y (.inl i)), fun i => y (.inr i))
  map_add' := by
    intro y z
    apply Prod.ext
    · exact mulVec_add A (fun i => y (.inl i)) (fun i => z (.inl i))
    · rfl
  map_smul' := by
    intro c y
    apply Prod.ext
    · exact mulVec_smul A c (fun i => y (.inl i))
    · rfl

theorem decode_energy_chart (U A : Matrix I I ℝ) (h : A*U=1) (x : Ph) :
    decodeEnergy A (energyChart U x)=x := by
  change (A *ᵥ (U *ᵥ x.1),x.2)=x
  rw [mulVec_mulVec,h,one_mulVec]

theorem chart_decode_energy (U A : Matrix I I ℝ) (h : U*A=1) (y : J → ℝ) :
    energyChart U (decodeEnergy A y)=y := by
  funext i
  cases i with
  | inl i =>
    change (U *ᵥ (A *ᵥ (fun j => y (.inl j)))) i=_
    rw [mulVec_mulVec,h,one_mulVec]
  | inr => rfl

theorem energy_linear_expansion (U A : Matrix I I ℝ) (h : A*U=1)
    (l : Ph →L[ℝ] ℝ) (x : Ph) :
    (∑ i, l (decodeEnergy A (Pi.single i 1))*energyChart U x i)=l x := by
  have e (y : J → ℝ) : (∑ i, y i • (Pi.single i 1 : J → ℝ))=y := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  have w := congrArg l (congrArg (decodeEnergy A) (e (energyChart U x)))
  rw [decode_energy_chart U A h] at w
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using w

theorem slot_eval_prepend {X : Type*} [Fintype X] (b : X → ℝ) (a : SlotArray X d) (y : X → ℝ) :
    slotEval (fun t : Fin (d+1) → X => b (t 0)*a (slotTail t)) y=
      (∑ i,b i*y i)*slotEval a y := by
  unfold slotEval slotPair
  rw [slot_sum_head,Finset.sum_mul]
  simp only [slot_head_cons,slot_tail_cons,slot_weight_cons,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  ring


end
end SlabHeat3D
