import SlabHeat3D.EnergyDecoding
import SlabHeat3D.SlotMomentum
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

theorem slot_slice_symmetric {X : Type*} {d : ℕ} {a : SlotArray X (d+1)}
    (ha : SlotSymmetric a) (i : X) : SlotSymmetric (fun t => a (slotCons i t)) := by
  intro p t
  let q := Equiv.Perm.decomposeFin.symm (0,p)
  have w : slotPerm q (slotCons i t)=slotCons i (slotPerm p t) := by
    funext r
    change slotCons i t (q r)=_
    refine Fin.cases ?_ (fun k => ?_) r
    · simp [q,Equiv.Perm.decomposeFin_symm_apply_zero]
    · simp [q,Equiv.Perm.decomposeFin_symm_apply_succ,slotCons,slotPerm]
  exact (congrArg a w.symm).trans (ha q _)

open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

theorem energy_weight_direction (U : Matrix I I ℝ) (t : Fin d → J) (x z : Ph) :
    fderiv ℝ (fun y => slotWeight (energyChart U y) t) x z=
      ∑ r, markedWeight (energyChart U x) (energyChart U z) r t := by
  let l := fun r => energyLeg U (t r)
  change fderiv ℝ (fun y => ∏ r, l r y) x z=_
  rw [fderiv_finset_prod (g:=fun r => ⇑(l r)) (fun r _ => (l r).differentiableAt),
    ContinuousLinearMap.sum_apply]
  refine sum_congr rfl (fun r _ => ?_)
  rw [marked_weight_erase,(l r).fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem energy_slice_direction (U A : Matrix I I ℝ) (h : U*A=1)
    {a : SlotArray J (d+1)} (ha : SlotSymmetric a) (i : J) (x : Ph) :
    fderiv ℝ (energySlots U a) x (decodeEnergy A (Pi.single i 1))=
      ((d:ℝ)+1)*energySlots U (fun t => a (slotCons i t)) x := by
  have w := trial_sum_direction univ a (fun t => (energy_weight_degree U t).temperate)
    x (decodeEnergy A (Pi.single i 1))
  simp_rw [energy_weight_direction,chart_decode_energy U A h,Finset.mul_sum] at w
  rw [Finset.sum_comm] at w
  refine w.trans ?_
  have e (r : Fin (d+1)) :
      slotPair a (markedWeight (energyChart U x) (Pi.single i 1) r)=
      energySlots U (fun t => a (slotCons i t)) x := by
    rw [marked_pair_head ha]
    unfold slotPair
    rw [slot_sum_tail]
    simp [energySlots,slotEval,slotPair,marked_weight_cons,Pi.single_apply,ite_mul,mul_ite,eq_comm]
  change (∑ r, slotPair a (markedWeight (energyChart U x) (Pi.single i 1) r))=_
  simp_rw [e]
  simp


end
end SlabHeat3D
