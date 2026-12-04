import SlabHeat3D.PureMomentumGram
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

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 G
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
local notation "O" => slotObservable hν hg he
local notation "V" => slabVolume n M

/-- Index k stands for degree k+1. At degree one the linear polynomial
already has zero mean under global sign reversal. -/
def gradeValue (U : Matrix I I ℝ) : (k : ℕ) → SlotArray J (k+1) → H
  | 0,a => v (energy_slots_degree U a).temperate
  | _+1,a => (O U a).val

local notation "Y" => gradeValue hν hg he

theorem grade_value_expansion (U : Matrix I I ℝ) (a : SlotArray J (d+1)) :
    Y U d a=∑ t,a t • Y U d (pointSlot t) := by
  cases d with
  | zero =>
    have w (t : Fin 1 → J) : Y U 0 (pointSlot t)=v (energy_weight_degree U t).temperate := by
      rw [gradeValue,slot_vector_expansion]
      simp [pointSlot,ite_smul]
    simp_rw [w]
    exact slot_vector_expansion hν hg he U a
  | succ d =>
    let L := slotObservableMap hν hg he (d:=d) U
    have e := congrArg L (point_slot_expansion a)
    rw [map_sum] at e
    simp_rw [map_smul] at e
    exact (congrArg Subtype.val e.symm).trans (by simp [L,slotObservableMap,gradeValue])

theorem grade_value_zero (U : Matrix I I ℝ) (d : ℕ) : Y U d 0=0 := by
  rw [grade_value_expansion]
  simp

theorem grade_value_point_perm (U : Matrix I I ℝ) (p : Equiv.Perm (Fin (d+1))) (t : Fin (d+1) → J) :
    Y U d (pointSlot (slotPerm p t))=Y U d (pointSlot t) := by
  have w : energySlots U (pointSlot (slotPerm p t))=energySlots U (pointSlot t) := by
    funext x
    rw [energySlots,energySlots,point_slot_eval,point_slot_eval]
    exact Equiv.prod_comp p (fun i => energyChart U x (t i))
  have e : v (energy_slots_degree U (pointSlot (slotPerm p t))).temperate=
      v (energy_slots_degree U (pointSlot t)).temperate := by
    apply Lp.ext
    filter_upwards [(physical_trial_L2 hν hg he (energy_slots_degree U (pointSlot (slotPerm p t))).temperate).coeFn_toLp,
      (physical_trial_L2 hν hg he (energy_slots_degree U (pointSlot t)).temperate).coeFn_toLp] with x l r
    unfold realTrial
    rw [l,r,w]
  cases d with
  | zero => exact e
  | succ d => exact congrArg (π₁ d) e


end
end SlabHeat3D
