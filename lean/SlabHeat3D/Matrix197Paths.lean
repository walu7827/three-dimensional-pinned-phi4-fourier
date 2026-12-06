import SlabHeat3D.Matrix197Perm
import SlabHeat3D.Matrix197Cube
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "Mat" => Matrix S S ℝ
local notation "U" => ComplexSlots J (k+1)

theorem return_one197 (V : Mat) (t : ℝ) (b : Bool) (X : U) :
    (∑ h,return197 V b (Equiv.refl _) (propagateSlots V t (rise191 V X h)))=
      -action197 V t b (symSlots X) := by
  have e (h) : rise191 V X h=(-1:ℂ) • rawRise V⁻¹ (X ∘ slotPerm (Equiv.swap 0 h)) := by
    simp [rise191]
  simp_rw [e,propagate_smul_slots,map_smul,return_rise197]
  rw [←Finset.smul_sum,average_action197,neg_one_smul]

variable (V : Matrix (Site n M) (Site n M) ℝ) (B ξ : ℝ) (x : ComplexSlots (SlabCoord (Site n M)) 2)
local notation "R" => growingWindows B n
local notation "w" => paperWeights (growingWindows B n) (fun _ => 1) ξ
local notation "z" => ((Real.sqrt n:ℂ)⁻¹)

/-- Sum over every differentiated position at every preceding layer.
The minus sign of the most recent rise survives both return operations. -/
theorem return_paths197 (j : ℕ) (hj : 0<j) (t : ℝ) (b : Bool) :
    return197 (k:=layerPred j) V b (Equiv.refl _) (propagateSlots V t (∑ q,u191 V B ξ x j q))=
      -(z^j • action197 (k:=layerPred j) V t b (layerY V R w x j) : ComplexSlots J (layerPred j+1)) := by
  have prev : symSlots (∑ q,v191 V B ξ x j q)=z^j • layerY V R w x j := by
    cases j with
    | zero => omega
    | succ d => exact propagated191 V B ξ x d
  rw [propagate_sum,map_sum]
  change (∑ q : Path191 j × Fin (layerPred j+1),
    return197 V b (Equiv.refl _) (propagateSlots V t (rise191 V (v191 V B ξ x j q.1) q.2)))=_
  rw [Fintype.sum_prod_type]
  simp_rw [return_one197]
  rw [sum_neg_distrib,←map_sum,←sym_slots_sum,prev,map_smul]

theorem return_birth198 :
    (∑ q,return197 (k:=layerPred 1) V false (Equiv.refl _) (u191 V B ξ x 1 q))=
      -(z • action197 (k:=layerPred 1) V 0 false (layerY V R w x 1) : ComplexSlots J (layerPred 1+1)) := by
  have h := return_paths197 V B ξ x 1 (by decide) 0 false
  rwa [propagate_zero,map_sum,pow_one] at h

end
end SlabHeat3D.EulerSum
