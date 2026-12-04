import SlabHeat3D.SlotFrame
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

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
variable {k : ℕ}
local notation "Frame" => GradeFrame (n:=n) (M:=M) hν hg he
local notation "O" => slotObservable hν hg he

theorem slot_vector_expansion (U : Matrix I I ℝ) (a : SlotArray J d) :
    v (energy_slots_degree U a).temperate=
      ∑ t, a t • v (energy_weight_degree U t).temperate :=
  real_trial_combination hν hg he univ a (fun t => (energy_weight_degree U t).temperate) _
    (fun _ => rfl)

theorem slot_observable_add (U : Matrix I I ℝ) (a b : SlotArray J (d+2)) :
    O U (a+b)=O U a+O U b := by
  apply Subtype.ext
  simp only [slotObservable,Submodule.coe_add,slot_vector_expansion,Pi.add_apply,
    add_smul,sum_add_distrib,map_add]

theorem slot_observable_scale (U : Matrix I I ℝ) (r : ℝ) (a : SlotArray J (d+2)) :
    O U (r • a)=r • O U a := by
  apply Subtype.ext
  simp only [slotObservable,Submodule.coe_smul,slot_vector_expansion,Pi.smul_apply,
    smul_eq_mul,SemigroupAction.mul_smul,←Finset.smul_sum,map_smul]

def slotObservableMap (U : Matrix I I ℝ) : SlotArray J (d+2) →L[ℝ] Q d :=
  LinearMap.toContinuousLinearMap {
    toFun := O U
    map_add' := slot_observable_add hν hg he U
    map_smul' := slot_observable_scale hν hg he U
  }

theorem slot_coordinates_add (b : Frame k) (U : Matrix I I ℝ) (a c : SlotArray J (2*k+4)) :
    slotCoordinates hν hg he b U (a+c)=slotCoordinates hν hg he b U a+slotCoordinates hν hg he b U c := by
  funext i
  simp only [slotCoordinates,slot_observable_add,map_add,Finsupp.add_apply,Complex.ofReal_add,Pi.add_apply]

theorem slot_coordinates_scale (b : Frame k) (U : Matrix I I ℝ) (r : ℝ) (a : SlotArray J (2*k+4)) :
    slotCoordinates hν hg he b U (r • a)=r • slotCoordinates hν hg he b U a := by
  funext i
  simp only [slotCoordinates,slot_observable_scale,map_smul,Finsupp.smul_apply,Pi.smul_apply,
    smul_eq_mul,Complex.ofReal_mul,Complex.real_smul]

end
end SlabHeat3D
