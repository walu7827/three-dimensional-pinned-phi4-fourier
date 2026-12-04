import SlabHeat3D.ComplexSlots
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {I : Type*} [Fintype I] {d : ℕ}
local notation "J" => SlabCoord I

theorem slot_sym_continuous {X : Type*} (d : ℕ) :
    Continuous (slotSym : SlotArray X d → SlotArray X d) := by
  apply continuous_pi
  intro t
  exact (continuous_finset_sum univ (fun p _ => continuous_apply (slotPerm p t))).div_const _

theorem slot_insert_continuous (A : Matrix I I ℝ) :
    Continuous (slotInsert (d:=d) A) := by
  apply continuous_pi
  intro t
  unfold slotInsert slotCubic
  exact continuous_finset_sum univ (fun i _ => continuous_const.mul (continuous_apply _))

theorem slot_raise_continuous (A : Matrix I I ℝ) :
    Continuous (slotRaise (d:=d) A) := by
  have c := (slot_sym_continuous (d+3)).comp
    ((slot_insert_continuous (d:=d) A).comp (slot_sym_continuous (d+1)))
  exact continuous_pi (fun t => continuous_const.mul ((continuous_apply t).comp c))

theorem complex_raise_continuous (A : Matrix I I ℝ) :
    Continuous (complexRaise (d:=d) A) := by
  have r : Continuous (fun a : ComplexSlots J (d+1) => Complex.re ∘ a) :=
    continuous_pi (fun t => Complex.continuous_re.comp (continuous_apply t))
  have s : Continuous (fun a : ComplexSlots J (d+1) => Complex.im ∘ a) :=
    continuous_pi (fun t => Complex.continuous_im.comp (continuous_apply t))
  have c := slot_raise_continuous (d:=d) A
  exact continuous_pi (fun t =>
    (Complex.continuous_ofReal.comp ((continuous_apply t).comp (c.comp r))).add
      ((Complex.continuous_ofReal.comp ((continuous_apply t).comp (c.comp s))).mul continuous_const))

end
end SlabHeat3D
