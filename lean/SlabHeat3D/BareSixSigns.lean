import SlabHeat3D.BareWidths
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "Fn" => PacketPoint → ℂ

-- R6's two swaps on the three free waves are unchanged. R9 also
-- reverses all waves in the complementary sign patterns.
private theorem first_swap (ν X : ℝ) (h f : Fn) (η : ℝ) :
    bareWidth ν X h f η ![true,false,true,false]=
    bareWidth ν X h f η collisionSigns := by
  let T := fun k : FreeWaves => (k.1,k.2.2,k.2.1)
  have m : MeasurePreserving T freeLaw freeLaw :=
    (MeasurePreserving.id waveLaw).prod Measure.measurePreserving_swap
  refine bare_width_permute _ _ _ _ _ T (fun _ => rfl) m (Equiv.swap 1 2) ?_ (by decide)
  intro k i
  fin_cases i <;> simp +decide [T,closedWaves,lastWave,Equiv.swap_apply_def,add_comm]

private theorem second_swap (ν X : ℝ) (h f : Fn) (η : ℝ) :
    bareWidth ν X h f η ![false,true,true,false]=
    bareWidth ν X h f η ![true,false,true,false] := by
  let T := fun k : FreeWaves => (k.2.1,k.1,k.2.2)
  have a := measurePreserving_prodAssoc waveLaw waveLaw waveLaw
  have m : MeasurePreserving T freeLaw freeLaw := a.comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id waveLaw)).comp
      (MeasurePreserving.symm _ a))
  refine bare_width_permute _ _ _ _ _ T (fun _ => rfl) m (Equiv.swap 0 1) ?_ (by decide)
  intro k i
  fin_cases i <;> simp +decide [T,closedWaves,lastWave,Equiv.swap_apply_def,add_left_comm]

theorem bare_six_resonances (ν X : ℝ) (h f : Fn) (η : ℝ) :
    (∑ s ∈ twoPairs,bareWidth ν X h f η s)=6*bareWidth ν X h f η collisionSigns := by
  have a := bare_width_flip ν X h f η collisionSigns
  have b := bare_width_flip ν X h f η ![true,false,true,false]
  have c := bare_width_flip ν X h f η ![false,true,true,false]
  rw [show flipSigns collisionSigns=![false,false,true,true] by decide] at a
  rw [show flipSigns ![true,false,true,false]=![false,true,false,true] by decide] at b
  rw [show flipSigns ![false,true,true,false]=![true,false,false,true] by decide] at c
  unfold twoPairs
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  rw [a,b,c,second_swap,first_swap]
  unfold collisionSigns
  ring

end
end SlabHeat3D
