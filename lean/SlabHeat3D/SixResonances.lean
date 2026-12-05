import SlabHeat3D.UnbalancedLimit
import SlabHeat3D.ResonanceSymmetry
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

def collisionSigns : FourSigns := ![true,true,false,false]

private theorem first_swap (ν ℓ l q η : ℝ) :
    broadenedTerm ν ℓ l q η ![true,false,true,false]=
    broadenedTerm ν ℓ l q η collisionSigns := by
  let T := fun k : FreeWaves => (k.1,k.2.2,k.2.1)
  have m : MeasurePreserving T freeLaw freeLaw :=
    (MeasurePreserving.id waveLaw).prod Measure.measurePreserving_swap
  refine permuted_broadened _ _ _ _ _ T (fun _ => rfl) m (Equiv.swap 1 2) ?_ (by decide)
  intro k i
  fin_cases i <;> simp +decide [T,closedWaves,lastWave,Equiv.swap_apply_def,add_comm]

private theorem second_swap (ν ℓ l q η : ℝ) :
    broadenedTerm ν ℓ l q η ![false,true,true,false]=
    broadenedTerm ν ℓ l q η ![true,false,true,false] := by
  let T := fun k : FreeWaves => (k.2.1,k.1,k.2.2)
  have a := measurePreserving_prodAssoc waveLaw waveLaw waveLaw
  have m : MeasurePreserving T freeLaw freeLaw := a.comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id waveLaw)).comp
      (MeasurePreserving.symm _ a))
  refine permuted_broadened _ _ _ _ _ T (fun _ => rfl) m (Equiv.swap 0 1) ?_ (by decide)
  intro k i
  fin_cases i <;> simp +decide [T,closedWaves,lastWave,Equiv.swap_apply_def,add_left_comm]

theorem six_resonances (ν ℓ l q η : ℝ) :
    (∑ s ∈ twoPairs,broadenedTerm ν ℓ l q η s)=6*broadenedTerm ν ℓ l q η collisionSigns := by
  have a := flipped_broadened ν ℓ l q η collisionSigns
  have b := flipped_broadened ν ℓ l q η ![true,false,true,false]
  have c := flipped_broadened ν ℓ l q η ![false,true,true,false]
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
