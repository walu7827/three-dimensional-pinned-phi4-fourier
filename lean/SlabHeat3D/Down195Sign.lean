import SlabHeat3D.Down195Column
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "T" => symmetricTensors J (k+3)
local notation "X" => ComplexSlots J (k+3)
local notation "C" => fun (B : Mat) (K : X) => send197 B true (triple197 B (Equiv.refl _) K)

variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)

theorem reverse_triple195 (B : Mat) (K : T) (u : Fin k → J) (i : I) :
    triple197 B (Equiv.refl _) (reverseTensor K).val u i=
      (slotWeight momentumSign u:ℂ)*triple197 B (Equiv.refl _) K.val u i := by
  simp only [triple197,mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  change _*(reverseTensor K).val (slotCons x (slotCons y (slotCons z u)))=
    _*(_*K.val (slotCons x (slotCons y (slotCons z u))))
  cases x <;> cases y <;> cases z <;>
    simp [reverseTensor,slot_weight_cons,energyPositionRow,momentumSign]
  ring

/-- The three position rows retain their sign. The single returning
momentum row changes sign under reversal. -/
theorem reverse_column195 (B : Mat) (K : T) (u : Fin (k+1) → J) :
    C B (reverseTensor K).val u= -((slotWeight momentumSign u:ℂ)*C B K.val u) := by
  have eta : slotCons (u 0) (slotTail u)=u := Fin.cons_self_tail u
  rw [column195,column195,←eta,slot_weight_cons,slot_head_cons,slot_tail_cons]
  cases u 0 <;> simp [momentumSign,reverse_triple195]

theorem reverse_return195 (B : Mat) (K : T) (u : Fin (k+1) → J) :
    return197 B true (Equiv.refl _) (reverseTensor K).val u=
      -((slotWeight momentumSign u:ℂ)*return197 B true (Equiv.refl _) K.val u) := by
  change symSlots (C B (reverseTensor K).val) u= -(_*symSlots (C B K.val) u)
  have e (σ : Equiv.Perm (Fin (k+1))) :
      slotWeight momentumSign (slotPerm σ u)=slotWeight momentumSign u :=
    Equiv.prod_comp σ (fun i => momentumSign (u i))
  simp only [symSlots,Pi.smul_apply,smul_eq_mul,sum_apply,Function.comp_apply,
    reverse_column195,e,sum_neg_distrib,←mul_sum]
  ring

/-- R22 (195). Identify the very same positive descent used in (197). -/
theorem leading195 (B : Mat) (K : T) :
    (leadingReturn B⁻¹ K).val=mult197 k • return197 B true (Equiv.refl _) K.val := by
  funext u
  change (slotWeight momentumSign u:ℂ)*(weightedReturn B⁻¹ (reverseTensor K)).val u=_
  have e := reverse_return195 B (reverseTensor K) u
  rw [reverse_tensor_twice] at e
  rw [weighted195,Pi.neg_apply]
  simp only [Pi.smul_apply,smul_eq_mul,e]
  ring

end
end SlabHeat3D.EulerSum
