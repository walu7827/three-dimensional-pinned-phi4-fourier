import SlabHeat3D.Return197Blocks
namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {k n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "Mat" => Matrix S S ℝ
local notation "P" => Equiv.Perm (Fin (k+3))
local notation "G" => Equiv.Perm (Fin 3) × Equiv.Perm (Fin k)

private def pack197 {E : Type} (u : Fin 3 → E) (v : Fin k → E) :=
  slotCons (u 0) (slotCons (u 1) (slotCons (u 2) v))

private theorem pack_left197 {E : Type} (u : Fin 3 → E) (v : Fin k → E) (i : Fin 3) :
    pack197 u v (labels197 k (.inl i))=u i := by fin_cases i <;> rfl

private theorem pack_right197 {E : Type} (u : Fin 3 → E) (v : Fin k → E) (i : Fin k) :
    pack197 u v (labels197 k (.inr i))=v i := by
  have eq : labels197 k (.inr i)=i.succ.succ.succ := by
    apply Fin.ext
    change 3+i.val=i.val+1+1+1
    omega
  rw [eq]
  rfl

private theorem pack_perm197 {E : Type} (g : G) (u : Fin 3 → E) (v : Fin k → E) :
    slotPerm (blocks197 g).symm (pack197 u v)=
      pack197 (slotPerm g.1.symm u) (slotPerm g.2.symm v) := by
  funext x
  obtain ⟨y,rfl⟩ := (blocks197 g).surjective x
  change pack197 u v ((blocks197 g).symm (blocks197 g y))=_
  rw [Equiv.symm_apply_apply]
  obtain ⟨i,rfl⟩ := (labels197 k).surjective y
  cases i with
  | inl i =>
    rw [block_left197,pack_left197,pack_left197]
    exact (congrArg u (g.1.symm_apply_apply i)).symm
  | inr i =>
    rw [block_right197,pack_right197,pack_right197]
    exact (congrArg v (g.2.symm_apply_apply i)).symm

private theorem packed197 (B : Mat) (σ : P) (X : ComplexSlots J (k+3)) (v : Fin k → J) (i : S) :
    triple197 B σ X v i=∑ u : Fin 3 → J,
      (∏ r,(energyPositionRow B⁻¹ i (u r):ℂ))*X (slotPerm σ.symm (pack197 u v)) := by
  rw [sum_slot_head]
  conv_rhs =>
    arg 2; ext x
    rw [sum_slot_head]
    arg 2; ext y
    rw [sum_slot_head]
  unfold triple197
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext y
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_unique,Fin.prod_univ_three]
  change (_:ℂ)*X _=((energyPositionRow B⁻¹ i x:ℂ)*energyPositionRow B⁻¹ i y*
    energyPositionRow B⁻¹ i z)*X (slotPerm σ.symm (slotCons x (slotCons y (slotCons z v))))
  ring

theorem block_triple197 (B : Mat) (g : G) (X : ComplexSlots J (k+3)) (v : Fin k → J) (i : S) :
    triple197 B (blocks197 g) X v i=
      triple197 B (Equiv.refl _) X (slotPerm g.2.symm v) i := by
  rw [packed197,packed197]
  apply Fintype.sum_equiv (slotPerm g.1.symm)
  intro u
  rw [pack_perm197]
  have h := Equiv.prod_comp g.1.symm (fun r => (energyPositionRow B⁻¹ i (u r):ℂ))
  exact congrArg (fun c : ℂ => c*X (pack197 (slotPerm g.1.symm u) (slotPerm g.2.symm v))) h.symm

theorem block_return197 (B : Mat) (b : Bool) (g : G) (X : ComplexSlots J (k+3)) :
    return197 B b (blocks197 g) X=return197 B b (Equiv.refl _) X := by
  have eq : send197 B b (triple197 B (blocks197 g) X)=
      send197 B b (triple197 B (Equiv.refl _) X) ∘ slotPerm (liftTailPerm g.2.symm) := by
    funext v
    rw [←cons_tail_eta v,Function.comp_apply,lift_tail_slots]
    simp only [send197,slot_head_cons,slot_tail_cons,block_triple197]
  change symSlots (send197 _ _ _)=symSlots (send197 _ _ _)
  rw [eq,sym_slots_permute]

end
end SlabHeat3D.EulerSum
