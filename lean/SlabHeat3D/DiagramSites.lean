import SlabHeat3D.BlockLabels
namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {α : Type*} [Fintype α] [DecidableEq α] (p : Finpartition (univ : Finset α))

variable {V E : Type*}

def extraSite : DiagramVertex p V → Type _
  | .inl _ => ↥(∅ : Finset α)
  | .inr b => Rest p b

instance extraFinite (v : DiagramVertex p V) : Fintype (extraSite p v) := by
  cases v <;> unfold extraSite <;> infer_instance

instance extraDecidable (v : DiagramVertex p V) : DecidableEq (extraSite p v) := by
  cases v <;> unfold extraSite <;> infer_instance

def diagramLeg (r : α → V) (a : E → V) :
    ∀ e,Option (extraSite p (diagramStart p r a e))
  | .inl _ => none
  | .inr (.inl _) => none
  | .inr (.inr i) => (numberLeg p i.1).symm i.2

def diagramComponent (c : α → Bool) : ∀ v : DiagramVertex p V,Option (extraSite p v) → Bool
  | .inl _ => fun _ => false
  | .inr b => fun j => c (labelLeg p b j)

def diagramWeight {S : Type*} (w : V → S → ℂ) : DiagramVertex p V → S → ℂ :=
  Sum.elim w (fun _ _ => 1)

def extraAssignment (S : Type*) :
    (∀ b,Rest p b → S) ≃ (∀ v : DiagramVertex p V,extraSite p v → S) where
  toFun z v := match v with
    | .inl _ => fun i => False.elim (notMem_empty i.val i.property)
    | .inr b => z b
  invFun z b := z (.inr b)
  left_inv _ := rfl
  right_inv z := by
    funext v i
    cases v with
    | inl _ => exact False.elim (notMem_empty i.val i.property)
    | inr _ => rfl

variable {S : Type*}

theorem diagram_leg_site (r : α → V) (a : E → V) (f : V → S) (z : α → S)
    (i : BlockLeg p) :
    let e : DiagramEdge p E := .inr (.inr i)
    let v := diagramStart p r a e
    (diagramLeg p r a e).elim (Sum.elim f (groupSites p S z).2.1 v)
      (extraAssignment p S (groupSites p S z).2.2 v)=z i.2.val := by
  have h := group_other p z i.1 ((numberLeg p i.1).symm i.2)
  have t : labelLeg p i.1 ((numberLeg p i.1).symm i.2)=i.2.val :=
    congrArg Subtype.val ((numberLeg p i.1).apply_symm_apply i.2)
  rw [t] at h
  exact h

theorem rest_nonempty (ev : ∀ b ∈ p.parts,Even b.card) (b : OtherBlock p) :
    Fintype.card (Rest p b)≠0 := by
  have h := Fintype.card_congr (numberLeg p b)
  rw [Fintype.card_option,Fintype.card_coe] at h
  obtain ⟨k,hk⟩ := ev _ b.val.property
  omega

end
end SlabHeat3D.EulerSum
