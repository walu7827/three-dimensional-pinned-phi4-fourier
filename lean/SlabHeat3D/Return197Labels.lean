import SlabHeat3D.Return197Read
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
local notation "J" => SlabCoord S

variable {k : ℕ}
local notation "P" => Equiv.Perm (Fin (k+3))

local notation "D" => (Fin.succ (Fin.succ (0:Fin (k+1))))

private theorem swap_heads197 {X : Type} (x y z : X) (v : Fin k → X) :
    slotPerm (Equiv.swap 0 D) (slotCons x (slotCons y (slotCons z v)))=
      slotCons z (slotCons y (slotCons x v)) := by
  funext i
  change slotCons x _ (Equiv.swap 0 D i)=_
  cases i using Fin.cases with
  | zero => rw [Equiv.swap_apply_left]; rfl
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by intro e; have h := congrArg Fin.val e; simp only [Fin.val_succ, Fin.val_zero] at h; omega)]
      rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rw [Equiv.swap_apply_right]; rfl
      | succ i =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by intro e; have h := congrArg Fin.val e; simp only [Fin.val_succ, Fin.val_zero] at h; omega)]
        rfl

theorem swap_triple197 (B : Mat) (σ : P) (X : ComplexSlots J (k+3)) :
    triple197 B ((Equiv.swap 0 D).trans σ) X=triple197 B σ X := by
  funext v i
  have eq (x y z : J) :
      slotPerm ((Equiv.swap 0 D).trans σ).symm (slotCons x (slotCons y (slotCons z v)))=
      slotPerm σ.symm (slotCons z (slotCons y (slotCons x v))) := by
    rw [←swap_heads197 x y z v]
    rfl
  unfold triple197
  simp_rw [eq]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext y
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem choose_pair197 (σ : P) (old : hasOld197 σ) :
    ∃ τ : P,(∃ r : Fin 2,3≤(pair197 τ (.inl r)).val) ∧
      ∀ {n M : ℕ} [NeZero M] (B : Matrix (Site n M) (Site n M) ℝ)
        (X : ComplexSlots (SlabCoord (Site n M)) (k+3)),triple197 B σ X=triple197 B τ X := by
  rcases old with h|h|h
  · exact ⟨σ,⟨0,h⟩,fun _ _ => rfl⟩
  · exact ⟨σ,⟨1,h⟩,fun _ _ => rfl⟩
  refine ⟨(Equiv.swap 0 D).trans σ,⟨0,?_⟩,fun B X => (swap_triple197 B σ X).symm⟩
  change 3≤(σ (Equiv.swap 0 D 0)).val
  rwa [Equiv.swap_apply_left]

end
end SlabHeat3D.EulerSum
