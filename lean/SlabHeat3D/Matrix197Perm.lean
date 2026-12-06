import SlabHeat3D.Matrix197Kernel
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
local notation "P" => Equiv.Perm (Fin (k+1))

theorem perm_leg197 (B : Mat) (t : ℝ) (b : Bool) (h : Fin (k+1)) (p : P) (X : U) :
    leg197 B t b h (X ∘ slotPerm p)=leg197 B t b (p.symm h) X ∘ slotPerm p := by
  funext v
  change (∑ u,(entry197 B t b h v u:ℂ)*X (slotPerm p u))=
    ∑ u,(entry197 B t b (p.symm h) (slotPerm p v) u:ℂ)*X u
  apply Fintype.sum_equiv (slotPerm p); intro u
  have e : entry197 B t b (p.symm h) (slotPerm p v) (slotPerm p u)=entry197 B t b h v u := by
    rw [entry197,entry197,←Equiv.prod_comp p (fun r =>
      if r=h then kernel197 B t b (v r) (u r) else coefficientEntry B t (v r) (u r))]
    apply prod_congr rfl; intro r _
    simp only [←p.apply_eq_iff_eq_symm_apply]
    rfl
  rw [e]

theorem perm_action197 (B : Mat) (t : ℝ) (b : Bool) (p : P) (X : U) :
    action197 B t b (X ∘ slotPerm p)=action197 B t b X ∘ slotPerm p := by
  funext v
  simp only [action197,LinearMap.sum_apply,Finset.sum_apply,perm_leg197,Function.comp_apply]
  exact Equiv.sum_comp p.symm (fun h => leg197 B t b h X (slotPerm p v))

/-- Replacing the differentiated slot by the return matrix and summing
all choices commutes with the permutation average. -/
theorem average_action197 (B : Mat) (t : ℝ) (b : Bool) (X : U) :
    (∑ h,symSlots (leg197 B t b 0 (X ∘ slotPerm (Equiv.swap 0 h))))=
      action197 B t b (symSlots X) := by
  have e (h : Fin (k+1)) :
      symSlots (leg197 B t b 0 (X ∘ slotPerm (Equiv.swap 0 h)))=
        symSlots (leg197 B t b h X) := by
    rw [perm_leg197,sym_slots_permute,Equiv.symm_swap,Equiv.swap_apply_left]
  simp_rw [e]
  rw [←sym_slots_sum,←LinearMap.sum_apply]
  change symSlots (action197 B t b X)=_
  simp only [symSlots,map_smul,map_sum,perm_action197]

end
end SlabHeat3D.EulerSum
