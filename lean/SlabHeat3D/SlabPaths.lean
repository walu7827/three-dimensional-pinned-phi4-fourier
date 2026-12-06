import SlabHeat3D.SlabDistance

namespace SlabHeat3D
open Finset Matrix Filter
open scoped Matrix Real Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ}
local notation "I" => Site n M
local notation "Conf" => Field n M

/-- A walk uses only the original springs, in either direction. -/
inductive BondWalk : Site n M → Site n M → ℕ → Prop
  | stay (i) : BondWalk i i 0
  | bond (e : SlabBond n M) : BondWalk (slabBondEnds e).1 (slabBondEnds e).2 1
  | reverse {i j k} : BondWalk i j k → BondWalk j i k
  | join {i j l p q} : BondWalk i j p → BondWalk j l q → BondWalk i l (p+q)

theorem slab_steps_le_walk [NeZero M] {i j : I} {k : ℕ} (w : BondWalk i j k) :
    slabSteps i j≤k := by
  induction w with
  | stay i => simp [slab_steps_self]
  | bond e => exact slab_bond_step e
  | reverse _ ih => exact (slab_steps_symm _ _).le.trans ih
  | join _ _ a b => exact (slab_steps_triangle _ _ _).trans (Nat.add_le_add a b)

private theorem walk_normal_up (z : Face M) (l k : ℕ) (h : l+k≤n) :
    BondWalk (n:=n) (⟨l,by omega⟩,z) (⟨l+k,by omega⟩,z) k := by
  induction k with
  | zero => exact .stay _
  | succ k ih =>
    let r : Fin n := ⟨l+k,by omega⟩
    exact (ih (by omega)).join (.bond (.inl (r,z)))

private theorem walk_normal (z : Face M) (i j : Fin (n+1)) :
    BondWalk (i,z) (j,z) ((j.val:ℤ)-i.val).natAbs := by
  have up (u v : Fin (n+1)) (h : u.val≤v.val) :
      BondWalk (u,z) (v,z) ((v.val:ℤ)-u.val).natAbs := by
    have a := walk_normal_up (n:=n) z u.val (v.val-u.val) (by omega)
    have b : (⟨u.val+(v.val-u.val),by omega⟩ : Fin (n+1))=v := Fin.ext (by simp; omega)
    rw [b] at a
    rwa [show ((v.val:ℤ)-u.val).natAbs=v.val-u.val by omega]
  rcases le_total i.val j.val with h|h
  · exact up i j h
  · rw [←neg_sub (i.val:ℤ) (j.val:ℤ),Int.natAbs_neg]
    exact (up j i h).reverse

variable [NeZero M]

private theorem walk_cycle (f : ZMod M → I) (step : ∀ t,BondWalk (f t) (f (t+1)) 1)
    (x y : ZMod M) : BondWalk (f x) (f y) (y-x).valMinAbs.natAbs := by
  have forward (z : ZMod M) (k : ℕ) : BondWalk (f z) (f (z+k)) k := by
    induction k with
    | zero => simpa using BondWalk.stay (f z)
    | succ k ih =>
      rw [Nat.cast_succ,←add_assoc]
      exact ih.join (step _)
  have e := ZMod.natCast_natAbs_valMinAbs (y-x)
  split at e
  · have a := forward x (y-x).valMinAbs.natAbs
    rw [e,show x+(y-x)=y by abel] at a
    exact a
  · have a := forward y (y-x).valMinAbs.natAbs
    rw [e,show y+ -(y-x)=x by abel] at a
    exact a.reverse

theorem shortest_bond_walk (i j : I) : IsLeast {k | BondWalk i j k} (slabSteps i j) := by
  refine ⟨?_,fun _ h => slab_steps_le_walk h⟩
  have y := walk_cycle (fun t => (j.1,t,i.2.2))
    (fun t => .bond (.inr (.inl (j.1,t,i.2.2)))) i.2.1 j.2.1
  have z := walk_cycle (fun t => (j.1,j.2.1,t))
    (fun t => .bond (.inr (.inr (j.1,j.2.1,t)))) i.2.2 j.2.2
  exact ((walk_normal i.2 i.1 j.1).join y).join z


end
end SlabHeat3D
