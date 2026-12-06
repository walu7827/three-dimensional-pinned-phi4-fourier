import SlabHeat3D.OffsetGraphBound
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]

/-- Replace exactly one factor of a product, retaining all signs. -/
def changeAt {X : Type*} [DecidableEq X] {Y : X → Type*} [∀ x,Sub (Y x)]
    (x : X) (f g : ∀ i,Y i) (i : X) := if i=x then f i-g i else g i

private theorem prod_change {X : Type*} [Fintype X] [DecidableEq X] (x : X)
    (f g : X → ℂ) (h : ∀ i,i≠x → f i=g i) :
    (∏ i,f i)-(∏ i,g i)=∏ i,changeAt x f g i := by
  have e : (∏ i ∈ univ.erase x,f i)=∏ i ∈ univ.erase x,g i :=
    prod_congr rfl fun i hi => h i (mem_erase.mp hi).1
  have k : (∏ i ∈ univ.erase x,changeAt x f g i)=∏ i ∈ univ.erase x,g i :=
    prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1
  rw [←mul_prod_erase _ _ (mem_univ x),←mul_prod_erase univ g (mem_univ x),
    ←mul_prod_erase univ (changeAt x f g) (mem_univ x),e,k,←sub_mul]
  simp [changeAt]

theorem prod_charge {X : Type*} [Fintype X] [DecidableEq X] (x : X) (r : ℝ) (C : X → ℝ) :
    (∏ i,if i=x then r*C i else C i)=r*∏ i,C i := by
  rw [←mul_prod_erase _ _ (mem_univ x),←mul_prod_erase univ C (mem_univ x),if_pos rfl,
    mul_assoc]
  apply congrArg (r * ·)
  apply congrArg (C x * ·)
  apply prod_congr rfl
  intro i hi
  exact if_neg (mem_erase.mp hi).1

theorem replace_sum {X : Type*} [DecidableEq X] (f : Finset X → ℂ) (C : ℝ)
    (h : ∀ s i,i ∉ s → ‖f (insert i s)-f s‖≤C) (s : Finset X) :
    ‖f s-f ∅‖≤(s.card:ℝ)*C := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f s) _).trans (add_le_add (h s i hi) ih)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {K : V → Type*} [∀ v,Fintype (K v)] [∀ v,DecidableEq (K v)]
  (a b : E → V) (leg : ∀ e,Option (K (a e)))
  (A : E → Site n M → Site n M → ℂ) (W : ∀ v : V,Site n M → (K v → Site n M) → ℂ)

omit [DecidableEq E] in
theorem vertex_change (W' : ∀ v : V,Site n M → (K v → Site n M) → ℂ)
    (x : V) (h : ∀ i,i≠x → W' i=W i) :
    blockGraph a b leg A W'-blockGraph a b leg A W=blockGraph a b leg A (changeAt x W' W) := by
  unfold blockGraph
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [←sub_mul,prod_change x _ _ (fun i ne => by rw [h i ne])]
  congr 1
  apply prod_congr rfl
  intro i _
  by_cases e : i=x <;> simp [changeAt,e]

theorem edge_change (A' : E → Site n M → Site n M → ℂ)
    (x : E) (h : ∀ i,i≠x → A' i=A i) :
    blockGraph a b leg A' W-blockGraph a b leg A W=blockGraph a b leg (changeAt x A' A) W := by
  unfold blockGraph
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [←mul_sub,prod_change x _ _ (fun i ne => by rw [h i ne])]
  congr 1
  apply prod_congr rfl
  intro i _
  by_cases e : i=x <;> simp [changeAt,e]

end
end EulerSum
end SlabHeat3D
