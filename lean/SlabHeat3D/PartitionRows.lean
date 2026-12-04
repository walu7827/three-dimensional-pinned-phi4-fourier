import SlabHeat3D.CrossLog
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct

variable {δ J : Type*} [Fintype δ]

/-- Restrict a family of coordinate assignments to a block, retaining
only the distinct restrictions. -/
def blockRange (a : δ → α → J) (b : Finset α) : Finset (↥b → J) := by
  classical
  exact Finset.univ.image (fun j (i : b) => a j i)

omit [DecidableEq α] in
theorem block_range_mem (a : δ → α → J) (b : Finset α) (j : δ) :
    (fun i : b => a j i) ∈ blockRange a b := by
  classical
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

omit [DecidableEq α] in
theorem block_lift_exists (a : δ → α → J) (b : Finset α) (z : blockRange a b) :
    ∃ j,∀ i : b,a j i=z.val i := by
  classical
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp (show z.val ∈
    Finset.univ.image (fun j (i : b) => a j i) from z.property)
  exact ⟨j,congrFun e⟩

/-- Sum a product by blocks. The encoding into the product of
restriction sets is injective, so this also allows partially fixed rows. -/
theorem partition_row_product (p : Finpartition s) (a : δ → α → J)
    (sep : ∀ j k,(∀ i ∈ s,a j i=a k i) → j=k)
    (f : Finset α → δ → ℝ) (cost : Finset α → ℝ)
    (locality : ∀ b ∈ p.parts,∀ j k,(∀ i ∈ b,a j i=a k i) → f b j=f b k)
    (bound : ∀ b ∈ p.parts,∀ u : blockRange a b → δ,
      (∀ j k,(∀ i ∈ b,a (u j) i=a (u k) i) → j=k) →
      (∑ z,|f b (u z)|)≤cost b) :
    (∑ j,|∏ b ∈ p.parts,f b j|)≤∏ b ∈ p.parts,cost b := by
  classical
  let enc := fun j (b : p.parts) =>
    (⟨fun i => a j i,block_range_mem a b.val j⟩ : blockRange a b.val)
  have inj : Function.Injective enc := by
    intro j k eq
    apply sep
    intro i hi
    let b : p.parts := ⟨p.part i,p.part_mem.mpr hi⟩
    exact congrFun (congrArg Subtype.val (congrFun eq b)) ⟨i,p.mem_part_self.mpr hi⟩
  let u := fun b (z : blockRange a b) => (block_lift_exists a b z).choose
  have hit (b : Finset α) (z : blockRange a b) (i : b) : a (u b z) i=z.val i :=
    (block_lift_exists a b z).choose_spec i
  let g := fun (b : p.parts) z => |f b.val (u b.val z)|
  have lim (b : p.parts) : (∑ z,g b z)≤cost b.val := by
    apply bound _ b.property (u b.val)
    intro j k eq
    apply Subtype.ext
    funext i
    rw [←hit,←hit,eq i i.property]
  let e := Function.Embedding.mk enc inj
  calc
    _=∑ j,∏ b : p.parts,g b (e j b) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.abs_prod,←Finset.prod_coe_sort]
      apply Finset.prod_congr rfl
      intro b _
      exact congrArg abs (locality _ b.property _ _ (fun i hi => (hit b.val (enc j b) ⟨i,hi⟩).symm))
    _≤∑ z : (∀ b : p.parts,↥(blockRange a b.val)),∏ b : p.parts,g b (z b) := by
      rw [←Finset.sum_map Finset.univ e (fun z => ∏ b : p.parts,g b (z b))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    _≤_ := by
      rw [←Fintype.prod_sum g,←Finset.prod_coe_sort p.parts cost]
      exact Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (fun b _ => lim b)

end
end SlabHeat3D
