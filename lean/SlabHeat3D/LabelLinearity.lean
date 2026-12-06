import SlabHeat3D.AppellCoefficient
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α X : Type*} [DecidableEq α] [Fintype X] {i : α} {c : X → ℝ}

/-- Expand one occurrence in a finite linear combination. Coefficients
that do not contain this occurrence are unchanged for every choice. -/
def SplitsLabel (i : α) (c : X → ℝ) (f : Finset α → ℝ) (g : X → Finset α → ℝ) : Prop :=
  (∀ b,i ∈ b → f b=∑ j,c j*g j b) ∧ (∀ b,i ∉ b → ∀ j,f b=g j b)

variable {f u : Finset α → ℝ} {g w : X → Finset α → ℝ}

theorem split_subset_product (a : SplitsLabel i c f g) (d : SplitsLabel i c u w) :
    SplitsLabel i c (subsetProduct f u) (fun j => subsetProduct (g j) (w j)) := by
  constructor
  · intro b hi
    simp only [subsetProduct,Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.univ)]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : i ∈ t
    · rw [a.1 t h,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [d.2 (b\t) (fun k => (mem_sdiff.mp k).2 h) j,mul_assoc])
    rw [d.1 _ (mem_sdiff.mpr ⟨hi,h⟩),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [a.2 t h j]; ring)
  · intro b hi j
    apply Finset.sum_congr rfl
    intro t ht
    rw [a.2 t (fun k => hi (mem_powerset.mp ht k)) j,
      d.2 (b\t) (fun k => hi (mem_sdiff.mp k).1) j]

theorem split_reciprocal_moment (a : SplitsLabel i c f g) :
    SplitsLabel i c (reciprocalMoment f) (fun j => reciprocalMoment (g j)) := by
  constructor
  · intro b hi
    simp only [reciprocalMoment,Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun j (p : Finpartition b) =>
      c j*(reciprocalWeight p.parts.card*∏ q ∈ p.parts,g j q))]
    apply Finset.sum_congr rfl
    intro p _
    have hp := p.part_mem.mpr hi
    rw [←Finset.prod_erase_mul _ f hp,a.1 _ (p.mem_part_self.mpr hi),Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have e : (∏ q ∈ p.parts.erase (p.part i),f q)=∏ q ∈ p.parts.erase (p.part i),g j q := by
      apply Finset.prod_congr rfl
      intro q hq
      obtain ⟨ne,h⟩ := mem_erase.mp hq
      exact a.2 q (fun z => ne (p.part_eq_of_mem h z).symm) j
    rw [e,←Finset.prod_erase_mul _ (g j) hp]
    ring
  · intro b hi j
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    exact Finset.prod_congr rfl (fun q hq => a.2 q (fun k => hi (p.subset hq k)) j)

end
end SlabHeat3D
