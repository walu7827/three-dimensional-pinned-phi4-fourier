import SlabHeat3D.MomentPartitions

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- R7 (58), R21 §2. Grow the component of one diameter endpoint
along edges strictly shorter than D/r. The argument also covers repeated
sites and D = 0. The labels, not their locations, form the finite set. -/
theorem diameter_group_split (d : α → α → ℝ)
    (zero : ∀ i,d i i=0) (tri : ∀ i j k,d i k≤d i j+d j k)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x≠y) (hd : 0≤d x y) :
    ∃ A : Finset α, (s ∩ A).Nonempty ∧ (s\A).Nonempty ∧
      ∀ i ∈ s ∩ A,∀ j ∈ s\A,d x y/s.card≤d i j := by
  classical
  have hs : (0:ℝ)<s.card := by exact_mod_cast Finset.card_pos.mpr ⟨x,hx⟩
  let a := d x y/s.card
  have ha : 0≤a := div_nonneg hd hs.le
  have eq : s.card*a=d x y := by dsimp only [a]; field_simp
  let good := fun t : Finset α => x ∈ t ∧ y ∉ t ∧
    ∀ i ∈ t,d x i≤((t.card:ℝ)-1)*a
  let choices := s.powerset.filter good
  have h1 : ({x} : Finset α) ∈ choices := by
    simp [choices,good,hx,Ne.symm hne,zero]
  obtain ⟨A,hA,hmax⟩ := choices.exists_max_image Finset.card ⟨_,h1⟩
  obtain ⟨hu,hx',hy',hh⟩ := Finset.mem_filter.mp hA
  have sub := Finset.mem_powerset.mp hu
  refine ⟨A,⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩,⟨y,mem_sdiff.mpr ⟨hy,hy'⟩⟩,?_⟩
  intro i hi j hj
  by_contra! h
  have hj' := mem_sdiff.mp hj
  have u : d x j<(A.card:ℝ)*a := by
    change d i j<a at h
    linarith only [tri x i j,hh i (mem_inter.mp hi).2,h]
  have v : j≠y := by
    rintro rfl
    have w := mul_le_mul_of_nonneg_right
      (show (A.card:ℝ)≤s.card by exact_mod_cast card_le_card sub) ha
    exact (lt_irrefl _) (u.trans_le (w.trans_eq eq))
  have hnew : insert j A ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj'.1 sub),
      mem_insert_of_mem hx',by simp [Ne.symm v,hy'],?_⟩
    intro k hk
    rw [card_insert_of_notMem hj'.2,Nat.cast_add,Nat.cast_one]
    rcases mem_insert.mp hk with rfl|t
    · linarith only [u]
    · linarith only [hh k t,ha]
  have w := hmax _ hnew
  rw [card_insert_of_notMem hj'.2] at w
  omega

end
end SlabHeat3D
