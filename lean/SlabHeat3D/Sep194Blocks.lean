import SlabHeat3D.RawAppellGram
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {k l : ℕ}
local notation "A" => leftLabels (Fin k) (Fin l)
local notation "Part" => Finpartition (Finset.univ : Finset (Fin k ⊕ Fin l))

/-- The input labels are on the right. Count each partition only once,
even if several blocks can supply the two marked legs. -/
def twoInputs194 (q : Part) : Prop :=
  ∃ b ∈ q.parts,∃ i j : Fin l,i≠j ∧ Sum.inr i ∈ b ∧ Sum.inr j ∈ b

private theorem right194 (q : Part) :
    ∑ b ∈ q.parts,(b\A).card=l := by
  let f := fun x : Fin k ⊕ Fin l => if x ∉ A then (1:ℕ) else 0
  have h := sum_biUnion (f:=f) q.disjoint
  rw [q.biUnion_parts] at h
  have e (b : Finset (Fin k ⊕ Fin l)) : ∑ x ∈ id b,f x=(b\A).card := by
    have y : b\A=b.filter (fun x => x ∉ A) := by ext; simp
    rw [y,card_filter]; rfl
  simp_rw [e] at h
  rw [←h,Fintype.sum_sum_type]
  simp [f,leftLabels]

theorem blocks194 {q : Part} (h : q ∈ crossingPartitions A Finset.univ) (le : k≤l) :
    ¬twoInputs194 q ↔ k=l ∧ ∀ b ∈ q.parts,b.card=2 := by
  have pos (b) (hb : b ∈ q.parts) : 0<(b ∩ A).card ∧ 0<(b\A).card :=
    ⟨card_pos.mpr (mem_crossing.mp h b hb).1,card_pos.mpr (mem_crossing.mp h b hb).2⟩
  have total := q.sum_card_parts
  rw [card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at total
  constructor
  · intro no
    have one (b) (hb : b ∈ q.parts) : (b\A).card=1 := by
      have z := (pos b hb).2
      by_contra ne
      obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp (show 1<(b\A).card by omega)
      obtain ⟨i,rfl⟩ : ∃ x : Fin l,i=Sum.inr x := by
        cases i with
        | inl x => exact False.elim ((mem_sdiff.mp hi).2 (by simp [leftLabels]))
        | inr x => exact ⟨x,rfl⟩
      obtain ⟨j,rfl⟩ : ∃ x : Fin l,j=Sum.inr x := by
        cases j with
        | inl x => exact False.elim ((mem_sdiff.mp hj).2 (by simp [leftLabels]))
        | inr x => exact ⟨x,rfl⟩
      exact no ⟨b,hb,i,j,fun a => d (congrArg Sum.inr a),(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1⟩
    have count := right194 q
    rw [sum_congr rfl one] at count
    simp only [sum_const,smul_eq_mul,mul_one] at count
    have two (b) (hb : b ∈ q.parts) : 2≤b.card := by
      have := pos b hb
      have := card_sdiff_add_card_inter b A
      omega
    have z := sum_le_sum two
    rw [sum_const,smul_eq_mul,count,total] at z
    refine ⟨by omega,fun b hb => ((sum_eq_sum_iff_of_le two).mp ?_ b hb).symm⟩
    rw [sum_const,smul_eq_mul,count,total]
    omega
  rintro ⟨_,pair⟩ ⟨b,hb,i,j,ne,hi,hj⟩
  have t : 1<(b\A).card := one_lt_card.mpr
    ⟨_,mem_sdiff.mpr ⟨hi,by simp [leftLabels]⟩,_,mem_sdiff.mpr ⟨hj,by simp [leftLabels]⟩,
      fun a => ne (Sum.inr.inj a)⟩
  have := pos b hb
  have := pair b hb
  have := card_sdiff_add_card_inter b A
  omega

end
end SlabHeat3D.EulerSum
