import SlabHeat3D.MarkedCrossingSum
import SlabHeat3D.RawAppellGram
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {k : ℕ}
local notation "S" => Fin k ⊕ Fin k
local notation "A" => leftLabels (Fin k) (Fin k)

theorem sum_split_labels (f : Finset S → ℝ) :
    (∑ b,f b)=∑ s : Finset (Fin k),∑ t : Finset (Fin k),f (s.disjSum t) := by
  let e : Finset (Fin k) × Finset (Fin k) ≃ Finset S :=
    ⟨fun p => p.1.disjSum p.2,fun b => (b.toLeft,b.toRight),
      by intro p; simp,fun _ => toLeft_disjSum_toRight⟩
  rw [←e.sum_comp,Fintype.sum_prod_type]
  rfl

theorem split_meets (s t : Finset (Fin k)) :
    ((s.disjSum t ∩ A).Nonempty ∧ (s.disjSum t\A).Nonempty) ↔ s.Nonempty ∧ t.Nonempty := by
  have l : s.disjSum t ∩ A=s.map ⟨Sum.inl,Sum.inl_injective⟩ := by
    ext i
    cases i <;> simp [leftLabels]
  have r : s.disjSum t\A=t.map ⟨Sum.inr,Sum.inr_injective⟩ := by
    ext i
    cases i <;> simp [leftLabels]
  simp [l,r]

theorem split_crossing_vertex (f g : Finset S → ℝ) :
    (∑ p ∈ crossingPartitions A univ,∑ b ∈ p.parts,(∏ q ∈ p.parts.erase b,f q)*g b)=
      ∑ s : Finset (Fin k),∑ t : Finset (Fin k),if s.Nonempty ∧ t.Nonempty then
        (∑ p ∈ crossingPartitions A (univ\s.disjSum t),∏ q ∈ p.parts,f q)*g (s.disjSum t)
      else 0 := by
  rw [marked_crossing_sum,powerset_univ]
  let h := fun b : Finset S => if (b ∩ A).Nonempty ∧ (b\A).Nonempty then
    (∑ p ∈ crossingPartitions A (univ\b),∏ q ∈ p.parts,f q)*g b else 0
  have e : (∑ b ∈ univ.erase ∅,h b)=∑ b,h b := by
    rw [←sum_erase_add univ h (mem_univ ∅)]
    simp [h]
  refine e.trans ((sum_split_labels h).trans ?_)
  simp only [h,split_meets]

/-- Keep the natural order of the labels outside a chosen block. -/
def outsideLegs (s : Finset (Fin k)) : Fin (k-s.card) ↪ Fin k :=
  (sᶜ.orderEmbOfFin (by simp [card_compl])).toEmbedding

theorem outside_legs_map (s : Finset (Fin k)) :
    univ.map (outsideLegs s)=sᶜ := map_orderEmbOfFin_univ _ _

theorem split_complement (s t : Finset (Fin k)) :
    ((univ\s.disjSum t) ∩ A)=sᶜ.map ⟨Sum.inl,Sum.inl_injective⟩ ∧
    ((univ\s.disjSum t)\A)=tᶜ.map ⟨Sum.inr,Sum.inr_injective⟩ := by
  constructor <;> ext i <;> cases i <;> simp [leftLabels]

end
end SlabHeat3D
