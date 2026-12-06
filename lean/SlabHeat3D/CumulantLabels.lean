import SlabHeat3D.StaticCumulant
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
local infixl:70 " ⋆ₛ " => subsetProduct

private theorem relabel_product (f g : Finset β → ℝ) (s : Finset α) :
    (f ⋆ₛ g) (s.map e)=((fun b : Finset α => f (b.map e)) ⋆ₛ (fun b : Finset α => g (b.map e))) s := by
  have h : (s.map e).powerset=s.powerset.map (Finset.mapEmbedding e).toEmbedding := by
    ext t
    simp only [Finset.mem_powerset,Finset.mem_map,RelEmbedding.coe_toEmbedding,mapEmbedding_apply,subset_map_iff]
    simp only [eq_comm (a:=t)]
  rw [subsetProduct,h,Finset.sum_map,subsetProduct]
  simp only [RelEmbedding.coe_toEmbedding,mapEmbedding_apply,Finset.map_sdiff]

private theorem relabel_reciprocal (f : Finset β → ℝ) (h : f ∅=1) :
    (fun b : Finset α => reciprocalMoment f (b.map e))=reciprocalMoment (fun b : Finset α => f (b.map e)) := by
  let m := fun b : Finset α => f (b.map e)
  let r := fun b : Finset α => reciprocalMoment f (b.map e)
  have a : m ⋆ₛ r=emptyCoefficient := by
    funext b
    unfold m r
    rw [←relabel_product,reciprocal_moment_identity f h]
    simp [emptyCoefficient]
  have b := reciprocal_moment_identity m (by simpa [m] using h)
  change r=reciprocalMoment m
  calc
    r=r ⋆ₛ (m ⋆ₛ reciprocalMoment m) := by rw [b,subset_product_unit]
    _=reciprocalMoment m := by
      rw [←subset_product_assoc,subset_product_comm r,a,subset_product_comm,subset_product_unit]

/-- Extending the label type to allow fresh insertions preserves the
original cumulant, with no assumption of distinct physical sites. -/
theorem joint_cumulant_map {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (F : β → Ω → ℝ) {s : Finset α} (hs : s.Nonempty) :
    jointCumulant ρ F (s.map e)=jointCumulant ρ (F ∘ e) s := by
  obtain ⟨i,hi⟩ := hs
  have a : (fun b : Finset α => labelMoment ρ F (b.map e))=labelMoment ρ (F ∘ e) := by
    funext b
    simp [labelMoment,Finset.prod_map]
  have b : (fun t : Finset α => markMoment (e i) (labelMoment ρ F) (t.map e))=
      markMoment i (labelMoment ρ (F ∘ e)) := by
    funext t
    rw [markMoment,markMoment,←a]
    simp
  rw [jointCumulant,jointCumulant,←marked_cumulant _ (Finset.mem_map.mpr ⟨i,hi,rfl⟩),
    ←marked_cumulant _ hi,relabel_product,b,relabel_reciprocal e _ (by simp [labelMoment]),a]


end
end SlabHeat3D
