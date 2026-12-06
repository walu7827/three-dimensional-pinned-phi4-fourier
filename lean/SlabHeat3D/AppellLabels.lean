import SlabHeat3D.AppellCoefficient
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct
variable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (F : α → Ω → ℝ)

variable [IsProbabilityMeasure ρ] {β : Type*} [DecidableEq β]

/-- Pull back the defining normalization along a label embedding.
This lets the two slots have independent index types. -/
theorem appell_map (e : β ↪ α) (s : Finset β) (x : Ω) :
    appellCoefficient ρ F (s.map e) x=appellCoefficient ρ (F ∘ e) s x := by
  suffices h : (fun b : Finset β => appellCoefficient ρ F (b.map e) x)=
      (fun b => appellCoefficient ρ (F ∘ e) b x) from congrFun h s
  apply subset_cancel _ _ (labelMoment ρ (F ∘ e)) (by simp [labelMoment])
  rw [appell_normalization]
  funext b
  have h : (b.map e).powerset=b.powerset.map (Finset.mapEmbedding e).toEmbedding := by
    ext t
    simp only [Finset.mem_powerset,Finset.mem_map,RelEmbedding.coe_toEmbedding,mapEmbedding_apply,subset_map_iff]
    simp only [eq_comm (a:=t)]
  have q := congrFun (appell_normalization ρ F x) (b.map e)
  rw [subsetProduct,h,Finset.sum_map] at q
  simpa only [subsetProduct,RelEmbedding.coe_toEmbedding,mapEmbedding_apply,←Finset.map_sdiff,
    labelMoment,labelProduct,Finset.prod_map,Function.comp_apply] using q

omit [IsProbabilityMeasure ρ] in
/-- Equality of observables on the block suffices, even when outside
labels will be used by other factors of the Gram entry. -/
theorem joint_cumulant_congr {G : α → Ω → ℝ} (h : ∀ i ∈ s,F i=G i) :
    jointCumulant ρ F s=jointCumulant ρ G s := by
  unfold jointCumulant partitionCumulant
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  unfold labelMoment
  congr 1
  funext x
  exact Finset.prod_congr rfl (fun i hi => congrFun (h i (p.subset hb hi)) x)

end
end SlabHeat3D
