import SlabHeat3D.CrossPairRecursion
import SlabHeat3D.AppellLabels
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α]
local infixl:70 " ⋆ₛ " => subsetProduct

variable {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (F : α → Ω → ℝ) (hf : ∀ b,Integrable (fun x => labelProduct F x b) m)
include hf

theorem integral_two_slot (A s : Finset α) :
    twoSlotSeries A (labelMoment m F) s=
      ∫ x,appellCoefficient m F (s ∩ A) x*appellCoefficient m F (s\A) x ∂m := by
  simp_rw [appell_product]
  exact (integrate_label_series m F hf _ s).2.symm

variable [Fintype α]

/-- R15 §3 specialized to a Gaussian moment recursion. Pairing one
left occurrence removes exactly one right occurrence. -/
theorem paired_appell_integral (s t : Finset α) (dis : Disjoint s t)
    {i : α} (hi : i ∈ s) (w : α → ℝ)
    (pair : markMoment i (labelMoment m F)=pairContract i w (labelMoment m F)) :
    (∫ x,appellCoefficient m F s x*appellCoefficient m F t x ∂m)=
      ∑ j ∈ t,w j*(∫ x,appellCoefficient m F (s.erase i) x*appellCoefficient m F (t.erase j) x ∂m) := by
  have e := two_slot_pair_recursion s i hi w _ pair (by simp [labelMoment]) (mem_union_left t hi)
  have l : (s ∪ t) ∩ s=s := by ext; simp only [mem_inter,mem_union]; tauto
  have r : (s ∪ t)\s=t := by
    ext k
    have a : k ∈ t → k ∉ s := fun h g => Finset.disjoint_left.mp dis g h
    simp only [mem_sdiff,mem_union]; tauto
  rw [integral_two_slot m F hf,l,r] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro j hj
  have a : ((s ∪ t).erase i).erase j ∩ s=s.erase i := by
    ext k
    have n : k ∈ s → k≠j := fun h eq => Finset.disjoint_left.mp dis h (eq.symm ▸ hj)
    simp only [mem_inter,mem_erase,mem_union]; tauto
  have b : ((s ∪ t).erase i).erase j\s=t.erase j := by
    ext k
    have n : k ∈ t → k ∉ s := fun h g => Finset.disjoint_left.mp dis g h
    have u : k=i → k ∈ s := fun eq => eq.symm ▸ hi
    simp only [mem_sdiff,mem_erase,mem_union]; tauto
  rw [integral_two_slot m F hf,a,b]

end
end SlabHeat3D
