import SlabHeat3D.CenteredPartitions
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct

variable {Ω : Type*} [MeasurableSpace Ω] (μ H : Measure Ω) (F : α → Ω → ℝ)

/-- The two Wick subtractions are taken in H, even when the outer
integrals and both means are taken in μ. -/
def wickCovariance (A s : Finset α) : ℝ :=
  (∫ x,appellCoefficient H F (s ∩ A) x*appellCoefficient H F (s\A) x ∂μ)-
    (∫ x,appellCoefficient H F (s ∩ A) x ∂μ)*(∫ x,appellCoefficient H F (s\A) x ∂μ)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure H]

theorem wick_covariance_expansion (hf : ∀ b,Integrable (fun x => labelProduct F x b) μ)
    (A s : Finset α) :
    wickCovariance μ H F A s=∑ p ∈ joinedPartitions A s,∏ b ∈ p.parts,
      (jointCumulant μ F b-(if (b ∩ A).Nonempty ∧ (b\A).Nonempty then 0
        else jointCumulant H F b)) := by
  let f := labelMoment μ F
  let h := labelMoment H F
  have z : f ∅=1 := by simp [f,labelMoment]
  have u : h ∅=1 := by simp [h,labelMoment]
  have e := centered_partition_expansion A _ (wick_joint_unit A f h z u) s
  rw [wick_joint_split A f h u] at e
  unfold wickCovariance
  simp_rw [appell_product]
  rw [(integrate_label_series μ F hf _ s).2]
  unfold appellCoefficient
  rw [(integrate_label_series μ F hf _ (s ∩ A)).2,(integrate_label_series μ F hf _ (s\A)).2]
  refine e.trans (sum_congr rfl ?_)
  intro p _
  exact prod_congr rfl (fun b hb => wick_joint_log A f h z u (p.nonempty_of_mem_parts hb))

/-- For a centered family, the second cumulant is its two-point moment. -/
theorem pair_log_of_singleton_zero (f : Finset α → ℝ) (z : f ∅=1)
    (single : ∀ b : Finset α,b.card=1 → partitionCumulant f b=0)
    (hs : s.card=2) : partitionCumulant f s=f s := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<s.card by omega)
  have e := congrFun (recover_mark i f z) s
  rw [subsetProduct,sum_eq_single s] at e
  · simpa [markMoment,hi,z] using e
  · intro b hb ne
    by_cases h : i ∈ b
    · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hb,ne⟩)
      have pos := card_pos.mpr (show b.Nonempty from ⟨i,h⟩)
      simp [markMoment,single b (by omega)]
    · simp [markMoment,h]
  · simp

/-- The common index set for the two laws keeps same-slot blocks.
The harmonic contribution will vanish on many of these partitions. -/
def joinedEven (A s : Finset α) :=
  (joinedPartitions A s).filter (fun p => ∀ b ∈ p.parts,Even b.card)

def wickBlock (A b : Finset α) : ℝ :=
  if b.card=2 then
    labelMoment μ F b-(if (b ∩ A).Nonempty ∧ (b\A).Nonempty then 0 else labelMoment H F b)
  else jointCumulant μ F b

/-- R14 (120). Odd blocks drop out. Internal pairs carry Δ, mixed
pairs carry the measuring covariance and larger blocks its cumulant. -/
theorem wick_even_expansion (hf : ∀ b,Integrable (fun x => labelProduct F x b) μ)
    (odd : ∀ b : Finset α,Odd b.card → jointCumulant μ F b=0)
    (gauss : ∀ b : Finset α,b.Nonempty → b.card≠2 → jointCumulant H F b=0)
    (A s : Finset α) :
    wickCovariance μ H F A s=∑ p ∈ joinedEven A s,∏ b ∈ p.parts,wickBlock μ H F A b := by
  classical
  rw [wick_covariance_expansion μ H F hf]
  refine (sum_subset (show joinedEven A s ⊆ joinedPartitions A s from filter_subset _ _) ?_).symm.trans
    (sum_congr rfl ?_)
  · intro p hp hn
    have he : ¬∀ b ∈ p.parts,Even b.card := fun h => hn (mem_filter.mpr ⟨hp,h⟩)
    push Not at he
    obtain ⟨b,hb,ho⟩ := he
    apply prod_eq_zero hb
    have ne : b.card≠2 := fun e => ho (e.symm ▸ (by decide : Even 2))
    simp [odd b (Nat.not_even_iff_odd.mp ho),gauss b (p.nonempty_of_mem_parts hb) ne]
  · intro p _
    apply prod_congr rfl
    intro b hb
    rw [wickBlock]
    by_cases c : b.card=2
    · rw [if_pos c]
      have m : jointCumulant μ F b=labelMoment μ F b :=
        pair_log_of_singleton_zero _ (by simp [labelMoment])
          (fun t ht => odd t (by rw [ht]; decide)) c
      have h : jointCumulant H F b=labelMoment H F b :=
        pair_log_of_singleton_zero _ (by simp [labelMoment])
          (fun t ht => gauss t (card_pos.mp (by omega)) (by omega)) c
      rw [m,h]
    · rw [if_neg c]
      simp [gauss b (p.nonempty_of_mem_parts hb) c]

end
end SlabHeat3D
