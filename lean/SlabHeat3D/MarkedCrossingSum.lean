import SlabHeat3D.CrossLog
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {α : Type*} [DecidableEq α]

/-- Remove the differentiated crossing block, then sum the unmarked
crossing partition on its complement. -/
theorem marked_crossing_sum (A s : Finset α) (f g : Finset α → ℝ) :
    (∑ p ∈ crossingPartitions A s,∑ b ∈ p.parts,(∏ q ∈ p.parts.erase b,f q)*g b)=
      ∑ b ∈ s.powerset.erase ∅,
        (if (b ∩ A).Nonempty ∧ (b\A).Nonempty then
          (∑ p ∈ crossingPartitions A (s\b),∏ q ∈ p.parts,f q)*g b else 0) := by
  classical
  let ok := fun t : Finset (Finset α) => ∀ q ∈ t,MeetsBoth A q
  let F := fun b t => if MeetsBoth A b ∧ ok t then (∏ q ∈ t,f q)*g b else 0
  have e := sum_marked_partition s F
  refine Eq.trans ?_ (e.trans ?_)
  · rw [crossingPartitions,sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : ok p.parts
    · rw [if_pos h]
      apply sum_congr rfl
      intro b hb
      exact (if_pos (show MeetsBoth A b ∧ ok (p.parts.erase b) from
        ⟨h b hb,fun q hq => h q (mem_erase.mp hq).2⟩)).symm
    rw [if_neg h]
    symm
    apply sum_eq_zero
    intro b hb
    apply if_neg
    rintro ⟨a,c⟩
    apply h
    intro q hq
    by_cases k : q=b
    · exact k.symm ▸ a
    exact c q (mem_erase.mpr ⟨k,hq⟩)
  · apply sum_congr rfl
    intro b _
    by_cases h : MeetsBoth A b
    · rw [if_pos (show (b ∩ A).Nonempty ∧ (b\A).Nonempty from h),crossingPartitions,
        sum_mul,sum_filter]
      simp only [F,h,true_and,ok]
    rw [if_neg (show ¬((b ∩ A).Nonempty ∧ (b\A).Nonempty) from h)]
    simp [F,h]

end
end SlabHeat3D
