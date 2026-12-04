import SlabHeat3D.LabelledLog
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct

/-- Coefficient of the exponential of a series with zero constant term.
Each occurrence has its own label, so a partition occurs once. -/
def partitionExp (k : Finset α → ℝ) (t : Finset α) :=
  ∑ p : Finpartition t,∏ b ∈ p.parts,k b

theorem partition_exp_empty (k : Finset α → ℝ) : partitionExp k ∅=1 := by
  have e (p : Finpartition (∅ : Finset α)) : p.parts=∅ :=
    Finpartition.parts_eq_empty_iff.mpr rfl
  simp [partitionExp,e]
  change Fintype.card (Finpartition (⊥ : Finset α))=1
  exact Fintype.card_unique

theorem partition_exp_mark (k : Finset α → ℝ) {i : α} (hi : i ∈ s) :
    (markMoment i k ⋆ₛ partitionExp k) s=partitionExp k s := by
  rw [subsetProduct,←Finset.sum_erase_add _ _ (show ∅ ∈ s.powerset by simp)]
  simp only [markMoment,notMem_empty,if_false,zero_mul,Finset.sum_const_zero,add_zero,partitionExp,Finset.mul_sum]
  rw [←sum_marked_partition s
    (fun b q => ((if i ∈ b then (1:ℝ) else 0)*k b)*∏ a ∈ q,k a)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (p.part i)]
  · rw [if_pos (p.mem_part_self.mpr hi),one_mul,Finset.mul_prod_erase _ _ (p.part_mem.mpr hi)]
  · intro b hb hn
    rw [if_neg (fun h => hn (p.part_eq_of_mem hb h).symm),zero_mul,zero_mul]
  · exact fun h => (h (p.part_mem.mpr hi)).elim

/-- Exponentiating the positive log coefficients recovers every
labelled moment, including the constant coefficient. -/
theorem moment_from_log (f : Finset α → ℝ) (z : f ∅=1) (s : Finset α) :
    f s=partitionExp (partitionCumulant f) s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|⟨i,hi⟩
    · rw [h,z,partition_exp_empty]
    have e := congrFun (recover_mark i f z) s
    rw [show markMoment i f s=f s by simp [markMoment,hi]] at e
    rw [←e,←partition_exp_mark _ hi]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h : i ∈ b
    · have sub : s\b ⊂ s := ⟨sdiff_subset,fun d => (mem_sdiff.mp (d hi)).2 h⟩
      rw [ih _ sub]
    · simp [markMoment,h]

end
end SlabHeat3D
