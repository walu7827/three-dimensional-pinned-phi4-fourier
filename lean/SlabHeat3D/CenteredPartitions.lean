import SlabHeat3D.AppellCoefficient
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct

/-- In R11 §2 and R14 (120) centering removes only partitions
with no block joining the two slots. -/
def joinedPartitions (A s : Finset α) : Finset (Finpartition s) := by
  classical
  exact univ.filter (fun p : Finpartition s => ∃ b ∈ p.parts, MeetsBoth A b)

theorem mem_joined {A : Finset α} {p : Finpartition s} :
    p ∈ joinedPartitions A s ↔ ∃ b ∈ p.parts, MeetsBoth A b := by
  classical
  simp [joinedPartitions]

private theorem pure_split_log (A : Finset α) (f : Finset α → ℝ) (z : f ∅=1)
    (hs : s.Nonempty) (h : ¬MeetsBoth A s) :
    partitionCumulant (splitMoments A f) s=partitionCumulant f s := by
  have e := labelled_log_product _ (splitMoments A f) (two_slot_unit A f z)
    (by simp [splitMoments,z]) hs
  rw [two_slot_factor A f z,(two_slot_log A f z hs).2 h,zero_add] at e
  exact e.symm

/-- Subtract the product of the two marginal series coefficient by
coefficient. The disconnected terms cancel including the empty partition. -/
theorem centered_partition_expansion (A : Finset α) (f : Finset α → ℝ) (z : f ∅=1)
    (s : Finset α) :
    f s-splitMoments A f s=
      ∑ p ∈ joinedPartitions A s,∏ b ∈ p.parts,partitionCumulant f b := by
  classical
  rw [moment_from_log f z s,moment_from_log (splitMoments A f)
    (by simp [splitMoments,z]) s,partitionExp,partitionExp,←sum_sub_distrib]
  have pure (p : Finpartition s) (hp : p ∉ joinedPartitions A s) :
      (∏ b ∈ p.parts,partitionCumulant (splitMoments A f) b)=
      ∏ b ∈ p.parts,partitionCumulant f b :=
    prod_congr rfl (fun b hb => pure_split_log A f z (p.nonempty_of_mem_parts hb)
      (fun h => hp (mem_joined.mpr ⟨b,hb,h⟩)))
  symm
  refine (sum_congr (s₂:=joinedPartitions A s) rfl ?_).trans
    (sum_subset (subset_univ _) (fun p _ hp => sub_eq_zero.mpr (pure p hp).symm))
  intro p hp
  obtain ⟨b,hb,h⟩ := mem_joined.mp hp
  rw [prod_eq_zero hb (split_cumulant_zero A f z h.1 h.2),sub_zero]

/-- Divide joint moments under the measuring law by the two
within-slot moment series of the Wick reference law. -/
def wickJointSeries (A : Finset α) (f h : Finset α → ℝ) :=
  f ⋆ₛ reciprocalMoment (splitMoments A h)

theorem wick_joint_factor (A : Finset α) (f h : Finset α → ℝ) (zh : h ∅=1) :
    wickJointSeries A f h ⋆ₛ splitMoments A h=f := by
  rw [wickJointSeries,subset_product_assoc,subset_product_comm (reciprocalMoment _),
    reciprocal_moment_identity _ (by simp [splitMoments,zh]),subset_product_unit]

theorem wick_joint_unit (A : Finset α) (f h : Finset α → ℝ) (zf : f ∅=1) (zh : h ∅=1) :
    wickJointSeries A f h ∅=1 := by
  have e := congrFun (wick_joint_factor A f h zh) ∅
  rw [subset_product_empty,show splitMoments A h ∅=1 by simp [splitMoments,zh],mul_one,zf] at e
  exact e

theorem wick_joint_split (A : Finset α) (f h : Finset α → ℝ) (zh : h ∅=1) :
    splitMoments A (wickJointSeries A f h)=splitMoments A (f ⋆ₛ reciprocalMoment h) := by
  have id : splitMoments A (splitMoments A h)=splitMoments A h := by
    funext b
    have e : (b\A) ∩ A=∅ := by ext; simp
    have d : (b ∩ A)\A=∅ := by ext; simp
    have g : (b\A)\A=b\A := by ext; simp
    simp only [splitMoments,inter_assoc,inter_self,e,d,g,zh,mul_one,one_mul]
  rw [wickJointSeries,←split_product,←split_product,split_reciprocal _ h zh,
    split_reciprocal _ _ (by simp [splitMoments,zh]),id]

/-- The harmonic subtraction affects only pure blocks. -/
theorem wick_joint_log (A : Finset α) (f h : Finset α → ℝ)
    (zf : f ∅=1) (zh : h ∅=1) (hs : s.Nonempty) :
    partitionCumulant (wickJointSeries A f h) s=
      partitionCumulant f s-(if (s ∩ A).Nonempty ∧ (s\A).Nonempty then 0
        else partitionCumulant h s) := by
  have e := labelled_log_product _ (splitMoments A h) (wick_joint_unit A f h zf zh)
    (by simp [splitMoments,zh]) hs
  rw [wick_joint_factor A f h zh] at e
  split
  · rename_i t
    rw [split_cumulant_zero A h zh t.1 t.2,add_zero] at e
    simpa using e.symm
  · rename_i t
    rw [pure_split_log A h zh hs t] at e
    linarith

end
end SlabHeat3D
