import SlabHeat3D.AdaptedCutoff
import Mathlib.Probability.Process.HittingTime

/-! Continuous-time exit from the open inner ball. Its event by any time is
measured using the sup norm of the observed prefix. -/
namespace SlabHeat3D
open MeasureTheory Set Metric
open scoped NNReal
noncomputable section
variable {n M : ℕ} [NeZero M]
variable (c : ContDiffBump (0 : Phase n M)) (ν g ε d : ℝ)

/-- First time the prepared cutoff trajectory reaches the inner radius, with
value infinity if it never reaches it. Initial states outside have exit time zero. -/
def cutoffExit : PreparedSample n M → WithTop ℝ≥0 :=
  hittingAfter (preparedCutoff c ν g ε d) {x | c.rIn ≤ ‖x‖} 0

theorem cutoffExit_le_iff (T : ℝ≥0) (z : PreparedSample n M) :
    cutoffExit c ν g ε d z ≤ T ↔ ∃ t ≤ T, c.rIn ≤ ‖preparedCutoff c ν g ε d t z‖ := by
  classical
  let S := {t : ℝ≥0 | 0 ≤ t ∧ c.rIn ≤ ‖preparedCutoff c ν g ε d t z‖}
  have hS : IsClosed S := isClosed_Ici.inter
    (isClosed_le continuous_const (preparedCutoff_continuous c ν g ε d z).norm)
  constructor
  · intro h
    by_cases hn : S.Nonempty
    · have hm := hS.csInf_mem hn (OrderBot.bddBelow S)
      have he : cutoffExit c ν g ε d z = (↑(sInf S) : WithTop ℝ≥0) := by
        unfold cutoffExit hittingAfter
        split_ifs with hh
        · rfl
        · exact (hh hn).elim
      rw [he,WithTop.coe_le_coe] at h
      exact ⟨sInf S,h,hm.2⟩
    · have he : cutoffExit c ν g ε d z = ⊤ := by
        unfold cutoffExit hittingAfter
        split_ifs with hh
        · exact (hn hh).elim
        · rfl
      rw [he] at h
      exact (not_le_of_gt (WithTop.coe_lt_top T) h).elim
  · rintro ⟨t,ht,hp⟩
    exact (hittingAfter_le_of_mem (zero_le t) hp).trans (WithTop.coe_le_coe.mpr ht)

private theorem prefix_sup_attained (T : ℝ≥0) (z : PreparedSample n M) :
    ∃ u : Icc (0:ℝ) (T:ℝ), ‖preparedPrefix c ν g ε d T z‖ =
      ‖preparedPrefix c ν g ε d T z u‖ := by
  let F := preparedPrefix c ν g ε d T z
  let i : Icc (0:ℝ) (T:ℝ) := ⟨0,le_rfl,T.coe_nonneg⟩
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set (Icc (0:ℝ) (T:ℝ))).Nonempty from ⟨i,mem_univ _⟩)
    F.continuous.norm.continuousOn
  refine ⟨u,le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_) (F.norm_coe_le_norm u)⟩
  intro v
  exact hu (mem_univ v)

theorem cutoffExit_le_iff_prefix (T : ℝ≥0) (z : PreparedSample n M) :
    cutoffExit c ν g ε d z ≤ T ↔ c.rIn ≤ ‖preparedPrefix c ν g ε d T z‖ := by
  rw [cutoffExit_le_iff]
  constructor
  · rintro ⟨t,ht,hh⟩
    let u : Icc (0:ℝ) (T:ℝ) := ⟨t,t.coe_nonneg,ht⟩
    have hp := preparedCutoff_eq_prefix c ν g ε d T u z
    change preparedCutoff c ν g ε d (t:ℝ).toNNReal z = _ at hp
    rw [Real.toNNReal_coe] at hp
    exact hh.trans (hp ▸ (preparedPrefix c ν g ε d T z).norm_coe_le_norm u)
  · intro hh
    obtain ⟨u,hu⟩ := prefix_sup_attained c ν g ε d T z
    obtain ⟨v,hv⟩ : ∃ v : ℝ≥0, (v:ℝ) = u.1 := ⟨u.1.toNNReal,Real.coe_toNNReal _ u.2.1⟩
    refine ⟨v,show (v:ℝ) ≤ T by rw [hv]; exact u.2.2,?_⟩
    have hp := preparedCutoff_eq_prefix c ν g ε d T u z
    rw [← hv, Real.toNNReal_coe] at hp
    rwa [hp,← hu]

theorem cutoffExit_stopping : IsStoppingTime (bathFiltration n M) (cutoffExit c ν g ε d) := by
  intro T
  letI : MeasurableSpace (PreparedSample n M) := bathFiltration n M T
  simp only [cutoffExit_le_iff_prefix]
  exact measurableSet_le measurable_const (preparedPrefix_measurable c ν g ε d T).norm

theorem prepared_original_before_exit (T : ℝ≥0) (z : PreparedSample n M)
    (h : (T : WithTop ℝ≥0) < cutoffExit c ν g ε d z) :
    IsRecord (slabDrift ν g ε) (actualDrive d z) z.1 T
      (fun t => preparedCutoff c ν g ε d t.toNNReal z) := by
  apply cutoff_original_on_prefix (preparedCutoff_record c ν g ε d T z) le_rfl
  intro t ht
  have hno := mt (cutoffExit_le_iff c ν g ε d T z).mpr (not_le_of_gt h)
  have htT : t.toNNReal ≤ T := by
    change (t.toNNReal:ℝ) ≤ (T:ℝ)
    rw [Real.coe_toNNReal t ht.1]
    exact ht.2
  have hp : ‖preparedCutoff c ν g ε d t.toNNReal z‖ < c.rIn :=
    lt_of_not_ge (fun hx => hno ⟨t.toNNReal,htT,hx⟩)
  simpa [mem_closedBall] using hp.le

end
end SlabHeat3D
