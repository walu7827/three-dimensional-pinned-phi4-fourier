import SlabHeat3D.Nonexplosion

/-! Removal of the auxiliary smooth cutoffs on the prepared probability space.
For every single sample the sequence of paths stabilizes on every compact
time window. No uniform estimate over all samples or slab sizes is asserted. -/
namespace SlabHeat3D
open MeasureTheory Set Metric Filter
open scoped Topology NNReal
noncomputable section
variable {n M : ℕ} [NeZero M]

def slabCutoff (n M k : ℕ) [NeZero M] : ContDiffBump (0 : Phase n M) where
  rIn := k+1
  rOut := k+2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def preparedState (ν g ε d : ℝ) (t : ℝ≥0) (z : PreparedSample n M) : Phase n M :=
  limUnder atTop (fun k : ℕ => preparedCutoff (slabCutoff n M k) ν g ε d t z)

variable {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε) (d : ℝ)
include hν hg hε

private theorem stable_record (T : ℝ≥0) (z : PreparedSample n M) :
    ∃ k : ℕ,
      IsRecord (slabDrift ν g ε) (actualDrive d z) z.1 T
        (fun t => preparedCutoff (slabCutoff n M k) ν g ε d t.toNNReal z) ∧
      ∀ j ≥ k, ∀ t : ℝ≥0, t ≤ T →
        preparedCutoff (slabCutoff n M j) ν g ε d t z =
        preparedCutoff (slabCutoff n M k) ν g ε d t z := by
  let W := fun t => (actualDrive d z t).2
  have hW : Continuous W := (actualDrive_continuous d z).snd
  obtain ⟨R,hR⟩ := cutoff_uniform_bound hν hg hε T.coe_nonneg W hW z.1
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have allOrig (j : ℕ) (hj : k ≤ j) : IsRecord (slabDrift ν g ε) (actualDrive d z) z.1 T
        (fun t => preparedCutoff (slabCutoff n M j) ν g ε d t.toNNReal z) := by
    have hrec := preparedCutoff_record (slabCutoff n M j) ν g ε d T z
    apply cutoff_original_on_prefix hrec le_rfl
    intro t ht
    have hb := hR (slabCutoff n M j) _ hrec t ht
    have hkj : (k:ℝ) ≤ j := by exact_mod_cast hj
    change dist _ 0 ≤ (j:ℝ)+1
    rw [dist_zero_right]
    linarith
  refine ⟨k,allOrig k le_rfl,?_⟩
  intro j hj t ht
  have heq := (allOrig j hj).eqOn ((smooth_slabDrift ν g ε).of_le (by simp))
    (actualDrive_continuous d z) (allOrig k le_rfl)
    (show (t:ℝ) ∈ Icc 0 (T:ℝ) from ⟨t.coe_nonneg,ht⟩)
  simpa only [Real.toNNReal_coe] using heq

private theorem state_stable (T : ℝ≥0) (z : PreparedSample n M) :
    ∃ k : ℕ,
      IsRecord (slabDrift ν g ε) (actualDrive d z) z.1 T
        (fun t => preparedCutoff (slabCutoff n M k) ν g ε d t.toNNReal z) ∧
      ∀ t : ℝ≥0, t ≤ T → preparedState ν g ε d t z =
        preparedCutoff (slabCutoff n M k) ν g ε d t z := by
  obtain ⟨k,hk,hj⟩ := stable_record hν hg hε d T z
  refine ⟨k,hk,?_⟩
  intro t ht
  have he : (fun j : ℕ => preparedCutoff (slabCutoff n M j) ν g ε d t z) =ᶠ[atTop]
      fun _ => preparedCutoff (slabCutoff n M k) ν g ε d t z :=
    eventually_atTop.2 ⟨k,fun j h => hj j h t ht⟩
  exact (tendsto_const_nhds.congr' he.symm).limUnder_eq

theorem preparedState_record (T : ℝ≥0) (z : PreparedSample n M) :
    IsRecord (slabDrift ν g ε) (actualDrive d z) z.1 T
      (fun u => preparedState ν g ε d u.toNNReal z) := by
  obtain ⟨k,hk,he⟩ := state_stable hν hg hε d T z
  have hEq (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) := he u.toNNReal
    (show u.toNNReal ≤ T from Real.toNNReal_le_iff_le_coe.mpr hu.2)
  refine ⟨hk.1.congr (fun u hu => hEq u hu),?_⟩
  intro t ht
  dsimp only
  apply (hEq t ht).trans
  apply (hk.2 t ht).trans
  congr 2
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le ht.1] at hv
  exact congrArg (slabDrift ν g ε) (hEq v ⟨hv.1,hv.2.trans ht.2⟩).symm

theorem preparedState_continuous (z : PreparedSample n M) :
    Continuous (fun t => preparedState ν g ε d t z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨k,_,he⟩ := state_stable hν hg hε d (t+1) z
  apply (preparedCutoff_continuous (slabCutoff n M k) ν g ε d z).continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (lt_add_of_pos_right t zero_lt_one)] with u hu
  exact he u hu.le

theorem preparedState_progMeasurable :
    ProgMeasurable (bathFiltration n M) (preparedState ν g ε d) := by
  apply progMeasurable_of_tendsto (U:=fun k : ℕ => preparedCutoff (slabCutoff n M k) ν g ε d)
    (fun k => preparedCutoff_progMeasurable _ _ _ _ _)
  apply tendsto_pi_nhds.mpr
  intro t
  apply tendsto_pi_nhds.mpr
  intro z
  obtain ⟨k,_,hj⟩ := stable_record hν hg hε d t z
  have he : (fun j : ℕ => preparedCutoff (slabCutoff n M j) ν g ε d t z) =ᶠ[atTop]
      fun _ => preparedCutoff (slabCutoff n M k) ν g ε d t z :=
    eventually_atTop.2 ⟨k,fun j h => hj j h t le_rfl⟩
  have h := tendsto_const_nhds.congr' he.symm
  unfold preparedState
  rw [h.limUnder_eq]
  exact h

theorem preparedState_zero (z : PreparedSample n M) : preparedState ν g ε d 0 z = z.1 := by
  simpa using (preparedState_record hν hg hε d 0 z).2 0 ⟨le_rfl,le_rfl⟩

theorem preparedState_initial_law :
    ProbabilityTheory.HasLaw (preparedState ν g ε d 0) (gibbs n M ν g ε) (preparedLaw n M ν g ε) :=
  prepared_initial_law.congr (ae_of_all _ (preparedState_zero hν hg hε d))

theorem preparedState_unique (T : ℝ≥0) (z : PreparedSample n M) {X : ℝ → Phase n M}
    (hX : IsRecord (slabDrift ν g ε) (actualDrive d z) z.1 T X) :
    EqOn X (fun t => preparedState ν g ε d t.toNNReal z) (Icc 0 (T:ℝ)) :=
  hX.eqOn ((smooth_slabDrift ν g ε).of_le (by simp)) (actualDrive_continuous d z)
    (preparedState_record hν hg hε d T z)

end
end SlabHeat3D
