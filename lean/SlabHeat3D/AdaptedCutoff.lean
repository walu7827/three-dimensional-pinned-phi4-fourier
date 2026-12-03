import SlabHeat3D.CutoffFlow
import Mathlib.Probability.Process.Adapted

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
variable {n M : ℕ} [NeZero M]

abbrev PreparedSample (n M : ℕ) := Phase n M × BathSample M

def observation (t : ℝ≥0) (z : PreparedSample n M) : Phase n M × (BathPort M → ℝ) :=
  (z.1, fun i => bathPath i z.2 t)

omit [NeZero M] in
private theorem observation_measurable (t : ℝ≥0) :
    Measurable (observation (n:=n) (M:=M) t) := by
  apply measurable_fst.prodMk
  apply measurable_pi_lambda
  intro i
  exact (measurable_brownian t).comp ((measurable_pi_apply i).comp measurable_snd)

/-- The filtration sees the initial phase point and only the Brownian port
coordinates up to the observation time. -/
def bathFiltration (n M : ℕ) [NeZero M] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (PreparedSample n M)) where
  seq T := ⨆ t ≤ T, MeasurableSpace.comap (observation (n:=n) (M:=M) t) inferInstance
  mono' _ _ hij := biSup_mono fun _ => ge_trans hij
  le' _ := iSup₂_le (fun t _ => (observation_measurable t).comap_le)

private theorem observation_adapted : Adapted (bathFiltration n M) observation := by
  intro t
  exact measurable_iff_comap_le.mpr (le_iSup₂_of_le t le_rfl le_rfl)

def actualDrive (d : ℝ) (z : PreparedSample n M) (t : ℝ) : Phase n M :=
  bathKick d (faceRecord z.2 false t) (faceRecord z.2 true t)

omit [NeZero M] in
theorem actualDrive_continuous (d : ℝ) (z : PreparedSample n M) : Continuous (actualDrive d z) :=
  bathKick_continuous d (faceRecord_continuous z.2 false) (faceRecord_continuous z.2 true)

def preparedData (d : ℝ) (T : ℝ≥0) (z : PreparedSample n M) : DriveData n M T :=
  (z.1, ⟨fun u => actualDrive d z u, (actualDrive_continuous d z).comp continuous_subtype_val⟩)

theorem preparedData_measurable (d : ℝ) (T : ℝ≥0) :
    Measurable[bathFiltration n M T] (preparedData (n:=n) (M:=M) d T) := by
  letI : MeasurableSpace (PreparedSample n M) := bathFiltration n M T
  apply (measurable_fst.comp (observation_adapted T)).prodMk
  apply (ProbabilityTheory.ContinuousMap.measurable_iff_eval _).mpr
  intro u
  let s : ℝ≥0 := ⟨u.1,u.2.1⟩
  have hs : s ≤ T := u.2.2
  have hm (i : BathPort M) : Measurable[bathFiltration n M T]
      (fun z : PreparedSample n M => bathPath i z.2 s) :=
    (measurable_pi_apply i).comp (measurable_snd.comp (observation_adapted.measurable_le hs))
  have he : u.1.toNNReal = s := NNReal.eq (Real.coe_toNNReal _ u.2.1)
  change Measurable[bathFiltration n M T] (fun z : PreparedSample n M => actualDrive d z u.1)
  apply measurable_const.prodMk
  apply measurable_pi_lambda
  intro a
  change Measurable[bathFiltration n M T] (fun z : PreparedSample n M =>
    (if a.1 = 0 then _ * bathPath (false,a.2) z.2 u.1.toNNReal else 0) +
    (if a.1 = Fin.last n then _ * bathPath (true,a.2) z.2 u.1.toNNReal else 0))
  rw [he]
  split_ifs <;> exact (by first | exact (measurable_const.mul (hm _)).add (measurable_const.mul (hm _))
                                 | exact (measurable_const.mul (hm _)).add measurable_const
                                 | exact measurable_const.add (measurable_const.mul (hm _))
                                 | exact measurable_const.add measurable_const)

variable (c : ContDiffBump (0 : Phase n M)) (ν g ε d : ℝ)

def preparedPrefix (T : ℝ≥0) (z : PreparedSample n M) : C(Icc (0:ℝ) T, Phase n M) :=
  cutoffFlow c ν g ε T.coe_nonneg (preparedData d T z)

theorem preparedPrefix_measurable (T : ℝ≥0) :
    Measurable[bathFiltration n M T] (preparedPrefix c ν g ε d T) := by
  obtain ⟨K,hK⟩ := cutoffFlow_lipschitz c ν g ε T.coe_nonneg
  exact hK.continuous.measurable.comp (preparedData_measurable d T)

def preparedCutoff (t : ℝ≥0) (z : PreparedSample n M) : Phase n M :=
  preparedPrefix c ν g ε d t z ⟨t,t.coe_nonneg,le_rfl⟩

theorem preparedCutoff_adapted :
    Adapted (bathFiltration n M) (preparedCutoff c ν g ε d) := by
  intro t
  exact (continuous_eval_const (F:=C(Icc (0:ℝ) (t:ℝ),Phase n M)) (⟨t,t.coe_nonneg,le_rfl⟩ : Icc (0:ℝ) (t:ℝ))).measurable.comp
    (preparedPrefix_measurable c ν g ε d t)

private def prefixExt (T : ℝ≥0) (z : PreparedSample n M) (s : ℝ) : Phase n M :=
  preparedPrefix c ν g ε d T z (projIcc (0:ℝ) (T:ℝ) T.coe_nonneg s)

private theorem prefix_record (T : ℝ≥0) (z : PreparedSample n M) :
    IsRecord (cutSlabDrift c ν g ε) (actualDrive d z) z.1 T (prefixExt c ν g ε d T z) := by
  have h := cutoffFlow_spec c ν g ε T.coe_nonneg (preparedData d T z)
  refine ⟨h.1,?_⟩
  intro t ht
  have h0 : (0:ℝ) ∈ Icc 0 (T:ℝ) := ⟨le_rfl,T.coe_nonneg⟩
  simpa only [preparedData,projIcc_of_mem _ ht,projIcc_of_mem _ h0,ContinuousMap.coe_mk,
    prefixExt, preparedPrefix] using h.2 t ht

theorem preparedCutoff_eq_prefix (T : ℝ≥0) (u : Icc (0:ℝ) (T:ℝ)) (z : PreparedSample n M) :
    preparedCutoff c ν g ε d u.1.toNNReal z = preparedPrefix c ν g ε d T z u := by
  let s : ℝ≥0 := u.1.toNNReal
  have hs : (s:ℝ) = u.1 := Real.coe_toNNReal _ u.2.1
  have hT : (s:ℝ) ≤ T := hs ▸ u.2.2
  have h := prefix_record c ν g ε d T z
  have h' : IsRecord (cutSlabDrift c ν g ε) (actualDrive d z) z.1 s (prefixExt c ν g ε d T z) :=
    ⟨h.1.mono (Icc_subset_Icc_right hT), fun v hv => h.2 v ⟨hv.1,hv.2.trans hT⟩⟩
  have heq := (prefix_record c ν g ε d s z).eqOn ((cutSlabDrift_smooth c ν g ε).of_le (by simp))
    (actualDrive_continuous d z) h' (show (s:ℝ) ∈ Icc 0 (s:ℝ) from ⟨s.coe_nonneg,le_rfl⟩)
  change preparedPrefix c ν g ε d s z ⟨s,s.coe_nonneg,le_rfl⟩ = _
  have hsub : (⟨(s:ℝ),s.coe_nonneg,hT⟩ : Icc (0:ℝ) (T:ℝ)) = u := Subtype.ext hs
  simpa only [prefixExt,projIcc_of_mem _ (show (s:ℝ) ∈ Icc 0 (s:ℝ) from ⟨s.coe_nonneg,le_rfl⟩),
    projIcc_of_mem _ (show (s:ℝ) ∈ Icc 0 (T:ℝ) from ⟨s.coe_nonneg,hT⟩),hsub] using heq


theorem preparedCutoff_record (T : ℝ≥0) (z : PreparedSample n M) :
    IsRecord (cutSlabDrift c ν g ε) (actualDrive d z) z.1 T
      (fun u => preparedCutoff c ν g ε d u.toNNReal z) := by
  have h := prefix_record c ν g ε d T z
  have heq : EqOn (fun u : ℝ => preparedCutoff c ν g ε d u.toNNReal z)
      (prefixExt c ν g ε d T z) (Icc 0 (T:ℝ)) := by
    intro u hu
    simpa [prefixExt,projIcc_of_mem _ hu] using preparedCutoff_eq_prefix c ν g ε d T ⟨u,hu⟩ z
  refine ⟨h.1.congr heq,?_⟩
  intro u hu
  rw [heq hu,h.2 u hu]
  congr 2
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hu.1] at hv
  exact congrArg (cutSlabDrift c ν g ε) (heq (show v ∈ Icc 0 (T:ℝ) from ⟨hv.1,hv.2.trans hu.2⟩)).symm

theorem preparedCutoff_continuous (z : PreparedSample n M) :
    Continuous (fun t => preparedCutoff c ν g ε d t z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let T := t+1
  have hT : t < T := lt_add_of_pos_right t zero_lt_one
  have hc : Continuous (fun s : ℝ≥0 => prefixExt c ν g ε d T z s) :=
    ((preparedPrefix c ν g ε d T z).continuous.comp continuous_projIcc).comp NNReal.continuous_coe
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hT] with u hu
  have hmem : (u:ℝ) ∈ Icc 0 (T:ℝ) := ⟨u.coe_nonneg,hu.le⟩
  simpa [prefixExt,projIcc_of_mem _ hmem] using
    (preparedCutoff_eq_prefix c ν g ε d T ⟨u,hmem⟩ z)

theorem preparedCutoff_progMeasurable :
    ProgMeasurable (bathFiltration n M) (preparedCutoff c ν g ε d) :=
  (preparedCutoff_adapted c ν g ε d).stronglyAdapted.progMeasurable_of_continuous
    (preparedCutoff_continuous c ν g ε d)

end
end SlabHeat3D
