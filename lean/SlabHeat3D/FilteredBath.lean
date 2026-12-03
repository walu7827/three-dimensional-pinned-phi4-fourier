import SlabHeat3D.GlobalTrajectory

/-! Future increments of the full bath vector are fresh Brownian paths given
the entire initial condition and all port readings through a deterministic time. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped NNReal
noncomputable section

private abbrev RawPath := ℝ≥0 → ℝ
private abbrev PastPath (s : ℝ≥0) := Iic s → ℝ
private def past (s : ℝ≥0) (ω : RawPath) (u : Iic s) := brownian u ω
private def future (s : ℝ≥0) (ω : RawPath) (u : ℝ≥0) := brownian (s+u) ω - brownian s ω
private theorem past_m (s : ℝ≥0) : Measurable (past s) :=
  measurable_pi_lambda _ (fun u => measurable_brownian u)
private theorem future_m (s : ℝ≥0) : Measurable (future s) :=
  measurable_pi_lambda _ (fun u => (measurable_brownian (s+u)).sub (measurable_brownian s))

private def pastLaw (s : ℝ≥0) := gaussianLimit.map (past s)
private instance (s : ℝ≥0) : IsProbabilityMeasure (pastLaw s) :=
  Measure.isProbabilityMeasure_map (past_m s).aemeasurable

private theorem split_port (s : ℝ≥0) :
    MeasurePreserving (fun ω => (past s ω, future s ω)) gaussianLimit ((pastLaw s).prod gaussianLimit) := by
  have hi : IndepFun (past s) (future s) gaussianLimit :=
    (IsPreBrownian.indepFun_shift (P:=gaussianLimit) measurable_brownian s).symm
  letI : IsPreBrownian (fun t ω => future s ω t) gaussianLimit := IsPreBrownian.shift (X:=brownian) (P:=gaussianLimit) s
  have hf : HasLaw (future s) gaussianLimit gaussianLimit :=
    IsPreBrownian.hasLaw_gaussianLimit (X:=fun t ω => future s ω t) (future_m s).aemeasurable
  refine ⟨(past_m s).prodMk (future_m s),?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (past_m s).aemeasurable (future_m s).aemeasurable).mp hi,
    hf.map_eq]
  rfl

variable {n M : ℕ} [NeZero M]

def bathHistory (s : ℝ≥0) (z : PreparedSample n M) : Phase n M × (BathPort M → Iic s → ℝ) :=
  (z.1, fun i u => bathPath i z.2 u)

def futureBath (s : ℝ≥0) (z : PreparedSample n M) : BathSample M :=
  fun i u => bathPath i z.2 (s+u) - bathPath i z.2 s

private def histories (M : ℕ) [NeZero M] (s : ℝ≥0) := Measure.pi (fun _ : BathPort M => pastLaw s)
private instance (s : ℝ≥0) : IsProbabilityMeasure (histories M s) := by unfold histories; infer_instance

private theorem split_bath (s : ℝ≥0) :
    MeasurePreserving (fun z : BathSample M => (fun i => past s (z i), fun i => future s (z i)))
      (bathLaw M) ((histories M s).prod (bathLaw M)) := by
  let F := fun z : BathSample M => fun i => (past s (z i), future s (z i))
  have hp : MeasurePreserving F (bathLaw M) (Measure.pi (fun _ : BathPort M => (pastLaw s).prod gaussianLimit)) := by
    refine ⟨measurable_pi_lambda _ (fun i => (split_port s).measurable.comp (measurable_pi_apply i)),?_⟩
    change (Measure.pi (fun _ : BathPort M => gaussianLimit)).map F = _
    rw [show F = (fun z : BathSample M => fun i => (fun ω => (past s ω, future s ω)) (z i)) from rfl,
      Measure.pi_map_pi (fun _ => (split_port s).measurable.aemeasurable), (split_port s).map_eq]
  exact (measurePreserving_arrowProdEquivProdArrow (PastPath s) RawPath (BathPort M)
    (fun _ => pastLaw s) (fun _ => gaussianLimit)).comp hp

variable {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
include hν hg hε

private theorem split_prepared (s : ℝ≥0) :
    MeasurePreserving (fun z : PreparedSample n M => (bathHistory s z, futureBath s z))
      (preparedLaw n M ν g ε) (((gibbs n M ν g ε).prod (histories M s)).prod (bathLaw M)) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  exact ((measurePreserving_prodAssoc (gibbs n M ν g ε) (histories M s) (bathLaw M)).symm
    MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id _).prod (split_bath s))

theorem futureBath_hasLaw (s : ℝ≥0) :
    HasLaw (futureBath (n:=n) (M:=M) s) (bathLaw M) (preparedLaw n M ν g ε) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  exact (measurePreserving_snd.comp (split_prepared hν hg hε s)).hasLaw

theorem futureBath_indep_history (s : ℝ≥0) :
    IndepFun (futureBath s) (bathHistory s) (preparedLaw n M ν g ε) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  have h := split_prepared (n:=n) (M:=M) hν hg hε s
  have h1 := measurePreserving_fst.comp h
  have h2 := measurePreserving_snd.comp h
  apply IndepFun.symm
  apply (indepFun_iff_map_prod_eq_prod_map_map h1.measurable.aemeasurable h2.measurable.aemeasurable).mpr
  exact h.map_eq.trans (congrArg₂ Measure.prod h1.map_eq.symm h2.map_eq.symm)

omit hν hg hε in
private theorem filtration_le_history (s : ℝ≥0) :
    bathFiltration n M s ≤ MeasurableSpace.comap (bathHistory (n:=n) (M:=M) s) inferInstance := by
  apply iSup₂_le
  intro t ht
  let F := fun x : Phase n M × (BathPort M → Iic s → ℝ) => (x.1, fun i => x.2 i ⟨t,ht⟩)
  have hm : Measurable F := measurable_fst.prodMk (measurable_pi_lambda _ (fun i =>
    (measurable_pi_apply (⟨t,ht⟩ : Iic s)).comp ((measurable_pi_apply i).comp measurable_snd)))
  change MeasurableSpace.comap (F ∘ bathHistory s) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

theorem futureBath_indep_filtration (s : ℝ≥0) :
    Indep (MeasurableSpace.comap (futureBath (n:=n) (M:=M) s) inferInstance) (bathFiltration n M s)
      (preparedLaw n M ν g ε) :=
  indep_of_indep_of_le_right ((IndepFun_iff_Indep ..).mp (futureBath_indep_history hν hg hε s))
    (filtration_le_history s)

def portBrownian (i : BathPort M) (t : ℝ≥0) (z : PreparedSample n M) := bathPath i z.2 t

theorem portBrownian_filtered (i : BathPort M) :
    IsFilteredPreBrownian (portBrownian i) (bathFiltration n M) (preparedLaw n M ν g ε) where
  toIsPreBrownian := (prepared_bathPath_isBrownian hν hg hε i).toIsPreBrownian
  stronglyAdapted := by
    intro t
    have ho : Measurable[bathFiltration n M t] (observation t) :=
      measurable_iff_comap_le.mpr (le_iSup₂_of_le t le_rfl le_rfl)
    exact ((measurable_pi_apply i).comp (measurable_snd.comp ho)).stronglyMeasurable
  indep := by
    intro s t hst
    apply indep_of_indep_of_le_left (futureBath_indep_filtration hν hg hε s)
    let F := fun x : BathSample M => x i (t-s)
    have hf : Measurable F := (measurable_pi_apply _).comp (measurable_pi_apply i)
    have he : portBrownian (n:=n) i t - portBrownian i s = F ∘ futureBath s := by
      funext z
      simp [portBrownian, futureBath, F, add_tsub_cancel_of_le hst]
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hf.comap_le

theorem portBrownian_martingale (i : BathPort M) :
    Martingale (portBrownian i) (bathFiltration n M) (preparedLaw n M ν g ε) := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  letI := portBrownian_filtered (n:=n) hν hg hε i
  exact IsPreBrownian.isMartingale _ _ _

end
end SlabHeat3D
