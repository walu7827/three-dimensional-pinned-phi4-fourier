import SlabHeat3D.BathIncrements

/-! Deterministic-time restart of the physical reservoir-driven dynamics. -/
namespace SlabHeat3D
open TopologicalSpace MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε

/-- The continuous Brownian modification agrees simultaneously at every future
time with the raw continuous increment path, on the actual prepared space. -/
theorem futureBath_realized (s : ℝ≥0) :
    ∀ᵐ z ∂P, ∀ i t, bathPath i (futureBath s z) t = futureBath s z i t := by
  have he (i : BathPort M) (t : ℝ≥0) :
      ∀ᵐ z ∂P, bathPath i (futureBath s z) t = futureBath s z i t := by
    have hl := (measurePreserving_eval (fun _ : BathPort M => gaussianLimit) i).hasLaw.comp
      (futureBath_hasLaw (n:=n) hν hg hε s)
    exact (hl.ae_iff (p:=fun w => brownian t w = w t)
      (measurableSet_setOf.mp (measurableSet_eq_fun (measurable_brownian t) (measurable_pi_apply t)))).2
      (brownian_ae_eq_preBrownian t)
  have hcount := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => he i (denseSeq ℝ≥0 j)))
  filter_upwards [hcount] with z hz
  intro i
  have hc : Continuous (futureBath s z i) :=
    ((continuous_brownian (z.2 i)).comp (continuous_const.add continuous_id)).sub continuous_const
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer (continuous_brownian _) hc (funext (hz i)))

omit hν hg hε [NeZero M] in
private theorem future_drive_increment (s t : ℝ≥0) (d : ℝ) (x : Phase n M) (z : PreparedSample n M)
    (hz : ∀ i u, bathPath i (futureBath s z) u = futureBath s z i u) :
    actualDrive d (x,futureBath s z) t - actualDrive d (x,futureBath s z) 0 =
      actualDrive d z (s+t) - actualDrive d z s := by
  ext i <;> simp only [actualDrive,bathKick,faceRecord,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]
  simp only [hz,futureBath,Real.toNNReal_zero,add_zero,sub_self,Real.toNNReal_coe,
      ←NNReal.coe_add, mul_zero,ite_self,sub_zero]
  split_ifs <;> ring

/-- The physical dynamics at any fixed bias can be restarted at a deterministic
time using the actual independent future sequence of reservoir increments. -/
theorem physical_path_restart (s : ℝ≥0) (d : ℝ) :
    ∀ᵐ z ∂P, ∀ u : ℝ≥0, preparedState ν g ε d (s+u) z =
      preparedState ν g ε d u (preparedState ν g ε d s z, futureBath s z) := by
  filter_upwards [futureBath_realized hν hg hε s] with z hz
  intro u
  let X := fun t : ℝ => preparedState ν g ε d t.toNNReal z
  let x := preparedState ν g ε d s z
  let zn : PreparedSample n M := (x,futureBath s z)
  have hc : Continuous X := (preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal
  have hb := (smooth_slabDrift ν g ε).continuous.comp hc
  have hrec : IsRecord (slabDrift ν g ε) (actualDrive d zn) zn.1 u (fun r => X ((s:ℝ)+r)) := by
    refine ⟨(hc.comp (continuous_const.add continuous_id)).continuousOn,?_⟩
    intro r hr
    have hh := (preparedState_record hν hg hε d (s+u) z).2
    have hs := hh s ⟨s.coe_nonneg,by simp⟩
    have hr' := hh ((s:ℝ)+r) ⟨add_nonneg s.coe_nonneg hr.1,by change (s:ℝ)+r ≤ s+u; linarith [hr.2]⟩
    have hw := future_drive_increment s r.toNNReal d x z hz
    simp only [Real.coe_toNNReal _ hr.1] at hw
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (f:=fun t => slabDrift ν g ε (X t))
      (hb.intervalIntegrable (0:ℝ) s) (hb.intervalIntegrable (s:ℝ) ((s:ℝ)+r))
    rw [intervalIntegral.integral_comp_add_left (fun t => slabDrift ν g ε (X t)) (s:ℝ),add_zero]
    change X ((s:ℝ)+r) = x + _ + _
    rw [show actualDrive d zn r-actualDrive d zn 0 = _ from hw]
    change X ((s:ℝ)+r) = _ at hr'
    change X (s:ℝ) = _ at hs
    have he : x = X (s:ℝ) := by simp [x,X]
    rw [he,hs,hr']
    change _+ (∫ t in (0:ℝ)..((s:ℝ)+r),slabDrift ν g ε (X t)) + _ = _
    rw [←hadd]
    abel
  have he := preparedState_unique hν hg hε d u zn hrec (show (u:ℝ) ∈ Icc 0 (u:ℝ) from ⟨u.coe_nonneg,le_rfl⟩)
  simpa [X,←NNReal.coe_add] using he


/-- Independent product law of an arbitrary observable of the past and the
complete future reservoir noise. -/
theorem physical_restart_product {E : Type*} [MeasurableSpace E] (s : ℝ≥0)
    {A : PreparedSample n M → E} (hA : Measurable[bathFiltration n M s] A) :
    HasLaw (fun z => (A z,futureBath s z)) (((P).map A).prod (bathLaw M)) P := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  have hf := futureBath_hasLaw (n:=n) (M:=M) hν hg hε s
  have ha := hA.mono ((bathFiltration n M).le s) le_rfl
  have hi : IndepFun A (futureBath s) P := future_indep_past hν hg hε s (F:=id) measurable_id hA
  refine ⟨ha.aemeasurable.prodMk hf.aemeasurable,?_⟩
  exact ((indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hf.aemeasurable).mp hi).trans
    (congrArg (Measure.prod ((P).map A)) hf.map_eq)

/-- The evolved microscopic law at s+u is obtained by running the actual
biased dynamics for u from the law at s with a fresh physical bath. -/
theorem physical_evolved_law (s u : ℝ≥0) (d : ℝ) :
    let X := preparedState (n:=n) (M:=M) ν g ε d
    (P).map (X (s+u)) = (((P).map (X s)).prod (bathLaw M)).map (X u) := by
  let X := preparedState (n:=n) (M:=M) ν g ε d
  have ha := (preparedState_progMeasurable (n:=n) (M:=M) hν hg hε d).stronglyAdapted.adapted
  have hl := physical_restart_product hν hg hε s (ha s)
  have hu := (ha u).mono ((bathFiltration n M).le u) le_rfl
  have hmap : HasLaw (X u) ((((P).map (X s)).prod (bathLaw M)).map (X u))
      (((P).map (X s)).prod (bathLaw M)) := ⟨hu.aemeasurable,rfl⟩
  exact ((hmap.comp hl).congr ((physical_path_restart hν hg hε s d).mono (fun z hz => hz u))).map_eq

/-- Propagate the true change of the initial law over a short window through
the later biased transition. Both sides use the original microscopic flow. -/
theorem physical_mean_window_difference (s u : ℝ≥0) (d : ℝ) (f : Phase n M → ℝ) (hf : Measurable f)
    (h1 : Integrable (fun z => f (preparedState ν g ε d (s+u) z)) P)
    (h2 : Integrable (fun z => f (preparedState ν g ε d u z)) P) :
    let X := preparedState (n:=n) (M:=M) ν g ε d
    let F := fun x => ∫ w, f (X u (x,w)) ∂bathLaw M
    (∫ z, f (X (s+u) z) ∂P) - (∫ z, f (X u z) ∂P) =
      (∫ x,F x ∂(P).map (X s)) - ∫ x,F x ∂gibbs n M ν g ε := by
  let X := preparedState (n:=n) (M:=M) ν g ε d
  let Q := ((P).map (X s)).prod (bathLaw M)
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  have hm (v) : Measurable (X v) := ((preparedState_progMeasurable hν hg hε d).stronglyAdapted.adapted v).mono
    ((bathFiltration n M).le v) le_rfl
  letI : IsProbabilityMeasure ((P).map (X s)) := Measure.isProbabilityMeasure_map (hm s).aemeasurable
  have hl : HasLaw (X (s+u)) (Q.map (X u)) P := ⟨(hm _).aemeasurable,physical_evolved_law hν hg hε s u d⟩
  have hi : Integrable f (Q.map (X u)) := by
    rw [←hl.map_eq]
    exact (integrable_map_measure hf.aestronglyMeasurable (hm _).aemeasurable).2 h1
  have hj := (integrable_map_measure hf.aestronglyMeasurable (hm u).aemeasurable).1 hi
  have he := hl.integral_comp hf.aestronglyMeasurable
  rw [integral_map (hm u).aemeasurable hf.aestronglyMeasurable] at he
  dsimp only
  apply congrArg₂ (·-·)
  · exact he.trans (integral_prod _ hj)
  · exact integral_prod _ h2


end
end SlabHeat3D
