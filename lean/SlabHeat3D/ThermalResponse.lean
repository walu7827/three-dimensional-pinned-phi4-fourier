import SlabHeat3D.ThermalDifference
import SlabHeat3D.BiasedHeat
import SlabHeat3D.SourceCorrelation
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation under the actual Gibbs-prepared bath law on a finite slab.
The identification with the Duhamel correlation is a separate statement. -/
namespace SlabHeat3D
open Set MeasureTheory ProbabilityTheory Filter Metric
open scoped NNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- Pathwise derivative of the untruncated time-integrated heat source. -/
def sourceTemperatureDerivative (ν g ε : ℝ) (T : ℝ≥0) (z : PreparedSample n M) :=
  deriv (fun d => recordS T (microPath ν g ε d z)) 0

private theorem differentiate_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : ℝ → Ω → ℝ) (J B : Ω → ℝ) (hF : ∀ d, AEStronglyMeasurable (F d) μ)
    (hi : Integrable (F 0) μ) (hB : Integrable B μ) (h0 : ∀ z, 0≤B z)
    (hj : ∀ z, HasDerivAt (fun d => F d z) (J z) 0)
    (hl : ∀ z d e, |d|≤1 → |e|≤1 → |F d z-F e z|≤B z*|d-e|) :
    Integrable J μ ∧ HasDerivAt (fun d => ∫ z, F d z ∂μ) (∫ z,J z ∂μ) 0 := by
  have hJ : AEStronglyMeasurable J μ := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) (f:=fun d z => slope (fun e => F e z) 0 d)
    · intro d
      simp only [slope_def_field,div_eq_mul_inv]
      exact ((hF d).sub (hF 0)).mul aestronglyMeasurable_const
    · exact ae_of_all _ (fun z => (hj z).tendsto_slope)
  apply hasDerivAt_integral_of_dominated_loc_of_lip (s:=Ioo (-1:ℝ) 1)
    (bound:=B) (Ioo_mem_nhds (by norm_num) (by norm_num)) (Eventually.of_forall hF) hi hJ _ hB (ae_of_all _ hj)
  exact ae_of_all _ (fun z => lipschitzOnWith_iff_dist_le_mul.mpr (fun d hd e he => by
    simpa only [Real.dist_eq,Real.coe_nnabs,abs_of_nonneg (h0 z)] using
      hl z d e (abs_le.mpr ⟨hd.1.le,hd.2.le⟩) (abs_le.mpr ⟨he.1.le,he.2.le⟩)))

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε

/-- The sample derivative used in the expected response is the signed integral
of boundary momentum times its genuine path variation. -/
theorem sourceTemperatureDerivative_eq (T : ℝ≥0) (z : PreparedSample n M) :
    ∃ Y : ThermalRecord n M T, HasDerivAt (physicalRecord hν hg hε T z) Y 0 ∧
      sourceTemperatureDerivative ν g ε T z =
        ∫ s in (0:ℝ)..(T:ℝ), sigmaTangent (microPath ν g ε 0 z s).2
          (Y (projIcc 0 (T:ℝ) T.coe_nonneg s)).2 := by
  obtain ⟨Y,hY,hS⟩ := physical_recordS_hasDerivAt hν hg hε T z
  exact ⟨Y,hY,hS.deriv⟩

private theorem integrated_source_lip (T : ℝ≥0) (z : PreparedSample n M) {d e B : ℝ}
    (h : ∀ t ∈ Icc 0 (T:ℝ), |sigma (microPath ν g ε d z t).2-sigma (microPath ν g ε e z t).2| ≤ B*|d-e|) :
    |recordS T (microPath ν g ε d z)-recordS T (microPath ν g ε e z)| ≤ ((T:ℝ)*B)*|d-e| := by
  have hc (d : ℝ) : Continuous (fun s => sigma (microPath ν g ε d z s).2) :=
    (show Continuous (sigma (n:=n) (M:=M)) by unfold sigma; fun_prop).comp
      (((preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal).snd)
  unfold recordS
  rw [←intervalIntegral.integral_sub ((hc d).intervalIntegrable ..) ((hc e).intervalIntegrable ..)]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=(T:ℝ))
    (f:=fun s => sigma (microPath ν g ε d z s).2-sigma (microPath ν g ε e z s).2)
    (fun s hs => h s (by rw [uIoc_of_le T.coe_nonneg] at hs; exact ⟨hs.1.le,hs.2⟩))
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg T.coe_nonneg,mul_comm,mul_left_comm,mul_assoc] using he

/-- The temperature derivative commutes with Gibbs–bath expectation for the
original integrated quadratic source, with its pathwise derivative integrable. -/
theorem mean_integrated_source_hasDerivAt (T : ℝ≥0) :
    Integrable (sourceTemperatureDerivative (n:=n) (M:=M) ν g ε T) P ∧
      HasDerivAt (fun d => ∫ z, recordS T (microPath ν g ε d z) ∂P)
        (∫ z, sourceTemperatureDerivative ν g ε T z ∂P) 0 := by
  let F := fun (d : ℝ) (z : PreparedSample n M) => recordS T (microPath ν g ε d z)
  let J := sourceTemperatureDerivative (n:=n) (M:=M) ν g ε T
  have hF (d) : Integrable (F d) P := (biased_integrated_source_mean hν hg hε d T).1
  have hj (z) : HasDerivAt (fun d => F d z) (J z) 0 := by
    obtain ⟨_,_,hs⟩ := physical_recordS_hasDerivAt hν hg hε T z
    change HasDerivAt _ (deriv _ 0) 0
    rw [hs.deriv]
    exact hs
  obtain ⟨B,hB,hB0,hbd⟩ := physical_sigma_temperature_lipschitz (n:=n) (M:=M) hν hg hε T
  apply differentiate_mean F J (fun z => (T:ℝ)*B z) (fun d => (hF d).aestronglyMeasurable) (hF 0)
    (hB.const_mul _) (fun z => mul_nonneg T.coe_nonneg (hB0 z)) hj
  exact fun z d e hd he => integrated_source_lip hν hg hε T z (hbd z d e hd he)

/-- The unnormalized physical net heat mean is differentiable at zero bias
with its exact area-time drift and the expectation of the pathwise source
variation. No equality to a semigroup time-correlation is assumed here. -/
theorem physical_heat_mean_hasDerivAt (hn : 0<n) (T : ℝ≥0) :
    HasDerivAt (fun d => ∫ z, recordQ ν g ε T (microPath ν g ε d z) ∂P)
      (area M*(T:ℝ)/2-∫ z, sourceTemperatureDerivative ν g ε T z ∂P) 0 := by
  have hs := (mean_integrated_source_hasDerivAt (n:=n) (M:=M) hν hg hε T).2
  have hlin : HasDerivAt (fun d : ℝ => area M*d*(T:ℝ)/2) (area M*(T:ℝ)/2) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (area M)).mul_const (T:ℝ)).div_const 2
  apply (hlin.sub hs).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)] with d hd
  have hq := (biased_physical_heat_mean (M:=M) hν hg hε hn d (by linarith [hd.1]) (by linarith [hd.2]) T).2
  have hj := (biased_integrated_source_mean (n:=n) (M:=M) hν hg hε d T).2
  simpa only [Pi.sub_apply,←hj] using hq

/-- The instantaneous source derivative carried by the physical tangent path. -/
theorem instantaneous_source_variation (T : ℝ≥0) (z : PreparedSample n M) :
    ∃ Y : ThermalRecord n M T, HasDerivAt (physicalRecord hν hg hε T z) Y 0 ∧
      ∀ t : Icc 0 (T:ℝ), HasDerivAt (fun d => sigma (microPath ν g ε d z t).2)
        (sigmaTangent (microPath ν g ε 0 z t).2 (Y t).2) 0 := by
  obtain ⟨Y,hY,_,_⟩ := physicalRecord_hasDerivAt hν hg hε T z
  refine ⟨Y,hY,?_⟩
  intro t
  let X := fun d => microPath ν g ε d z t
  have hx : HasDerivAt X (Y t) 0 := (ContinuousMap.evalCLM ℝ t : ThermalRecord n M T →L[ℝ] Phase n M).hasFDerivAt.comp_hasDerivAt 0 hY
  have hp (i : Site n M) : HasDerivAt (fun d => (X d).2 i) ((Y t).2 i) 0 :=
    (((ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.snd ℝ (Field n M) (Field n M))).hasFDerivAt.comp_hasDerivAt 0 hx)
  have hs (i) : HasDerivAt (fun d => (X d).2 i^2-1) (2*((X 0).2 i*(Y t).2 i)) 0 := by
    simpa [mul_assoc] using ((hp i).pow 2).sub_const 1
  have h := ((HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ => hs (left a))).sub
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ => hs (right a)))).div_const 2
  convert h using 1
  unfold sigmaTangent
  simp_rw [←Finset.mul_sum]
  dsimp only [X]; ring

/-- Same exchange of derivative and expectation for the original instantaneous
polynomial source at any fixed time, before identification with correlations. -/
theorem mean_instantaneous_source_hasDerivAt (hn : 0<n) (T : ℝ≥0) :
    let F := fun d (z : PreparedSample n M) => sigma (microPath ν g ε d z T).2
    Integrable (fun z => deriv (fun d => F d z) 0) P ∧
      HasDerivAt (fun d => ∫ z,F d z ∂P) (∫ z,deriv (fun d => F d z) 0 ∂P) 0 := by
  let F := fun d (z : PreparedSample n M) => sigma (microPath ν g ε d z T).2
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  have hm (d) : Measurable (F d) := sigma_phase_continuous.measurable.comp
    (((preparedState_progMeasurable hν hg hε d).stronglyAdapted.adapted _).mono ((bathFiltration n M).le _) le_rfl)
  obtain ⟨B,hB,hB0,hbd⟩ := physical_sigma_temperature_lipschitz (n:=n) (M:=M) hν hg hε T
  apply differentiate_mean F _ B (fun d => (hm d).aestronglyMeasurable)
    ((equilibrium_source_memLp hν hg hε hn T).integrable (by norm_num)) hB hB0 _
    (fun z d e hd he => hbd z d e hd he T ⟨T.coe_nonneg,le_rfl⟩)
  intro z
  obtain ⟨Y,_,hv⟩ := instantaneous_source_variation hν hg hε T z
  have hh := hv ⟨T,T.coe_nonneg,le_rfl⟩
  exact hh.differentiableAt.hasDerivAt

end
end SlabHeat3D
