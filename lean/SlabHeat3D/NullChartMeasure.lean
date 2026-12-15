import SlabHeat3D.NullChart
import SlabHeat3D.RegularResonance
import SlabHeat3D.CollisionGraphTest

/-! # M3, pr:gap null space: the resonance measure in a regular chart

Paper (proof of Proposition pr:gap): "Multiply the identity by a smooth
nonnegative cutoff there, project to the first leg and divide by its
positive marginal." On a regular patch the cut-off regular measure is the
image of Lebesgue measure on the chart slice with density `1/|∂Φ|`. The
graph characterization gives this on continuous tests; finite Borel
measures agreeing on bounded continuous functions are equal.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology NNReal ENNReal

variable {ν : ℝ} {k : FreeWaves}

/-- The surface point over the chart slice, extended by `k` off the target. -/
def chartPoint (C : RegularCollisionChart ν k) (z : CollisionBase) : FreeWaves :=
  open Classical in if (0,z) ∈ C.e.target then graphWave k C.E (C.e.symm (0,z)) else k

theorem slice_open (C : RegularCollisionChart ν k) : IsOpen {z : CollisionBase | (0,z) ∈ C.e.target} :=
  C.e.open_target.preimage (continuous_const.prodMk continuous_id)

theorem chartPoint_measurable (C : RegularCollisionChart ν k) : Measurable (chartPoint C) := by
  classical
  have h := ContinuousOn.measurable_piecewise (s:={z : CollisionBase | (0,z) ∈ C.e.target})
    (f:=fun z => graphWave k C.E (C.e.symm (0,z))) (g:=fun _ => k)
    ((graphWave_continuous k C.E).comp_continuousOn (C.e.continuousOn_symm.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun z hz => hz)))
    continuousOn_const (slice_open C).measurableSet
  convert h using 1

/-- The chart density of a test. -/
def chartDensity (C : RegularCollisionChart ν k) (χ : FreeWaves → ℝ) (z : CollisionBase) : ℝ≥0∞ :=
  ENNReal.ofReal (collisionGraphTest C χ (0,z))

theorem graphTest_mul (C : RegularCollisionChart ν k) (f χ : FreeWaves → ℝ) (z : CollisionBase) :
    collisionGraphTest C (fun w => f w*χ w) (0,z)=f (chartPoint C z)*collisionGraphTest C χ (0,z) := by
  classical
  unfold collisionGraphTest chartPoint
  by_cases h : (0,z) ∈ C.e.target
  · simp only [indicator_of_mem h,if_pos h]; ring
  · simp only [indicator_of_notMem h,mul_zero]

theorem graphTest_nonneg (C : RegularCollisionChart ν k) {χ : FreeWaves → ℝ} (h : ∀ w,0 ≤ χ w)
    (y : CollisionBox) : 0 ≤ collisionGraphTest C χ y := by
  unfold collisionGraphTest
  exact indicator_nonneg (fun y _ => div_nonneg (h _) (abs_nonneg _)) y

variable (p : 0<ν)
include p

/-- The coarea identity for a test with values in `[0,M]`. -/
theorem coarea_scaled (C : RegularCollisionChart ν k) {K : Set FreeWaves} (hK : IsCompact K)
    (hKs : K ⊆ collisionPatch C) {t : FreeWaves → ℝ} (ht : Continuous t) (hs : Function.support t ⊆ K)
    {M : ℝ} (hM : 0<M) (hr : ∀ w,t w ∈ Icc 0 M) :
    collisionAngularVolume*(∫⁻ w,ENNReal.ofReal (t w) ∂(regularResonance ν p : Measure FreeWaves))=
      ∫⁻ z,ENNReal.ofReal (collisionGraphTest C t (0,z)) := by
  have r := (regular_resonance_coarea p).2 k C K hK hKs (fun w => t w/M) (ht.div_const M)
    (fun w hw => hs (by simpa [div_eq_zero_iff,hM.ne'] using hw))
    (fun w => ⟨div_nonneg (hr w).1 hM.le,(div_le_one hM).2 (hr w).2⟩)
  have e1 (w : FreeWaves) : ENNReal.ofReal (t w/M)=ENNReal.ofReal (t w)*ENNReal.ofReal M⁻¹ := by
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (hr w).1]
  have e2 (z : CollisionBase) : ENNReal.ofReal (collisionGraphTest C (fun w => t w/M) (0,z))=
      ENNReal.ofReal (collisionGraphTest C t (0,z))*ENNReal.ofReal M⁻¹ := by
    rw [← ENNReal.ofReal_mul (graphTest_nonneg C (fun w => (hr w).1) _)]
    congr 1
    unfold collisionGraphTest
    by_cases h : ((0:ℝ),z) ∈ C.e.target
    · simp only [indicator_of_mem h]; ring
    · simp only [indicator_of_notMem h,zero_mul]
  simp_rw [e1,e2] at r
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc] at r
  have nz : ENNReal.ofReal M⁻¹ ≠ 0 := by simp [hM]
  exact (ENNReal.mul_left_inj nz ENNReal.ofReal_ne_top).1 r

/-- **The cut-off regular measure is the chart image measure.** -/
theorem chart_measure (C : RegularCollisionChart ν k) {K : Set FreeWaves} (hK : IsCompact K)
    (hKs : K ⊆ collisionPatch C) {χ : FreeWaves → ℝ} (hχ : Continuous χ) (hs : Function.support χ ⊆ K)
    (hr : ∀ w,χ w ∈ Icc (0:ℝ) 1) :
    collisionAngularVolume • (regularResonance ν p : Measure FreeWaves).withDensity
      (fun w => ENNReal.ofReal (χ w))=
      Measure.map (chartPoint C) (volume.withDensity (chartDensity C χ)) := by
  haveI : IsFiniteMeasure ((regularResonance ν p : Measure FreeWaves).withDensity
      (fun w => ENNReal.ofReal (χ w))) := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    refine (HasFiniteIntegral.of_bounded (C:=1) (Eventually.of_forall fun w => ?_))
    rw [Real.norm_eq_abs,abs_of_nonneg (hr w).1]; exact (hr w).2
  haveI : IsFiniteMeasure (collisionAngularVolume • (regularResonance ν p : Measure FreeWaves).withDensity
      (fun w => ENNReal.ofReal (χ w))) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 collision_angular_volume_ne_top) (measure_lt_top _ _)
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have fc : Continuous (fun w => (f w : ℝ)) := NNReal.continuous_coe.comp f.continuous
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn fc.continuousOn
  set M : ℝ := |B|+1
  have hM : 0<M := by positivity
  have fb (w : FreeWaves) : (f w : ℝ) ≤ |B| := by
    have := hB w (mem_univ w)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_abs_self B))
  have t := coarea_scaled p C hK hKs (fc.mul hχ) (t:=fun w => (f w : ℝ)*χ w)
    (fun w hw => hs (fun h => hw (by simp [h]))) hM
    (fun w => ⟨mul_nonneg (f w).2 (hr w).1,
      (mul_le_of_le_one_right (f w).2 (hr w).2).trans ((fb w).trans (by simp [M]))⟩)
  rw [lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul₀
    (hχ.measurable.ennreal_ofReal.aemeasurable) f.continuous.measurable.coe_nnreal_ennreal.aemeasurable]
  have hg : AEMeasurable (fun a => (f (chartPoint C a) : ℝ≥0∞)) volume :=
    (f.continuous.measurable.coe_nnreal_ennreal.comp (chartPoint_measurable C)).aemeasurable
  rw [lintegral_map f.continuous.measurable.coe_nnreal_ennreal (chartPoint_measurable C),
    lintegral_withDensity_eq_lintegral_mul₀ ?_ hg]
  · simp_rw [graphTest_mul] at t
    rw [smul_eq_mul]
    convert t using 2
    · congr 1; funext w
      simp only [Pi.mul_apply]
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (f w : ℝ)),ENNReal.ofReal_coe_nnreal,mul_comm]
    · funext z
      simp only [Pi.mul_apply,chartDensity,Function.comp_apply]
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (f (chartPoint C z) : ℝ)),ENNReal.ofReal_coe_nnreal,mul_comm]
  · unfold chartDensity collisionGraphTest
    refine (Measurable.ennreal_ofReal ?_).aemeasurable
    have := (collision_graph_test_continuous p C χ hχ hK hKs hs).1
    exact (this.comp (continuous_const.prodMk continuous_id)).measurable

/-- **Integrals over a cut-off regular patch in chart coordinates.** -/
theorem chart_integral (C : RegularCollisionChart ν k) {K : Set FreeWaves} (hK : IsCompact K)
    (hKs : K ⊆ collisionPatch C) {χ : FreeWaves → ℝ} (hχ : Continuous χ) (hs : Function.support χ ⊆ K)
    (hr : ∀ w,χ w ∈ Icc (0:ℝ) 1) {h : FreeWaves → ℂ} (hh : StronglyMeasurable h) :
    collisionAngularVolume.toReal*∫ w,(χ w:ℂ)*h w ∂(regularResonance ν p : Measure FreeWaves)=
      ∫ z,(collisionGraphTest C χ (0,z):ℂ)*h (chartPoint C z) := by
  have e := congrArg (fun μ => ∫ w,h w ∂μ) (chart_measure p C hK hKs hχ hs hr)
  simp only at e
  have dm : Measurable (fun z => collisionGraphTest C χ (0,z)) :=
    ((collision_graph_test_continuous p C χ hχ hK hKs hs).1.comp
      (continuous_const.prodMk continuous_id)).measurable
  rw [integral_smul_measure,integral_withDensity_eq_integral_toReal_smul hχ.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_map (chartPoint_measurable C).aemeasurable hh.aestronglyMeasurable] at e
  unfold chartDensity at e
  rw [integral_withDensity_eq_integral_toReal_smul dm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at e
  rw [Complex.real_smul] at e
  convert e using 2
  · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [ENNReal.toReal_ofReal (hr w).1,Complex.real_smul]
  · funext z
    have := graphTest_nonneg C (fun w => (hr w).1) ((0:ℝ),z)
    simp only [ENNReal.toReal_ofReal this,Complex.real_smul]

end
end SlabHeat3D
