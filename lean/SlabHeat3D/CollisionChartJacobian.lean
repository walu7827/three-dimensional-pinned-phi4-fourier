import SlabHeat3D.CollisionParameterWidth
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- R6 before (54). A fixed linear identification allows the Euclidean
Jacobian theorem to act on the nine angular increments. Its Haar factor
and the local Jacobian bound are both independent of the tube and width. -/
theorem collision_chart_jacobian {ν : ℝ} {k : FreeWaves} (C : CollisionMorseChart ν k) :
    ∃ O : Set MorsePoint,IsOpen O ∧ 0 ∈ O ∧ ∃ K : ℝ≥0∞,K≠∞ ∧
      ∀ A ⊆ O,MeasurableSet A → MeasurableSet (C.toOffset '' A) ∧
        ∀ g : WaveOffsets → ℝ≥0∞,Measurable g →
          (∫⁻ u in C.toOffset '' A,g u)≤K*(∫⁻ x in A,g (C.toOffset x)) := by
  have dim : Module.finrank ℝ WaveOffsets=Module.finrank ℝ MorsePoint := by
    simp [WaveOffsets,RealTriple,MorsePoint,MorseParameter,MorseVariable,Module.finrank_prod]
  obtain ⟨E⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq dim
  let W := E.toContinuousLinearEquiv
  let F := W ∘ C.toOffset
  have sm : ContDiffAt ℝ ⊤ F 0 := W.contDiff.contDiffAt.comp _ C.to_smooth
  let J := fun x => |(fderiv ℝ F x).det|
  let L := J 0+1
  have j : ContinuousAt J 0 :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (sm.continuousAt_fderiv (by simp))).abs
  have ev := (C.left.and (sm.eventually (by simp))).and
    (j.eventually (gt_mem_nhds (show J 0<L by unfold L; linarith)))
  obtain ⟨O,sub,op,z⟩ := mem_nhds_iff.mp ev
  letI : (volume : Measure WaveOffsets).IsAddHaarMeasure := by
    simp only [WaveOffsets,RealTriple,Measure.volume_eq_prod]
    infer_instance
  letI : (volume : Measure MorsePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let μ := (volume : Measure WaveOffsets).map W
  letI : μ.IsAddHaarMeasure := W.isAddHaarMeasure_map volume
  let c := μ.addHaarScalarFactor volume
  have scale : μ=(c:ℝ≥0∞) • volume := by
    rw [Measure.coe_nnreal_smul]
    exact Measure.isAddLeftInvariant_eq_smul μ volume
  refine ⟨O,op,z,(c:ℝ≥0∞)*ENNReal.ofReal L,by finiteness,?_⟩
  intro A hA mA
  have d : ∀ x ∈ A,HasFDerivWithinAt F (fderiv ℝ F x) A x := fun x hx =>
    ((sub (hA hx)).1.2.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have inj : Set.InjOn F A := by
    intro x hx y hy e
    have t := W.injective e
    exact (sub (hA hx)).1.1.symm.trans ((congrArg C.fromOffset t).trans (sub (hA hy)).1.1)
  have m := measurable_image_of_fderivWithin mA d inj
  have pre : W ⁻¹' (F '' A)=C.toOffset '' A := by
    rw [show F=W ∘ C.toOffset from rfl,Set.image_comp,W.injective.preimage_image]
  refine ⟨pre ▸ m.preimage W.continuous.measurable,?_⟩
  intro g mg
  have t : (∫⁻ u in C.toOffset '' A,g u)=∫⁻ v in F '' A,g (W.symm v) ∂μ := by
    unfold μ
    rw [Measure.restrict_map W.continuous.measurable m,pre,
      lintegral_map (f := fun v => g (W.symm v)) (mg.comp W.symm.continuous.measurable) W.continuous.measurable]
    simp
  rw [t,scale,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,mul_assoc,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume mA d inj,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul' le_rfl
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem mA] with x hx
  simp only [F,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_lt (sub (hA hx)).2)) le_rfl

end
end SlabHeat3D
