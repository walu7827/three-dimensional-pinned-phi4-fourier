import SlabHeat3D.CollisionSmoothCutoff
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- The angular bound applies to the original normalized resonance
measure on the inverse image of any measurable tube cover. -/
theorem resonance_angle_bound {ν η : ℝ} (h : 0<η) (k : FreeWaves)
    {R : FreeWaves → WaveOffsets} (m : Measurable R)
    (inv : ∀ w,shiftWaves k (R w)=w) (dom : freeLaw.map R≤volume)
    {A : Set WaveOffsets} (ma : MeasurableSet A) :
    resonanceMeasure ν η (R ⁻¹' A)≤
      ∫⁻ u in A,ENNReal.ofReal (poissonWidth η (collisionChart ν k u)) := by
  let g := fun u => ENNReal.ofReal (poissonWidth η (collisionChart ν k u))
  have mg : Measurable g :=
    ((resonance_density_cont ν h).comp (shiftWaves_continuous k)).measurable.ennreal_ofReal
  have b : (∫⁻ u in A,g u ∂freeLaw.map R)≤∫⁻ u in A,g u :=
    lintegral_mono' (Measure.restrict_mono (Set.Subset.refl _) dom) (fun _ => le_rfl)
  rw [Measure.restrict_map m ma,lintegral_map mg m] at b
  unfold resonanceMeasure
  rw [withDensity_apply _ (m ma)]
  apply le_trans _ b
  apply lintegral_mono
  intro w
  change _≤ENNReal.ofReal (poissonWidth η (collisionPhase ν (shiftWaves k (R w))))
  rw [inv]

private theorem cutoff_limit {ν : ℝ} (p : 0<ν) {L : Filter ℝ} [L.NeBot]
    (l : L≤𝓝[>] 0) {ρ : FiniteMeasure FreeWaves}
    (t : Tendsto (finiteResonance ν p) L (𝓝 ρ))
    {E A : Set FreeWaves} (ma : MeasurableSet A) {K : ℝ≥0∞}
    (b : ∀ η : ℝ,0<η → resonanceMeasure ν η A≤K)
    (f : FreeWaves → ℝ) (c : Continuous f) (ran : ∀ w,f w ∈ Set.Icc (0:ℝ) 1)
    (one : ∀ w ∈ E,f w=1) (off : ∀ w,f w≠0 → w ∈ A) :
    (ρ : Measure FreeWaves) E≤K := by
  let g : BoundedContinuousFunction FreeWaves ℝ≥0 :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun w => ⟨f w,(ran w).1⟩,c.subtype_mk _⟩
  have eq (w) : (g w : ℝ≥0∞)=ENNReal.ofReal (f w) := ENNReal.coe_nnreal_eq _
  let S := {w | f w=1}
  have ms : MeasurableSet S := measurableSet_eq_fun c.measurable measurable_const
  have a : (ρ : Measure FreeWaves) E≤∫⁻ w,(g w : ℝ≥0∞) ∂(ρ : Measure FreeWaves) := by
    apply (measure_mono (show E ⊆ S from fun w hw => one w hw)).trans
    rw [←lintegral_indicator_one ms]
    apply lintegral_mono
    intro w
    simp only [eq]
    by_cases h : w ∈ S
    · rw [Set.indicator_of_mem h,show f w=1 from h,ENNReal.ofReal_one]
      exact le_rfl
    · rw [Set.indicator_of_notMem h]
      exact zero_le _
  apply a.trans
  apply le_of_tendsto (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp t g)
  have pos : ∀ᶠ η in L,0<η := l self_mem_nhdsWithin
  filter_upwards [pos] with η h
  apply le_trans _ (b η h)
  rw [←lintegral_indicator_one ma]
  change (∫⁻ w,(g w : ℝ≥0∞) ∂resonanceMeasure ν η)≤_
  apply lintegral_mono
  intro w
  simp only [eq]
  by_cases hw : w ∈ A
  · rw [Set.indicator_of_mem hw]
    exact (ENNReal.ofReal_le_ofReal (ran w).2).trans_eq ENNReal.ofReal_one
  · rw [Set.indicator_of_notMem hw,show f w=0 from not_ne_iff.mp (mt (off w) hw),ENNReal.ofReal_zero]

/-- R6 before (54). Transfer each fixed smooth cutoff to the weak limit
before sending the tube radius to zero. No measurability of the critical
set is required in the outer measure conclusion. -/
theorem weak_critical_patch {ν : ℝ} (p : 0<ν) {L : Filter ℝ} [L.NeBot]
    (l : L≤𝓝[>] 0) {ρ : FiniteMeasure FreeWaves}
    (t : Tendsto (finiteResonance ν p) L (𝓝 ρ))
    {k : FreeWaves} (C : CollisionMorseChart ν k) :
    ∃ V : Set FreeWaves,IsOpen V ∧ k ∈ V ∧
      (ρ : Measure FreeWaves) (V ∩ {w | fderiv ℝ (collisionChart ν w) 0=0})=0 := by
  obtain ⟨R,m,z,inv,c,dom⟩ := collision_angle_section k
  obtain ⟨U,o,u,crit,K,hK,b⟩ := collision_offset_tube C
  obtain ⟨V,v,kV,cut⟩ := collision_smooth_cutoff C R z inv c o u crit
  refine ⟨V,v,kV,le_antisymm ?_ (zero_le _)⟩
  have lim : Tendsto (fun r : ℝ => K*ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
    have a : Tendsto ENNReal.ofReal (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using ENNReal.Tendsto.const_mul a (Or.inr hK)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨A,ma,sub,bound⟩ := b r hr
  obtain ⟨f,_,cf,ran,one,off⟩ := cut r hr
  exact cutoff_limit p l t (m ma)
    (fun η h => (resonance_angle_bound h k m inv dom ma).trans (bound η h))
    (f ∘ R) cf (fun w => ran (R w)) (fun w hw => one w hw.1 hw.2)
    (fun w h => sub _ (off _ h).1 (off _ h).2)

end
end SlabHeat3D
