import SlabHeat3D.SlabAxes
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw
variable {ν ℓ : ℝ}

def axisTriple (i : Option Bool) (k : FreeWaves) : FreeWaves :=
  (axisWave i k.1,axisWave i k.2.1,axisWave i k.2.2)

theorem axis_triple_twice (i : Option Bool) : Function.Involutive (axisTriple i) := by
  intro k
  simp [axisTriple,axis_wave_twice _ _]

private theorem triple_cont (i : Option Bool) : Continuous (axisTriple i) := by
  have t : Continuous (axisWave i) := by
    rcases i with _|(_|_)
    · change Continuous (fun k : SlabWave => (-k.1,k.2))
      fun_prop
    · simp only [axisWave]
      fun_prop
    · simp only [axisWave]
      fun_prop
  exact (t.comp continuous_fst).prodMk
    ((t.comp continuous_snd.fst).prodMk (t.comp continuous_snd.snd))

theorem axis_collision_wave (i : Option Bool) (k : FreeWaves) (j : Fin 4) :
    collisionWaves (axisTriple i k) j=axisWave i (collisionWaves k j) := by
  fin_cases j
  · rfl
  · rfl
  · rfl
  · change axisWave i k.1+axisWave i k.2.1-axisWave i k.2.2=axisWave i (k.1+k.2.1-k.2.2)
    rcases i with _|(_|_) <;> simp [axisWave,reflectNormal,Prod.mk_add_mk,sub_eq_add_neg,add_comm]

private theorem width_invariant (i : Option Bool) {η : ℝ} (q : 0<η) :
    (resonanceMeasure ν η).map (axisTriple i)=resonanceMeasure ν η := by
  have m : MeasurePreserving (axisTriple i) freeLaw freeLaw :=
    (axis_wave_law i).prod ((axis_wave_law i).prod (axis_wave_law i))
  have t (k) : collisionPhase ν (axisTriple i k)=collisionPhase ν k := by
    simp only [collisionPhase,axis_collision_wave,axis_frequency]
  ext E h
  rw [Measure.map_apply m.measurable h,resonanceMeasure,withDensity_apply _ (m.measurable h),
    withDensity_apply _ h,←m.setLIntegral_comp_preimage h
      (resonance_density_cont ν q).measurable.ennreal_ofReal]
  simp only [t]

/-- R12 §5. Common reflection preserves the prescribed regular measure,
including the fourth wave fixed by momentum conservation. -/
theorem axis_resonance_law (p : 0<ν) (i : Option Bool) :
    MeasurePreserving (axisTriple i) (regularResonance ν p : Measure FreeWaves)
      (regularResonance ν p : Measure FreeWaves) := by
  have l := tendsto_regular_resonance p
  have t := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ l (triple_cont i)
  have e : (regularResonance ν p).map (axisTriple i)=regularResonance ν p := by
    apply tendsto_nhds_unique t
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with η h
    exact FiniteMeasure.toMeasure_injective (width_invariant i h).symm
  exact ⟨(triple_cont i).measurable,congrArg FiniteMeasure.toMeasure e⟩

theorem axis_collision_form (p : 0<ν) (i : Option Bool) (f g : SlabWave → ℂ) :
    regularCollisionForm ν p (f ∘ axisWave i) (g ∘ axisWave i)=regularCollisionForm ν p f g := by
  have m := axis_resonance_law p i
  have b := (MeasurableEquiv.ofInvolutive _ (axis_triple_twice i) m.measurable).measurableEmbedding
  unfold regularCollisionForm
  congr 1
  refine Eq.trans ?_ (m.integral_comp b _)
  simp only [collisionDifference,axis_collision_wave,axis_frequency,Function.comp_apply]

end
end SlabHeat3D
