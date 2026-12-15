import SlabHeat3D.AxisResonance
import SlabHeat3D.FourLegBound

/-! # M3, pr:gap null space: exchange of the two outgoing legs

The map `(k₀,k₁,k₂) ↦ (k₀,k₁,k₀+k₁-k₂)` exchanges the third and fourth
legs. It preserves the free law and the resonance phase, hence the regular
resonance measure.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology

variable {ν : ℝ}

def swapTriple (k : FreeWaves) : FreeWaves := (k.1,k.2.1,k.1+k.2.1-k.2.2)

theorem swap_twice : Function.Involutive swapTriple := by
  intro k
  simp only [swapTriple]
  ext <;> simp

theorem swap_cont : Continuous swapTriple := by
  unfold swapTriple; fun_prop

theorem swap_free_law : MeasurePreserving swapTriple freeLaw freeLaw := by
  have inner (a : SlabWave) : MeasurePreserving (fun q : SlabWave × SlabWave => (q.1,a+q.1-q.2))
      (waveLaw.prod waveLaw) (waveLaw.prod waveLaw) := by
    refine (MeasurePreserving.id waveLaw).skew_product (g:=fun b c => a+b-c) (by fun_prop) ?_
    exact Eventually.of_forall fun b => (Measure.measurePreserving_sub_left waveLaw (a+b)).map_eq
  refine (MeasurePreserving.id waveLaw).skew_product
    (g:=fun a (q : SlabWave × SlabWave) => (q.1,a+q.1-q.2)) (by fun_prop) ?_
  exact Eventually.of_forall fun a => (inner a).map_eq

theorem swap_collision_wave (k : FreeWaves) (j : Fin 4) :
    collisionWaves (swapTriple k) j=collisionWaves k (Equiv.swap 2 3 j) := by
  fin_cases j
  · rfl
  · rfl
  · change k.1+k.2.1-k.2.2=collisionWaves k 3; rfl
  · change k.1+k.2.1-(k.1+k.2.1-k.2.2)=collisionWaves k 2
    change _=k.2.2
    abel

theorem swap_phase (k : FreeWaves) : collisionPhase ν (swapTriple k)=collisionPhase ν k := by
  unfold collisionPhase
  simp_rw [swap_collision_wave]
  rw [←Equiv.sum_comp (Equiv.swap (2:Fin 4) 3)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Equiv.swap_apply_self]
  congr 2
  fin_cases j <;> rfl

private theorem swap_width {η : ℝ} (q : 0<η) :
    (resonanceMeasure ν η).map swapTriple=resonanceMeasure ν η := by
  have m := swap_free_law
  ext E h
  rw [Measure.map_apply m.measurable h,resonanceMeasure,withDensity_apply _ (m.measurable h),
    withDensity_apply _ h,←m.setLIntegral_comp_preimage h
      (resonance_density_cont ν q).measurable.ennreal_ofReal]
  simp only [swap_phase]

/-- **The regular resonance is symmetric in the two outgoing legs.** -/
theorem swap_resonance_law (p : 0<ν) :
    MeasurePreserving swapTriple (regularResonance ν p : Measure FreeWaves)
      (regularResonance ν p : Measure FreeWaves) := by
  have l := tendsto_regular_resonance p
  have t := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ l swap_cont
  have e : (regularResonance ν p).map swapTriple=regularResonance ν p := by
    apply tendsto_nhds_unique t
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with η h
    exact FiniteMeasure.toMeasure_injective (swap_width h).symm
  exact ⟨swap_cont.measurable,congrArg FiniteMeasure.toMeasure e⟩

end
end SlabHeat3D
