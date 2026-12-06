import SlabHeat3D.ResonanceDensity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- (a,b,c,d) goes to (c,d,b,a), reversing the phase and cycling all four legs. -/
private def cycle (k : FreeWaves) : FreeWaves := (k.2.2,k.1+(k.2.1-k.2.2),k.2.1)

private theorem shift_law (v : SlabWave) :
    MeasurePreserving (fun x => x+v) waveLaw waveLaw := by
  have t (w : WaveCircle) : MeasurePreserving (fun y => y+w) waveHaar waveHaar := by
    unfold waveHaar
    exact measurePreserving_add_right _ _
  exact (t v.1).prod ((t v.2.1).prod (t v.2.2))

private theorem cycle_law : MeasurePreserving cycle freeLaw freeLaw := by
  have s : MeasurePreserving (fun k : FreeWaves => (k.1,k.2.2,k.2.1)) freeLaw freeLaw :=
    (MeasurePreserving.id waveLaw).prod Measure.measurePreserving_swap
  have a := measurePreserving_prodAssoc waveLaw waveLaw waveLaw
  let g := fun (z : SlabWave × SlabWave) (w : SlabWave) => w+(z.2-z.1)
  have m : Measurable (Function.uncurry g) :=
    (continuous_snd.add (continuous_fst.snd.sub continuous_fst.fst)).measurable
  have t := (MeasurePreserving.id (waveLaw.prod waveLaw)).skew_product (g:=g)
    (μc:=waveLaw) (μd:=waveLaw) m (Eventually.of_forall fun z => (shift_law (z.2-z.1)).map_eq)
  exact s.comp (a.comp (t.comp (Measure.measurePreserving_swap.comp s)))

private theorem cycle_phase (ν : ℝ) (k : FreeWaves) :
    collisionPhase ν (cycle k)= -collisionPhase ν k := by
  rw [phase_four,phase_four,cycle]
  dsimp only
  rw [show k.2.2+(k.1+(k.2.1-k.2.2))-k.2.1=k.1 by abel,
      ←add_sub_assoc]
  ring

private theorem cycle_measure (ν : ℝ) {η : ℝ} (p : 0<η) :
    MeasurePreserving cycle (resonanceMeasure ν η) (resonanceMeasure ν η) := by
  let D := fun k => ENNReal.ofReal (poissonWidth η (collisionPhase ν k))
  have c : Measurable D := (resonance_density_cont ν p).measurable.ennreal_ofReal
  have e (k) : D (cycle k)=D k := by simp [D,cycle_phase,poissonWidth]
  refine ⟨cycle_law.measurable,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply cycle_law.measurable hs,resonanceMeasure,
    withDensity_apply _ (cycle_law.measurable hs),withDensity_apply _ hs,
    ←lintegral_indicator (cycle_law.measurable hs),←lintegral_indicator hs,
    ←cycle_law.lintegral_comp (c.indicator hs)]
  apply lintegral_congr
  intro k
  change (cycle ⁻¹' s).indicator D k=s.indicator D (cycle k)
  by_cases h : cycle k ∈ s <;> simp [Set.indicator,h,e]

theorem same_leg_law (ν : ℝ) {η : ℝ} (p : 0<η) (i : Fin 4) :
    (resonanceMeasure ν η).map (fun k => collisionWaves k i)=
      (resonanceMeasure ν η).map Prod.fst := by
  let L := fun j k => collisionWaves k j
  let M := fun j => (resonanceMeasure ν η).map (L j)
  have t (j l : Fin 4) (h : ∀ k,L j (cycle k)=L l k) : M l=M j := by
    have a := cycle_measure ν p
    unfold M
    rw [←show L j ∘ cycle=L l from funext h,←Measure.map_map (collision_leg_cont j).measurable
      a.measurable,a.map_eq]
  have x : M 2=M 0 := t 0 2 (fun _ => rfl)
  have y : M 1=M 0 := (t 2 1 (fun _ => rfl)).trans x
  have z : M 3=M 0 := (t 1 3 (fun k => add_sub_assoc _ _ _ |>.symm)).trans y
  change M i=M 0
  fin_cases i
  · rfl
  · exact y
  · exact x
  · exact z

end
end SlabHeat3D
