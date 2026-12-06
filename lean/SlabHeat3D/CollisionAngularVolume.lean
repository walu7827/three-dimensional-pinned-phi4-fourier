import SlabHeat3D.WeakRegularCollision
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- In real angles the reciprocal of the probability Haar density. -/
def collisionAngularVolume : ℝ≥0∞ := (ENNReal.ofReal (2*π))^9

theorem collision_angular_volume_pos : 0<collisionAngularVolume := by
  unfold collisionAngularVolume
  positivity

theorem collision_angular_volume_ne_top : collisionAngularVolume≠∞ := by
  unfold collisionAngularVolume
  finiteness

private def Fundamental {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [Zero X]
    (T : X → Y) (μ : Measure X) (ν : Measure Y) : Prop :=
  IsOpenMap T ∧ ∃ B ∈ 𝓝 (0:X),Set.InjOn T B ∧ MeasurePreserving T (μ.restrict B) ν

private theorem Fundamental.pair {X Y Z W : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    [Zero X] [Zero Z] {T : X → Y} {P : Z → W}
    {μ : Measure X} {ν : Measure Y} {σ : Measure Z} {τ : Measure W}
    [SFinite μ] [SFinite σ] {a b : ℝ≥0∞}
    (t : Fundamental T μ (a • ν)) (p : Fundamental P σ (b • τ)) [SFinite τ] :
    Fundamental (Prod.map T P) (μ.prod σ) ((a*b) • ν.prod τ) := by
  obtain ⟨o,B,h,i,m⟩ := t
  obtain ⟨q,D,g,j,n⟩ := p
  refine ⟨o.prodMap q,B ×ˢ D,prod_mem_nhds h g,?_,?_⟩
  · intro x hx y hy e
    exact Prod.ext (i hx.1 hy.1 (congrArg Prod.fst e)) (j hx.2 hy.2 (congrArg Prod.snd e))
  · have v := m.prod n
    rw [Measure.prod_restrict,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul] at v
    exact v

private theorem circle_fundamental (k : WaveCircle) :
    Fundamental (fun t : ℝ => k+(t:WaveCircle)) volume
      (ENNReal.ofReal (2*π) • waveHaar) := by
  let B := Set.Ioc (-π) (-π+2*π)
  have o : IsOpenMap (fun t : ℝ => (t:WaveCircle)) := QuotientAddGroup.isOpenMap_coe
  refine ⟨(isOpenMap_add_left k).comp o,B,Ioc_mem_nhds (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]),?_,?_⟩
  · intro x hx y hy e
    have v := congrArg (AddCircle.equivIoc (2*π) (-π)) (add_left_cancel e)
    rw [AddCircle.equivIoc_coe_eq hx,AddCircle.equivIoc_coe_eq hy] at v
    exact congrArg Subtype.val v
  · unfold waveHaar
    rw [←AddCircle.volume_eq_smul_haarAddCircle]
    exact (measurePreserving_add_left volume k).comp
      (AddCircle.measurePreserving_mk (2*π) (-π))

private theorem wave_fundamental (k : SlabWave) :
    Fundamental (fun t => k+torusAngles t) volume ((ENNReal.ofReal (2*π))^3 • waveLaw) := by
  rw [show (ENNReal.ofReal (2*π))^3=ENNReal.ofReal (2*π)*
    (ENNReal.ofReal (2*π)*ENNReal.ofReal (2*π)) by ring]
  exact (circle_fundamental k.1).pair
    ((circle_fundamental k.2.1).pair (circle_fundamental k.2.2))

/-- Exact local measure identity. The half-open fundamental box contains
the origin in its interior and carries all nine normalization factors. -/
theorem collision_angular_volume (k : FreeWaves) :
    IsOpenMap (shiftWaves k) ∧ ∃ B ∈ 𝓝 (0:WaveOffsets),Set.InjOn (shiftWaves k) B ∧
      MeasurePreserving (shiftWaves k) (volume.restrict B) (collisionAngularVolume • freeLaw) := by
  rw [show collisionAngularVolume=(ENNReal.ofReal (2*π))^3*
    ((ENNReal.ofReal (2*π))^3*(ENNReal.ofReal (2*π))^3) by unfold collisionAngularVolume; ring]
  exact (wave_fundamental k.1).pair ((wave_fundamental k.2.1).pair (wave_fundamental k.2.2))

end
end SlabHeat3D
