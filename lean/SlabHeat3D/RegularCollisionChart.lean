import SlabHeat3D.CollisionPhaseGraph
import SlabHeat3D.CollisionAngularVolume
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


def graphWave (k : FreeWaves) (E : CollisionBox ≃L[ℝ] WaveOffsets) :=
  shiftWaves k ∘ E

def graphPhase (ν : ℝ) (k : FreeWaves) (E : CollisionBox ≃L[ℝ] WaveOffsets) :=
  collisionChart ν k ∘ E

/-- Local graph coordinates for the original phase. The angular chart
has the exact normalized Haar law and the phase replaces the first angle. -/
structure RegularCollisionChart (ν : ℝ) (k : FreeWaves) where
  E : CollisionBox ≃L[ℝ] WaveOffsets
  axes : MeasurePreserving E
  e : OpenPartialHomeomorph CollisionBox CollisionBox
  eq : ∀ x,e x=(graphPhase ν k E x,x.2)
  center : 0 ∈ e.source
  regular : ∀ x ∈ e.source,phasePartial (graphPhase ν k E) x≠0
  inj : Set.InjOn (graphWave k E) e.source
  law : MeasurePreserving (graphWave k E) (volume.restrict e.source)
    ((collisionAngularVolume • freeLaw).restrict (graphWave k E '' e.source))

theorem graphWave_continuous (k : FreeWaves) (E : CollisionBox ≃L[ℝ] WaveOffsets) :
    Continuous (graphWave k E) := (shiftWaves_continuous k).comp E.continuous

theorem graphWave_open (k : FreeWaves) (E : CollisionBox ≃L[ℝ] WaveOffsets) :
    IsOpenMap (graphWave k E) :=
  (collision_angular_volume k).1.comp E.toHomeomorph.isOpenMap

theorem graphPhase_smooth {ν : ℝ} (p : 0<ν) (k : FreeWaves)
    (E : CollisionBox ≃L[ℝ] WaveOffsets) : ContDiff ℝ ⊤ (graphPhase ν k E) :=
  (collision_chart_smooth p k).comp E.contDiff

/-- Every regular point admits a graph chart. No lower bound uniform in
the point is needed on its chosen partial derivative. -/
theorem regular_collision_chart {ν : ℝ} (p : 0<ν) (k : FreeWaves)
    (r : fderiv ℝ (collisionChart ν k) 0≠0) : Nonempty (RegularCollisionChart ν k) := by
  obtain ⟨E,m,n⟩ := collision_graph_axes _ r
  have v : phasePartial (graphPhase ν k E) 0≠0 := by
    unfold phasePartial graphPhase
    rw [fderiv_comp _ ((collision_chart_smooth p k).differentiable (by simp) _)
      E.differentiableAt,E.fderiv,map_zero]
    exact n
  obtain ⟨o,B,b,i,t⟩ := collision_angular_volume k
  have h : E ⁻¹' B ∈ 𝓝 (0:CollisionBox) :=
    E.continuous.continuousAt.preimage_mem_nhds (by simpa using b)
  obtain ⟨e,q,z,s,d⟩ := phase_graph_chart (graphPhase_smooth p k E) v h
  refine ⟨⟨E,m,e,q,z,d,?_,?_⟩⟩
  · exact fun _ hx _ hy a => E.injective (i (s hx) (s hy) a)
  · have u := m.restrict_preimage (E.toHomeomorph.measurableEmbedding.measurableSet_image'
      e.open_source.measurableSet)
    change MeasurePreserving E (volume.restrict (E ⁻¹' (E '' e.source)))
      (volume.restrict (E '' e.source)) at u
    rw [E.injective.preimage_image] at u
    have ms : MeasurableSet (shiftWaves k '' (E '' e.source)) :=
      (o _ (E.toHomeomorph.isOpenMap _ e.open_source)).measurableSet
    have a := t.restrict_preimage ms
    rw [Measure.restrict_restrict (t.measurable ms),
      i.preimage_image_inter (Set.image_subset_iff.mpr s)] at a
    unfold graphWave
    rw [Set.image_comp]
    exact a.comp u

end
end SlabHeat3D
