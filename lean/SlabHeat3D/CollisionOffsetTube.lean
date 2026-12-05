import SlabHeat3D.CollisionChartJacobian
import SlabHeat3D.CollisionAngleSection
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- One fixed angular neighbourhood and one constant work for every
radius and positive width. The measurable image A contains the tube. -/
theorem collision_offset_tube {ν : ℝ} {k : FreeWaves} (C : CollisionMorseChart ν k) :
    ∃ U : Set WaveOffsets,IsOpen U ∧ 0 ∈ U ∧
      (∀ u ∈ U,fderiv ℝ (collisionChart ν k) u=0 → (C.fromOffset u).2=0) ∧
      ∃ K : ℝ≥0∞,K≠∞ ∧ ∀ r : ℝ,0<r → ∃ A : Set WaveOffsets,MeasurableSet A ∧
        (∀ u ∈ U,‖(C.fromOffset u).2‖<r → u ∈ A) ∧
        ∀ η : ℝ,0<η →
          (∫⁻ u in A,ENNReal.ofReal (poissonWidth η (collisionChart ν k u)))≤
            K*ENNReal.ofReal r := by
  obtain ⟨G,g,z,v,b⟩ := collision_parameter_width C
  obtain ⟨O,o,t,J,j,h⟩ := collision_chart_jacobian C
  have ev : ∀ᶠ x : MorsePoint in 𝓝 0,x ∈ O ∧ x.1 ∈ G :=
    inter_mem (o.mem_nhds t) (continuous_fst.continuousAt.preimage_mem_nhds (g.mem_nhds z))
  obtain ⟨D,d,q,y⟩ := mem_nhds_iff.mp (ev.and (C.phase.and C.critical))
  have m := C.from_smooth.continuousAt
  have n : ∀ᶠ u in 𝓝 0,C.fromOffset u ∈ D := m.preimage_mem_nhds
    (q.mem_nhds (by rwa [C.from_zero]))
  obtain ⟨U,a,w,x⟩ := mem_nhds_iff.mp (n.and C.right)
  refine ⟨U,w,x,?_,J*(ENNReal.ofReal (π- -π)*2*volume G),by finiteness,?_⟩
  · intro u hu hc
    exact (d (a hu).1).2.2 (by rw [(a hu).2]; exact hc)
  intro r hr
  let B := D ∩ Prod.snd ⁻¹' Metric.ball (0:MorseVariable) r
  have mb : MeasurableSet B := q.measurableSet.inter (measurable_snd measurableSet_ball)
  obtain ⟨ma,ja⟩ := h B (fun _ hx => (d hx.1).1.1) mb
  refine ⟨C.toOffset '' B,ma,?_,?_⟩
  · intro u hu l
    exact ⟨C.fromOffset u,⟨(a hu).1,by simpa using l⟩,(a hu).2⟩
  intro η hη
  have mg : Measurable (fun u => ENNReal.ofReal (poissonWidth η (collisionChart ν k u))) :=
    ((resonance_density_cont ν hη).comp (shiftWaves_continuous k)).measurable.ennreal_ofReal
  rw [mul_assoc]
  apply (ja _ mg).trans
  apply mul_le_mul' le_rfl
  have sub : B ⊆ G ×ˢ Metric.ball (0:MorseVariable) r :=
    fun _ hx => ⟨(d hx.1).1.2,hx.2⟩
  refine le_trans ?_ ((lintegral_mono_set sub).trans (b hη hr))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem mb] with u hu
  rw [(d hu.1).2.1]

end
end SlabHeat3D
