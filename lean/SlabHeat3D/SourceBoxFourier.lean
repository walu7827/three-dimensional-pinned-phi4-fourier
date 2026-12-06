import SlabHeat3D.SourceFourierMeasure
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff Matrix SchwartzMap

/-- First use inversion on total time, then move the first time inside.
The outer time measure can be the face half-line. -/
theorem source_box_fourier {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {m : Measure ℝ} [SFinite m] {b w : ℝ → ℂ} (ib : Integrable b) (r : ℝ)
    (inv : ∀ t,0≤t → (∫ η,b η*portPhase (η/r) t)=w t)
    (ms : ∀ᵐ s ∂m,0≤s) {d : E → ℝ} (md : Measurable d) (pos : ∀ᵐ x ∂μ,0≤d x)
    {f : ℝ → E → ℂ} (i : Integrable (Function.uncurry f) (m.prod μ))
    {F : ℝ → E → ℂ}
    (read : ∀ η,∀ᵐ x ∂μ,(∫ s,portPhase (η/r) s*f s x ∂m)=F η x) :
    Integrable (fun η => b η*∫ x,portPhase (η/r) (d x)*F η x ∂μ) ∧
    (∫ s,∫ x,w (s+d x)*f s x ∂μ ∂m)=∫ η,b η*∫ x,portPhase (η/r) (d x)*F η x ∂μ := by
  let a := fun p : ℝ × E => p.1+d p.2
  have ma : Measurable a := measurable_fst.add (md.comp measurable_snd)
  have ha : ∀ᵐ p ∂m.prod μ,0≤a p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ms,
      Measure.quasiMeasurePreserving_snd.ae pos] with p h k
    exact add_nonneg h k
  obtain ⟨j,k,q⟩ := source_fourier_measure ib r inv ma ha i
  have e (η : ℝ) : (∫ p,portPhase (η/r) (a p)*Function.uncurry f p ∂m.prod μ)=
      ∫ x,portPhase (η/r) (d x)*F η x ∂μ := by
    have l : Integrable (fun p => portPhase (η/r) (a p)*Function.uncurry f p) (m.prod μ) :=
      i.bdd_mul ((phase_cont _).measurable.comp ma).aestronglyMeasurable
        (Eventually.of_forall fun p => (port_phase_unit _ _).le)
    rw [integral_prod_symm _ l]
    apply integral_congr_ae
    filter_upwards [read η] with x hx
    rw [←hx,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    simp only [a,Function.uncurry,source_phase_sum]
    ring
  simp_rw [e] at k q
  exact ⟨k,(integral_prod _ j).symm.trans q⟩

end
end SlabHeat3D
