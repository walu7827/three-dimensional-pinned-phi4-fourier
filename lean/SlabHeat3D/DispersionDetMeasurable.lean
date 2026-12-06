import SlabHeat3D.AngularDispersionHessian
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- A measurable representative of each angle. Derivatives are taken
in the translated chart, never by differentiating this section at its seam. -/
theorem angle_representative :
    ∃ R : SlabWave → RealTriple,Measurable R ∧ ∀ k,torusAngles (R k)=k := by
  let e := AddCircle.measurableEquivIoc (2*π) 0
  let r := fun k : WaveCircle => (e k).val
  have m : Measurable r := measurable_subtype_coe.comp e.measurable
  have t (k) : (r k:WaveCircle)=k := e.symm_apply_apply k
  exact ⟨fun k => (r k.1,r k.2.1,r k.2.2),
    (m.comp measurable_fst).prodMk ((m.comp measurable_snd.fst).prodMk
      (m.comp measurable_snd.snd)),fun k => by simp [torusAngles,t]⟩

theorem dispersion_det_measurable {ν : ℝ} (p : 0<ν) :
    Measurable (fun k => (dispersionHessian ν k).det) := by
  obtain ⟨R,m,h⟩ := angle_representative
  simpa only [Function.comp_def,h] using (angular_det_analytic p).continuous.measurable.comp m

end
end SlabHeat3D
