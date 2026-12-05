import SlabHeat3D.AngularSchwartz
import SlabHeat3D.SourceTimeTest
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped ContDiff SchwartzMap FourierTransform Interval

/-- The same Schwartz density works on the entire nonnegative axis,
including times larger than B, and for all boards. -/
theorem source_weight_exists {ℓ B : ℝ} (hl : 0<ℓ) {ψ : ℝ → ℂ}
    (c : ContDiff ℝ ∞ ψ) (s : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ β : 𝓢(ℝ,ℂ),∀ a : ℝ,0≤a →
      (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a ∧
      (∫ η,β η*portPhase η a)=∫ r in Ioc 0 (ℓ*B),ψ r*hitBy (ℓ*a) r := by
  obtain ⟨k,_,e⟩ := source_time_extension hl c s
  refine ⟨angularSchwartz k,fun a ha => ?_⟩
  have v := (angular_schwartz_inversion k a).trans (e a ha)
  exact ⟨v,v.trans (source_time_hits hl s ha)⟩

end
end SlabHeat3D
