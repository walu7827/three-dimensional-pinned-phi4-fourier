import SlabHeat3D.CollisionGraphIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- R1 regular delta measure, specified independently of the width limit
by its graph formula. In a chart (a,z) with a the phase, integrate at
a=0 against dz divided by the absolute angular partial derivative and
by (2π)^9. The critical set receives no additional measure. -/
def IsRegularCoarea (ν : ℝ) (ρ : FiniteMeasure FreeWaves) : Prop :=
  (∀ᵐ k ∂(ρ : Measure FreeWaves),fderiv ℝ (collisionChart ν k) 0≠0) ∧
  ∀ k (C : RegularCollisionChart ν k) (K : Set FreeWaves),IsCompact K →
    K ⊆ collisionPatch C → ∀ f : FreeWaves → ℝ,Continuous f → Function.support f ⊆ K →
      (∀ w,f w ∈ Set.Icc (0:ℝ) 1) →
      collisionAngularVolume*(∫⁻ w,ENNReal.ofReal (f w) ∂(ρ : Measure FreeWaves))=
        ∫⁻ z : CollisionBase,ENNReal.ofReal (collisionGraphTest C f (0,z))

/-- The critical-set and regular-patch parts of the withdrawal argument
apply to the very same subsequential limit of the original measures. -/
theorem weak_regular_coarea {ν : ℝ} (p : 0<ν) {L : Filter ℝ} [L.NeBot]
    (l : L≤𝓝[>] 0) {ρ : FiniteMeasure FreeWaves}
    (t : Tendsto (finiteResonance ν p) L (𝓝 ρ)) : IsRegularCoarea ν ρ := by
  refine ⟨weak_regular_collision p l t,?_⟩
  intro k C K b s f c u v
  let g : BoundedContinuousFunction FreeWaves ℝ≥0 :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun w => ⟨f w,(v w).1⟩,c.subtype_mk _⟩
  have eq (w) : (g w : ℝ≥0∞)=ENNReal.ofReal (f w) := ENNReal.coe_nnreal_eq _
  have a := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp t g
  simp_rw [eq] at a
  have h := ENNReal.Tendsto.const_mul a (Or.inr collision_angular_volume_ne_top)
  obtain ⟨d,m⟩ := collision_graph_test_continuous p C f c b s u
  apply tendsto_nhds_unique h
  apply ((collision_poisson_slice _ d m).mono_left l).congr'
  filter_upwards [l self_mem_nhdsWithin] with η hη
  exact (collision_graph_integral p hη C f c b s u).symm

end
end SlabHeat3D
