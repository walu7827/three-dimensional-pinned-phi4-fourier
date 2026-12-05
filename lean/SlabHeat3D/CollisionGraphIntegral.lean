import SlabHeat3D.CollisionGraphTest
import SlabHeat3D.CollisionGraphJacobian
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem localize {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (m : MeasurableSet S) (g : X → ℝ≥0∞) (h : ∀ x,x ∉ S → g x=0) :
    (∫⁻ x,g x ∂μ)=∫⁻ x in S,g x ∂μ := by
  rw [←lintegral_indicator m,Set.indicator_eq_self.mpr
    (show Function.support g ⊆ S from fun x hx => by by_contra n; exact hx (h x n))]

/-- Exact positive-width change of variables in one regular chart.
The factor on the left converts the three probability Haar measures
to the nine ordinary angular differentials. -/
theorem collision_graph_integral {ν η : ℝ} (p : 0<ν) (h : 0<η) {k : FreeWaves}
    (C : RegularCollisionChart ν k) (f : FreeWaves → ℝ) (c : Continuous f)
    {K : Set FreeWaves} (b : IsCompact K) (s : K ⊆ collisionPatch C)
    (u : Function.support f ⊆ K) :
    collisionAngularVolume*(∫⁻ w,ENNReal.ofReal (f w) ∂resonanceMeasure ν η)=
      ∫⁻ y : CollisionBox,ENNReal.ofReal (poissonWidth η y.1)*
        ENNReal.ofReal (collisionGraphTest C f y) := by
  let a := fun w => ENNReal.ofReal (poissonWidth η (collisionPhase ν w))
  let g := fun w => a w*ENNReal.ofReal (f w)
  let v := fun y : CollisionBox => ENNReal.ofReal (poissonWidth η y.1)*
    ENNReal.ofReal (collisionGraphTest C f y)
  have ma : Measurable a := (resonance_density_cont ν h).measurable.ennreal_ofReal
  have mg : Measurable g := ma.mul c.measurable.ennreal_ofReal
  have mv : Measurable v :=
    (((poissonWidth_continuous h).comp continuous_fst).measurable.ennreal_ofReal).mul
      (collision_graph_test_continuous p C f c b s u).1.measurable.ennreal_ofReal
  have off (w) (n : w ∉ collisionPatch C) : g w=0 := by
    have z : f w=0 := not_ne_iff.mp (fun t => n (s (u t)))
    simp [g,z]
  have out (y) (n : y ∉ C.e.target) : v y=0 := by
    simp [v,collisionGraphTest,n]
  rw [resonanceMeasure,lintegral_withDensity_eq_lintegral_mul freeLaw ma
    c.measurable.ennreal_ofReal]
  change collisionAngularVolume*(∫⁻ w,g w ∂freeLaw)=∫⁻ y,v y
  rw [localize (collision_patch_open C).measurableSet g off,
    ←smul_eq_mul,←lintegral_smul_measure,←Measure.restrict_smul,
    localize C.e.open_target.measurableSet v out,
    collision_graph_jacobian (graphPhase_smooth p k C.E) C.e C.eq v mv]
  change (∫⁻ w in graphWave k C.E '' C.e.source,g w ∂(collisionAngularVolume • freeLaw))=_
  rw [←C.law.lintegral_comp mg]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem C.e.open_source.measurableSet] with x hx
  have d := abs_pos.mpr (C.regular x hx)
  change g (graphWave k C.E x)=ENNReal.ofReal |phasePartial (graphPhase ν k C.E) x| * v (C.e x)
  unfold v collisionGraphTest
  rw [Set.indicator_of_mem (C.e.map_source hx),C.e.left_inv hx,
    ENNReal.ofReal_div_of_pos d,mul_left_comm,
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr d).ne' ENNReal.ofReal_ne_top,C.eq]
  rfl

end
end SlabHeat3D
