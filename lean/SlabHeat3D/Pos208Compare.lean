import SlabHeat3D.Pos208Box
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {k : FreeWaves}

include p in
/-- Apply regular coarea on the patch and then the exact outer
marginal (208), keeping the angular normalization on the same side. -/
theorem graph_upper208 (C : RegularCollisionChart ν k)
    {K : Set FreeWaves} {f : FreeWaves → ℝ} (i : IsCompact K) (b : K ⊆ collisionPatch C)
    (c : Continuous f) (s : Function.support f ⊆ K) (a : ∀ w,f w ∈ Set.Icc (0:ℝ) 1)
    (v : ∀ w,f w≤density208 ν w) {g : SlabWave → ℝ} (cg : Continuous g)
    (e : ∀ x,g x∈Set.Icc 0 1) :
    (∫⁻ z : CollisionBase,ENNReal.ofReal (collisionGraphTest C (fun w => f w*g w.1) (0,z)))≤
      ∫⁻ x,(collisionAngularVolume*ENNReal.ofReal (loss208 ν x))*ENNReal.ofReal (g x) ∂waveLaw := by
  have q := (regular_resonance_coarea p).2 k C K i b (fun w => f w*g w.1)
    (c.mul (cg.comp continuous_fst)) (fun _ hw => s (left_ne_zero_of_mul hw))
    (fun w => ⟨mul_nonneg (a w).1 (e _).1,mul_le_one₀ (a w).2 (e _).1 (e _).2⟩)
  have mg := cg.measurable.ennreal_ofReal
  have ml := (loss_cont208 p).measurable.ennreal_ofReal
  have md := (density_cont208 p).measurable.ennreal_ofReal
  have t := congrArg (fun m : Measure SlabWave => ∫⁻ x,ENNReal.ofReal (g x) ∂m)
    (marginal_measure208 p)
  dsimp only at t
  rw [lintegral_map mg measurable_fst,lintegral_withDensity_eq_lintegral_mul _ ml mg,
    lintegral_withDensity_eq_lintegral_mul _ md (show Measurable (fun w : FreeWaves => ENNReal.ofReal (g w.1)) from mg.comp measurable_fst)] at t
  simp only [Pi.mul_apply] at t q
  simp only [mul_assoc]
  rw [← q,lintegral_const_mul collisionAngularVolume (ml.mul mg),t]
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun w => ?_) (zero_le _)
  rw [ENNReal.ofReal_mul (a w).1]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (v w)) (zero_le _)

end
end SlabHeat3D.EulerSum
