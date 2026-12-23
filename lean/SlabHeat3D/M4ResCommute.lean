import SlabHeat3D.M4Isometry

/-!
# M4: operators commuting with the other legs pass through `𝒱`

In le:dir-face the map `𝒱` is built from the generator `A=C'-σ` of the other legs. An operator
on the marked leg (the generator `B_1`, the depth weight `D_κ`, the face projection `Γ`) commutes
with `A`, hence with `e^{tA}`, hence with `x_ξ`, `y_ξ`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter NormedSpace
open scoped Topology RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem orbit_comm (A T : E →L[ℝ] E) (hT : Commute T A) (Y : E) (t : ℝ) :
    T (orbit A Y t)=orbit A (T Y) t := by
  have h : Commute T (exp (t • A)) := (hT.smul_right t).exp_right
  simp only [orbit]
  exact (congrArg (fun F : E →L[ℝ] E => F Y) h.eq)

/-- **`x_ξ`, `y_ξ` commute with operators commuting with `A`.** -/
theorem res_comm (A T : E →L[ℝ] E) (hT : Commute T A) {σ : ℝ} (hσ : 0<σ) (hA : ∀ v,⟪v,A v⟫ ≤ -σ*‖v‖^2)
    (Y : E) (ξ : ℝ) : T (resX A Y ξ)=resX A (T Y) ξ ∧ T (resY A Y ξ)=resY A (T Y) ξ := by
  have hcos := orbit_smul_integrable A hσ hA Y (c:=fun t => Real.cos (ξ*t)) (by fun_prop)
    (fun t => Real.abs_cos_le_one _)
  have hsin := orbit_smul_integrable A hσ hA Y (c:=fun t => Real.sin (ξ*t)) (by fun_prop)
    (fun t => Real.abs_sin_le_one _)
  constructor
  · rw [resX,← ContinuousLinearMap.integral_comp_comm T hcos,resX]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [map_smul,orbit_comm A T hT]
  · rw [resY,← ContinuousLinearMap.integral_comp_comm T hsin,resY]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [map_smul,orbit_comm A T hT]

end
end SlabHeat3D
