import SlabHeat3D.FaceThirdBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

open scoped InnerProductSpace

/-- R11 (88), angular frequency with the factor 1/(2π). -/
def faceAngularDensity (n : ℕ) (z δ L η : ℝ) :=
  ((2*π)⁻¹:ℝ) • (𝓕 (faceExtension n z δ L)) ((2*π)⁻¹*η)

theorem face_angular_formula (n : ℕ) (z δ L η : ℝ) :
    faceAngularDensity n z δ L η=
      ((2*π)⁻¹:ℝ) • (∫ x,portPhase (-η) x*faceExtension n z δ L x) := by
  rw [faceAngularDensity,Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,portPhase,show -2*π*x*((2*π)⁻¹*η)= -η*x by
    field_simp]

theorem face_angular_decay {δ L : ℝ} (hd : 0<δ) (hl : δ≤L) {A : ℝ} (hp : 0≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ (n : ℕ) (z : ℝ),0≤z*n → z*n≤A → ∀ η : ℝ,
      ‖faceAngularDensity n z δ L η‖≤C/(1+|η|)^3 := by
  obtain ⟨D,p,b⟩ := face_transform_decay hd hl hp
  refine ⟨‖((2*π)⁻¹:ℝ)‖*D,mul_nonneg (norm_nonneg _) p,?_⟩
  intro n z ha hu η
  rw [face_angular_formula,norm_smul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (b n z ha hu η) (norm_nonneg _)

theorem face_angular_integrable (n : ℕ) {z δ L : ℝ} (hz : 0≤z) (hd : 0<δ) (hl : δ≤L) :
    Integrable (faceAngularDensity n z δ L) := by
  have h : 0≤z*n := by positivity
  obtain ⟨C,_,b⟩ := face_angular_decay hd hl h
  have c : Continuous (𝓕 (faceExtension n z δ L)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (face_extension_integrable n z hl)
  have d : Continuous (faceAngularDensity n z δ L) :=
    continuous_const.smul (c.comp (continuous_const.mul continuous_id))
  have i : Integrable (fun x : ℝ => (1+‖x‖)^(-((3:ℕ):ℝ))) :=
    integrable_one_add_norm (by norm_num)
  apply (i.const_mul C).mono' d.aestronglyMeasurable
  filter_upwards with x
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs,←div_eq_mul_inv]
  exact b n z h le_rfl x

end
end SlabHeat3D
