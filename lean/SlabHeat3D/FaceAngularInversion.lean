import SlabHeat3D.FaceAngularDensity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

/-- The truncated extension has an integrable transform by the third
derivative estimate. Invert in cycle frequency and restore radians. -/
theorem face_angular_inversion (n : ℕ) {z δ L : ℝ} (hz : 0≤z) (hd : 0<δ) (hl : δ≤L)
    (x : ℝ) (hx : 0≤x) :
    (∫ η,faceAngularDensity n z δ L η*portPhase η x)=faceRecordClock n z δ L x := by
  have p : 0<2*π := by positivity
  let f := faceExtension n z δ L
  have i : Integrable (𝓕 f) := by
    apply (integrable_comp_mul_left_iff _ (inv_ne_zero p.ne')).mp
    have q := (face_angular_integrable n hz hd hl).smul (2*π)
    simpa only [Pi.smul_def,faceAngularDensity,smul_inv_smul₀ p.ne'] using q
  have h := (face_extension_integrable n z hl).fourierInv_fourier_eq i
    ((face_extension_cont n z δ L).continuousAt (x:=x))
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,
    face_extension_agrees n z δ L hx] at h
  let g := fun w : ℝ => (𝓕 f) w*portPhase (2*π*w) x
  have e : (∫ w,g w)=faceRecordClock n z δ L x := by
    refine (integral_congr_ae ?_).trans h
    filter_upwards with w
    simp only [g,portPhase,smul_eq_mul,show -2*π*w* -x=2*π*w*x by ring]
    exact mul_comm _ _
  calc
    _ = (2*π)⁻¹ • (∫ η,g ((2*π)⁻¹*η)) := by
      rw [←integral_smul]
      apply integral_congr_ae
      filter_upwards with η
      rw [faceAngularDensity,smul_mul_assoc]
      simp only [g,f,←mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
    _ = _ := by
      rw [Measure.integral_comp_mul_left g,inv_inv,abs_of_pos p,inv_smul_smul₀ p.ne',e]

/-- R11 (88) along the original size scale. The constant is chosen
before n and η, and the density does not depend on the transverse size. -/
theorem face_density_sequence {α δ L ℓ : ℝ} (ha : 0<α) (hd : 0<δ) (hl : δ≤L)
    (ε : ℕ → ℝ) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,
      let z := α*ε n^2
      let b := faceAngularDensity n z δ L
      Integrable b ∧ (∀ x,0≤x → (∫ η,b η*portPhase η x)=faceRecordClock n z δ L x) ∧
        ∀ η,‖b η‖≤C/(1+|η|)^3 := by
  obtain ⟨A,u⟩ := (scale.const_mul α).bddAbove_range
  obtain ⟨D,p,v⟩ := face_angular_decay hd hl (abs_nonneg A)
  refine ⟨D,p,?_⟩
  intro n z b
  have hz : 0≤z := mul_nonneg ha.le (sq_nonneg _)
  refine ⟨face_angular_integrable n hz hd hl,face_angular_inversion n hz hd hl,
    v n z (mul_nonneg hz (Nat.cast_nonneg _)) ?_⟩
  rw [show z*n=α*((n:ℝ)*ε n^2) by unfold z; ring]
  exact (u (mem_range_self n)).trans (le_abs_self _)

end
end SlabHeat3D
