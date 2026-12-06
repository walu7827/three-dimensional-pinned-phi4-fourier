import SlabHeat3D.FaceThirdDerivative
import SlabHeat3D.FaceRampBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

private theorem knot_variation {δ L a A : ℝ} (hd : 0<δ) (hl : δ≤L)
    (ha : 0≤a) (hu : a≤A) (η : ℝ) :
    ‖portPhase (-η) L*faceKnot a L-portPhase (-η) δ*faceKnot a δ-
      faceOsc η δ L (fun h => -(a:ℂ)*faceKnot a h)‖≤
      A^2+A^2+A*A^2 * |L-δ| := by
  refine (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans ?_) ?_)
  · simp only [norm_mul,port_phase_unit,one_mul]
    exact add_le_add (face_knot_bound ha hu (hd.le.trans hl)) (face_knot_bound ha hu hd.le)
  · apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro h hh
    rw [uIoc_of_le hl] at hh
    simp only [norm_mul,port_phase_unit,one_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    exact mul_le_mul hu (face_knot_bound ha hu (hd.le.trans hh.1.le)) (norm_nonneg _) (ha.trans hu)

/-- Uniform total variation bound tested against the Fourier phase.
Only the fixed window and a bound on zn enter the constant. -/
theorem face_third_bound {δ L : ℝ} (hd : 0<δ) (hl : δ≤L) {A : ℝ} (hp : 0≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ (n : ℕ) (z : ℝ),0≤z*n → z*n≤A → ∀ η : ℝ,
      |η| ^ 3*‖∫ x,portPhase (-η) x*faceExtension n z δ L x‖≤C := by
  obtain ⟨D,p,b⟩ := face_smooth_bound hd hl A 3
  refine ⟨A^2+A^2+A*A^2 * |L-δ|+D,by positivity,?_⟩
  intro n z ha hu η
  have e := congrArg norm (face_third_identity n z η hd hl)
  rw [norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_neg] at e
  rw [e]
  exact (norm_sub_le ..).trans (add_le_add (knot_variation hd hl ha hu η) (b _ ha hu η))

theorem face_transform_decay {δ L : ℝ} (hd : 0<δ) (hl : δ≤L) {A : ℝ} (hp : 0≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ (n : ℕ) (z : ℝ),0≤z*n → z*n≤A → ∀ η : ℝ,
      ‖∫ x,portPhase (-η) x*faceExtension n z δ L x‖≤C/(1+|η|)^3 := by
  obtain ⟨D,p,b⟩ := face_smooth_bound hd hl A 0
  obtain ⟨E,q,c⟩ := face_third_bound hd hl hp
  refine ⟨8*(D+E),by positivity,?_⟩
  intro n z ha hu η
  rw [le_div_iff₀ (by positivity),mul_comm]
  have l : (1+|η|)^3≤8*(1+|η|^3) := by
    rcases le_total |η| 1 with u|u
    · have r : (1+|η|)^3≤(2:ℝ)^3 := by gcongr; linarith
      nlinarith [pow_nonneg (abs_nonneg η) 3]
    · have r : (1+|η|)^3≤(2 * |η|)^3 := by gcongr; linarith
      linarith
  have d : ‖∫ x,portPhase (-η) x*faceExtension n z δ L x‖≤D := by
    rw [face_clock_transform n z η hd hl]
    simpa only [iteratedDeriv_zero] using b _ ha hu η
  exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans (by
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add d (c n z ha hu η)) (by norm_num))

end
end SlabHeat3D
