import SlabHeat3D.FaceRamp
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

/-- Angular Fourier integral, before division by 2π. -/
def faceOsc (η a b : ℝ) (f : ℝ → ℂ) := ∫ x in a..b,portPhase (-η) x*f x

theorem face_osc_parts (η a b : ℝ) {f d : ℝ → ℂ}
    (df : ∀ x,HasDerivAt f (d x) x) (cd : Continuous d) :
    (((-η:ℝ):ℂ)*Complex.I)*faceOsc η a b f=
      portPhase (-η) b*f b-portPhase (-η) a*f a-faceOsc η a b d := by
  let k := ((-η:ℝ):ℂ)*Complex.I
  have q := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=a) (b:=b)
    (fun x _ => port_phase_deriv (-η) x) (fun x _ => df x)
    (((phase_cont (-η)).mul continuous_const).intervalIntegrable ..) (cd.intervalIntegrable ..)
  have e : (∫ x in a..b,portPhase (-η) x*k*f x)=k*faceOsc η a b f := by
    rw [faceOsc,←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  change k*faceOsc η a b f=_-faceOsc η a b d
  rw [←e,faceOsc,q]
  ring

theorem face_ramp_osc_cont (j : ℕ) (η : ℝ) :
    Continuous (fun h => faceOsc η (-3) h (iteratedDeriv j (faceRamp h))) := by
  unfold faceOsc
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun h x => portPhase (-η) x*iteratedDeriv j (faceRamp h) x) _ continuous_id
  exact ((phase_cont _).comp continuous_snd).mul (face_ramp_joint j)

/-- The distributional third derivative of the truncated ramp has
the smooth cutoff term and the derivative of a unit mass at h. -/
theorem face_ramp_parts (η : ℝ) {h : ℝ} (hh : 0≤h) :
    (((-η:ℝ):ℂ)*Complex.I)^3*faceOsc η (-3) h (faceRamp h)=
      (((-η:ℝ):ℂ)*Complex.I)*portPhase (-η) h-
        faceOsc η (-3) h (iteratedDeriv 3 (faceRamp h)) := by
  have q (j : ℕ) := face_osc_parts η (-3) h
    (f:=iteratedDeriv j (faceRamp h)) (d:=iteratedDeriv (j+1) (faceRamp h))
    (fun x => by
      rw [iteratedDeriv_succ]
      exact ((face_ramp_smooth h (j+1)).differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j) x).hasDerivAt)
    ((face_ramp_smooth h (j+1)).continuous_iteratedDeriv _ le_rfl)
  obtain ⟨a,b,c,d,e,g⟩ := face_ramp_endpoints hh
  have u := q 0
  have v := q 1
  have w := q 2
  norm_num [iteratedDeriv_succ,a,b,c,d,e,g] at u v w ⊢
  linear_combination - (-(η:ℂ)*Complex.I)^2*u - (-(η:ℂ)*Complex.I)*v - w

end
end SlabHeat3D
