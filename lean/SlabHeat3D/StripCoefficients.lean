import SlabHeat3D.AngularPathReading
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

structure StripData (r K : ℝ) (f : ℂ → ℂ) : Prop where
  periodic : Function.Periodic f (2*π)
  diff : ∀ z : ℂ, |z.im|≤r → DifferentiableAt ℂ f z
  bound : ∀ z : ℂ, |z.im|≤r → ‖f z‖≤K

def modeCoeff (f : ℂ → ℂ) (n : ℤ) :=
  ((2:ℂ)*π)⁻¹ * ∫ x : ℝ in 0..2*π, Complex.exp (-(n:ℂ)*x*I)*f x

theorem periodic_integral_shift {r y : ℝ} (hy : |y|≤r) {g : ℂ → ℂ}
    (per : Function.Periodic g (2*π)) (diff : ∀ z : ℂ, |z.im|≤r → DifferentiableAt ℂ g z) :
    (∫ x : ℝ in 0..2*π,g x)=∫ x : ℝ in 0..2*π,g (x+y*I) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0 ⟨2*π,y⟩ (by
    intro z hz
    apply (diff z _).differentiableWithinAt
    have e : z.im∈Set.uIcc 0 y := hz.2
    rw [Set.mem_uIcc] at e
    rw [abs_le] at hy ⊢
    rcases e with e|e <;> constructor <;> linarith)
  have edge (t : ℝ) : g (((2*π:ℝ):ℂ)+t*I)=g (t*I) := by
    push_cast; rw [add_comm,per]
  simp only [Complex.zero_re,Complex.zero_im,Complex.ofReal_zero,zero_mul,add_zero,zero_add,edge] at h
  exact sub_eq_zero.mp (by linear_combination h)

theorem mode_coefficient_decay {r K : ℝ} (rp : 0<r) {f : ℂ → ℂ}
    (hf : StripData r K f) (n : ℤ) :
    ‖modeCoeff f n‖≤K*Real.exp (-r*|(n:ℝ)|) := by
  let y := if 0≤(n:ℝ) then -r else r
  have hy : |y|≤r := by unfold y; split <;> simp [abs_of_pos rp]
  have ny : (n:ℝ)*y= -r*|(n:ℝ)| := by
    unfold y; split
    next h => rw [abs_of_nonneg h]; ring
    next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
  let g := fun z : ℂ => Complex.exp (-(n:ℂ)*z*I)*f z
  have per : Function.Periodic g (2*π) := by
    intro z
    have e : Complex.exp (-(n:ℂ)*(2*π)*I)=1 := by
      rw [show -(n:ℂ)*(2*π)*I=(((-n:ℤ):ℂ))*(2*π*I) by push_cast; ring,
        Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
    unfold g
    rw [hf.periodic,mul_add,add_mul,Complex.exp_add,e,mul_one]
  have diff (z : ℂ) (hz : |z.im|≤r) : DifferentiableAt ℂ g z :=
    DifferentiableAt.mul (by fun_prop) (hf.diff z hz)
  have b (x : ℝ) : ‖g (x+y*I)‖≤K*Real.exp (-r*|(n:ℝ)|) := by
    unfold g
    rw [norm_mul,Complex.norm_exp]
    have re : (-(n:ℂ)*(x+y*I)*I).re=(n:ℝ)*y := by simp
    rw [re,ny,mul_comm]
    exact mul_le_mul_of_nonneg_right (hf.bound _ (by simpa using hy)) (Real.exp_pos _).le
  unfold modeCoeff
  rw [periodic_integral_shift hy per diff,norm_mul,norm_inv,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=2*π) (fun x _ => b x)) (by positivity)).trans_eq
  rw [sub_zero,abs_of_pos (by positivity : 0<2*π)]
  field_simp

end
end SlabHeat3D
