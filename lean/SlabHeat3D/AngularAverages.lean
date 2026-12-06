import SlabHeat3D.ImageTail
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

def angleMean (a b : ℝ) (f : ℝ → ℂ) :=
  ((2:ℂ)*π)⁻¹ * ∫ t in a..b,f t

theorem angle_mean_bound {a b D : ℝ} (len : b-a=2*π) {f : ℝ → ℂ}
    (h : ∀ t,‖f t‖≤D) : ‖angleMean a b f‖≤D := by
  rw [angleMean,norm_mul,norm_inv,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=b) (fun t _ => h t)) (by positivity)).trans_eq
  rw [len,abs_of_pos (by positivity : 0<2*π)]
  field_simp

theorem angle_mean_dist {a b D : ℝ} (len : b-a=2*π) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ t,‖f t-g t‖≤D) :
    ‖angleMean a b f-angleMean a b g‖≤D := by
  unfold angleMean
  rw [←mul_sub,←intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)]
  exact angle_mean_bound len h

theorem angle_mean_sum {ι : Type*} (a b : ℝ) (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i,Continuous (f i)) :
    angleMean a b (fun t => ∑ i ∈ s,f i t)=∑ i ∈ s,angleMean a b (f i) := by
  simp only [angleMean,intervalIntegral.integral_finset_sum (fun i _ => (h i).intervalIntegrable ..),mul_sum]

theorem continuous_angle_mean {X : Type*} [TopologicalSpace X] (a b : ℝ) {f : X → ℝ → ℂ}
    (h : Continuous (Function.uncurry f)) : Continuous (fun x => angleMean a b (f x)) :=
  continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h continuous_const)

theorem continuous_mode_coeff {X : Type*} [TopologicalSpace X] (n : ℤ) {f : X → ℂ → ℂ}
    (h : Continuous (fun z : X × ℝ => f z.1 z.2)) :
    Continuous (fun x => modeCoeff (f x) n) := by
  apply continuous_angle_mean 0 (2*π) (f:=fun x t => Complex.exp (-(n:ℂ)*t*I)*f x t)
  unfold Function.uncurry
  exact Continuous.mul (by fun_prop) h

theorem mode_coeff_dist {D : ℝ} (n : ℤ) {f g : ℂ → ℂ}
    (hf : Continuous (fun t : ℝ => f t)) (hg : Continuous (fun t : ℝ => g t))
    (h : ∀ t : ℝ,‖f t-g t‖≤D) :
    ‖modeCoeff f n-modeCoeff g n‖≤D := by
  apply angle_mean_dist (a:=0) (b:=2*π) (by ring)
    (Continuous.mul (by fun_prop) hf) (Continuous.mul (by fun_prop) hg)
  intro t
  simp only [Pi.mul_apply,←mul_sub,norm_mul,Complex.norm_exp]
  simpa using h t

theorem mode_coeff_sum {ι : Type*} (n : ℤ) (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i,Continuous (fun t : ℝ => f i t)) :
    modeCoeff (fun z => ∑ i ∈ s,f i z) n=∑ i ∈ s,modeCoeff (f i) n := by
  unfold modeCoeff
  simp_rw [mul_sum]
  exact angle_mean_sum _ _ s (fun i t => Complex.exp (-(n:ℂ)*t*I)*f i t)
    (fun i => Continuous.mul (by fun_prop) (h i))

end
end SlabHeat3D
