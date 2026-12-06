import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- The auxiliary envelope chosen in R6 §2 and used for the frame in
§3 exists independently of the board. Normalize on the Fourier side. -/
theorem frame_envelope_exists :
    ∃ g : 𝓢(ℝ,ℂ),HasCompactSupport (fun t => (𝓕 g) t) ∧ (∫ t,‖g t‖^2)=1 := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let a := ∫ t : ℝ,‖(b t:ℂ)‖^2
  have c : ContDiff ℝ ∞ (fun t => (b t:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have k : HasCompactSupport (fun t => (b t:ℂ)) :=
    b.hasCompactSupport.comp_left (g:=Complex.ofReal) Complex.ofReal_zero
  have h : 0<a := by
    apply (c.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x:=0) (k.comp_left (g:=fun z => ‖z‖^2) (by simp)) (fun _ => sq_nonneg _)
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    simp
  let r : ℂ := (Real.sqrt a:ℂ)⁻¹
  have m : HasCompactSupport (fun t => r*(b t:ℂ)) :=
    k.comp_left (g:=fun z => r*z) (mul_zero _)
  let f := m.toSchwartzMap (contDiff_const.mul c)
  refine ⟨𝓕⁻ f,?_,?_⟩
  · rw [FourierTransform.fourier_fourierInv_eq]
    exact m
  rw [←SchwartzMap.integral_norm_sq_fourier,FourierTransform.fourier_fourierInv_eq]
  change (∫ t : ℝ,‖r*(b t:ℂ)‖^2)=1
  simp_rw [norm_mul,mul_pow]
  rw [integral_const_mul]
  change ‖(Real.sqrt a:ℂ)⁻¹‖^2*a=1
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

end
end SlabHeat3D
