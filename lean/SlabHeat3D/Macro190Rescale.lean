import SlabHeat3D.Right154Middle
import SlabHeat3D.TimeDensityBounds
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable (hl : 0<ℓ) {α δ : ℝ}

/-- Rescale the complex integral before taking its norm. -/
theorem integral190_scale (hb : 0≤B) {n : ℕ} (hn : 0<n) (j : ℝ → ℂ) :
    (∫ x in Icc (0:ℝ) B,(n:ℂ)*j ((n:ℝ)*x))=∫ t in Icc 0 (B*n),j t := by
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_comp_mul_left j (by positivity : (n:ℝ)≠0),
    mul_zero,mul_comm (n:ℝ) B,intervalIntegral.integral_of_le (by positivity : 0≤B*n),
    integral_Icc_eq_integral_Ioc,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hn)),one_mul]

/-- The signed error in replacing the microscopic integral by the
long part of (188) is at most the short-interval L¹ error. -/
theorem integral190_error (hb : 0<B) {n : ℕ} (hn : 0<n) (le : densityCut n≤B*n)
    {C e : ℝ} (cp : 0≤C) {j : ℝ → ℂ} (h : TimeDensityBounds B n C e j) :
    ‖(∫ t in Icc 0 (B*n),j t)-(∫ x in Icc (0:ℝ) B,macroLong n j x)‖≤e := by
  obtain ⟨_,m,_,_,r,_⟩ := time_bounds_rescale hb hn le cp h
  have c := h.cont
  have i : IntegrableOn (fun x : ℝ => (n:ℂ)*j ((n:ℝ)*x)) (Icc 0 B) :=
    (show Continuous (fun x : ℝ => (n:ℂ)*j ((n:ℝ)*x)) by fun_prop).integrableOn_Icc
  rw [←integral190_scale hb.le hn,←integral_sub i (m.integrable (by norm_num))]
  exact (norm_integral_le_integral_norm _).trans r

end
end SlabHeat3D.EulerSum
