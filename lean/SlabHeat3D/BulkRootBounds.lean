import SlabHeat3D.NormalCharacteristicRoot
namespace SlabHeat3D
open Complex
noncomputable section

def bulkRelation (d : ℝ) (z ρ : ℂ) : Prop := ρ+ρ⁻¹=2+(d:ℂ)+z^2

theorem bulk_polynomial {d : ℝ} {z ρ : ℂ} (hρ : ρ≠0) (h : bulkRelation d z ρ) :
    ρ^2-(2+(d:ℂ)+z^2)*ρ+1=0 := by
  unfold bulkRelation at h
  have e := congrArg (·*ρ) h
  simp only [add_mul,inv_mul_cancel₀ hρ] at e
  linear_combination e

theorem bulk_frequency_bound {d : ℝ} (hd : 0≤d) {z ρ : ℂ} (hρ : ρ≠0) (hr : ‖ρ‖≤1) (h : bulkRelation d z ρ) :
    ‖z‖^2*‖ρ‖≤4+d := by
  have e : z^2*ρ=(1-ρ)^2-(d:ℂ)*ρ := by linear_combination -(bulk_polynomial hρ h)
  have b : ‖1-ρ‖≤2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  calc
    _ = ‖z^2*ρ‖ := by rw [norm_mul,norm_pow]
    _ ≤ ‖1-ρ‖^2+d*‖ρ‖ := by rw [e]; apply (norm_sub_le _ _).trans_eq; rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    _ ≤ _ := by nlinarith only [sq_le_sq' (by linarith only [norm_nonneg (1-ρ)] : -2≤‖1-ρ‖) b,mul_le_mul_of_nonneg_left hr hd]

theorem bulk_boundary_factor_bound {d D : ℝ} (hd : 0≤d) (hD : d≤D) {z ρ : ℂ}
    (hρ : ρ≠0) (hr : ‖ρ‖≤1) (h : bulkRelation d z ρ) : ‖(1-z)*ρ‖≤1+Real.sqrt (4+D) := by
  have b := bulk_frequency_bound hd hρ hr h
  have zz : ‖z*ρ‖≤Real.sqrt (4+D) := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_mul,mul_pow]
    calc
      _ ≤ ‖z‖^2*‖ρ‖ := mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_right hr (norm_nonneg ρ)] : ‖ρ‖^2≤‖ρ‖) (sq_nonneg _)
      _ ≤ _ := b.trans (by linarith)
  rw [sub_mul,one_mul]; exact (norm_sub_le _ _).trans (add_le_add hr zz)

theorem free_denominator_factorization {d : ℝ} {z ρ : ℂ} (hρ : ρ≠0) (h : bulkRelation d z ρ) :
    z^3+(d:ℂ)*z-d=(1-(1-z)*ρ)*(1+(1-z)*ρ-(1-z)*(2+(d:ℂ)+z^2)) := by
  linear_combination (1-z)^2*(bulk_polynomial hρ h)

/-- The edge factor is small at infinity, uniformly over the bulk mass interval. -/
theorem free_edge_large_frequency {d D : ℝ} (hd : 0≤d) (hD : d≤D) {z ρ : ℂ}
    (hρ : ρ≠0) (hr : ‖ρ‖≤1) (h : bulkRelation d z ρ) (large : 4*(4+D)≤‖z‖) :
    1/2≤‖1-(1-z)*ρ‖ := by
  have zb : 1≤‖z‖ := by linarith
  have pos : 0<‖z‖ := by linarith
  have b := bulk_frequency_bound hd hρ hr h
  have br : ‖ρ‖≤‖z‖*‖ρ‖ := by simpa using mul_le_mul_of_nonneg_right zb (norm_nonneg ρ)
  have small : ‖(1-z)*ρ‖≤1/2 := by
    rw [norm_mul]; apply (mul_le_mul_of_nonneg_right (norm_sub_le 1 z) (norm_nonneg ρ)).trans
    rw [norm_one]
    apply le_of_mul_le_mul_left (a:=‖z‖) _ pos
    nlinarith only [b,large,hD,mul_le_mul_of_nonneg_left br pos.le]
  have e := norm_sub_norm_le (1:ℂ) ((1-z)*ρ)
  rw [norm_one] at e; linarith

end
end SlabHeat3D
