import SlabHeat3D.PhysicalForcingLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

open Matrix
variable {ι : Type*} [Fintype ι] {A K : Matrix ι ι ℝ} {w : ℝ}

private theorem positive_shift_real (ha : A.PosSemidef) (hw : 0≤w) (x : ι → ℝ) :
    w^2*legMass x≤legMass (A *ᵥ x+w • x) := by
  have h : 0≤∑ i,x i*(A *ᵥ x) i := by
    simpa [dotProduct] using ha.dotProduct_mulVec_nonneg x
  have e : legMass (A *ᵥ x+w • x)=legMass (A *ᵥ x)+
      2*w*(∑ i,x i*(A *ᵥ x) i)+w^2*legMass x := by
    simp only [legMass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  exact le_add_of_nonneg_left (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

private theorem positive_shift_complex (ha : A.PosSemidef) (hw : 0≤w) (x : ι → ℂ) :
    w*cLength x≤cLength (complexStiffness A *ᵥ x+(w:ℂ) • x) := by
  apply le_of_sq_le_sq _ (coeff_nonneg _)
  rw [mul_pow,c_length_sq,c_length_sq,c_mass_parts,c_mass_parts,mul_add]
  have h := add_le_add (positive_shift_real ha hw (fun i => (x i).re))
    (positive_shift_real ha hw (fun i => (x i).im))
  simpa only [complexStiffness,mulVec,dotProduct,Matrix.map_apply,Complex.ofRealHom_eq_coe,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.add_im,Complex.re_sum,
    Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero] using h

/-- Spectral comparison after R6 (47). Factor K-w² through the positive
square root. Pinning keeps w bounded away from zero on the physical slabs. -/
theorem packet_square_root_bound (ha : A.PosSemidef) (hs : A*A=K)
    (hw : 0<w) (x : ι → ℂ) :
    w*cLength (complexStiffness A *ᵥ x-(w:ℂ) • x)≤
      cLength (complexStiffness K *ᵥ x-(w:ℂ)^2 • x) := by
  have e : complexStiffness A*complexStiffness A=complexStiffness K := by
    rw [←hs,complexStiffness,complexStiffness,Matrix.map_mul]
  apply (positive_shift_complex ha hw.le (complexStiffness A *ᵥ x-(w:ℂ) • x)).trans_eq
  rw [mulVec_sub,mulVec_smul,mulVec_mulVec,e,smul_sub,smul_smul,←sq]
  congr 1
  abel

end
end SlabHeat3D
