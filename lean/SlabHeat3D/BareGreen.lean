import SlabHeat3D.TorusHartreeResolvent
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)

include hν hg in
theorem bare_green_positive (i j : I) : 0≤K⁻¹ i j :=
  physical_green_nonnegative hν hg le_rfl (fun _ => le_rfl) i j

include hν hg in
theorem bare_green_swap (i j : I) : K⁻¹ j i=K⁻¹ i j :=
  real_green_symmetric (physical_hartree_posDef hν hg le_rfl (fun _ => le_rfl)) i j

include hν hg in
theorem bare_green_mass (i : I) : (∑ j,K⁻¹ i j)=1/ν^2 := by
  have hp := physical_hartree_posDef (n:=n) (M:=M) hν hg (le_refl (0:ℝ))
    (v:=0) (fun _ => le_rfl)
  have h := hartree_bilinear ν g 0 0 (fun _ => 1) (K⁻¹.col i)
  rw [green_column_solve hp,dotProduct_single] at h
  have hz : slabIncidence *ᵥ (fun _ : I => (1:ℝ))=0 := by
    funext e
    rw [slab_incidence_apply]
    simp
  rw [hz,zero_dotProduct] at h
  simp only [mul_one,mul_zero,zero_mul,add_zero,Matrix.col] at h
  rw [eq_div_iff (by positivity : ν^2≠0),mul_comm,Finset.mul_sum, h]
  exact Finset.sum_congr rfl fun j _ => congrArg (ν^2 * ·) (bare_green_swap hν hg j i)

include hν hg in
theorem bare_green_comparison (v : Conf) (a : ℝ) (i : I)
    (h : ∀ j,(K *ᵥ v) j≤a*(Pi.single i (1:ℝ) : Conf) j) (j : I) :
    v j≤a*K⁻¹ i j := by
  have hp := physical_hartree_posDef (n:=n) (M:=M) hν hg (le_refl (0:ℝ))
    (v:=0) (fun _ => le_rfl)
  have hi : K⁻¹ *ᵥ (K *ᵥ v)=v := by
    rw [mulVec_mulVec,nonsing_inv_mul K ((K).isUnit_iff_isUnit_det.mp hp.isUnit),one_mulVec]
  calc
    _=(K⁻¹ *ᵥ (K *ᵥ v)) j := congrFun hi.symm j
    _≤K⁻¹ j ⬝ᵥ (a • (Pi.single i (1:ℝ) : Conf)) :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (bare_green_positive hν hg j b)
    _=_ := by rw [dotProduct_smul,dotProduct_single,mul_one,smul_eq_mul,bare_green_swap hν hg i j]


end
end SlabHeat3D
