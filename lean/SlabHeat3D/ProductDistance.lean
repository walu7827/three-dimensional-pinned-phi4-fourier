import SlabHeat3D.PacketApproximation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ

theorem hs_distance_transpose (A B : Mat) :
    hsDistance Aᵀ Bᵀ=hsDistance A B := by
  unfold hsDistance normalizedHSSq cMass
  rw [sum_comm]
  rfl

/-- R5 §3. Put the difference in normalized HS and the undifferenced
factor in the Euclidean operator norm. -/
theorem hs_distance_left (D A B : Mat) {C : ℝ} (cp : 0≤C)
    (h : ∀ v,cLength (D *ᵥ v)≤C*cLength v) :
    hsDistance (D*A) (D*B)≤C*hsDistance A B := by
  have e (j : J) :
      (∑ i,‖(D*A) i j-(D*B) i j‖^2)≤C^2*(∑ i,‖A i j-B i j‖^2) := by
    have b := pow_le_pow_left₀ (coeff_nonneg _) (h (fun i => A i j-B i j)) 2
    rw [mul_pow,c_length_sq,c_length_sq] at b
    simpa only [cMass,mulVec,dotProduct,Matrix.mul_apply,mul_sub,sum_sub_distrib] using b
  unfold hsDistance normalizedHSSq cMass
  rw [←Real.sqrt_sq cp,←Real.sqrt_mul (sq_nonneg _),←mul_div_assoc]
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ slab_volume_pos.le
  rw [sum_comm]
  conv_rhs => enter [2]; rw [sum_comm]
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ => e j

theorem hs_distance_right (D A B : Mat) {C : ℝ} (cp : 0≤C)
    (h : ∀ v,cLength (Dᵀ *ᵥ v)≤C*cLength v) :
    hsDistance (A*D) (B*D)≤C*hsDistance A B := by
  have e := hs_distance_left Dᵀ Aᵀ Bᵀ cp h
  rwa [←transpose_mul,←transpose_mul,hs_distance_transpose,hs_distance_transpose] at e

end
end SlabHeat3D
