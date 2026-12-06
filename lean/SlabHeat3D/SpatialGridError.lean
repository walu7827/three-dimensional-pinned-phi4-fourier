import SlabHeat3D.SpatialDensity
import SlabHeat3D.PeriodicLineAction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν : ℝ} (hν : 0<ν)
local notation "B" => barePeriodic ν n M
local notation "ω" => (fun k : SlabGrid n M => bareFrequency ν (gridPoint 0 k))

theorem spatial_grid (P : SpatialPolynomial) (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (P.matrix *ᵥ v) k i=∑ j,slabSymbol P.terms (gridPoint 0 k) i j*gridPair v k j := by
  have e : P.matrix *ᵥ v=frozenSlab P.terms 0 v := by
    funext a
    rw [SpatialPolynomial.matrix,mulVec,dotProduct,slab_quantize_action,frozenSlab]
    refine sum_congr rfl fun l _ => ?_
    rw [mode_matrix_action,P.fixed]
    unfold readMode
    split <;> simp
  rw [e,grid_frozen_slab]

private theorem two_rows {δ : ℝ} (f : Bool → Bool → ℂ)
    (h : ∀ i j,‖f i j‖≤δ) (v : Bool → ℂ) :
    cMass (fun i => ∑ j,f i j*v j)≤(2*δ)^2*cMass v := by
  have e (i : Bool) : ‖∑ j,f i j*v j‖^2≤
      (δ*(‖v true‖+‖v false‖))^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    rw [Fintype.sum_bool,norm_mul,norm_mul,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (h i _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (h i _) (norm_nonneg _))
  simp only [Fintype.sum_bool] at e
  simp only [cMass,Fintype.sum_bool]
  refine (add_le_add (e true) (e false)).trans ?_
  nlinarith only [mul_nonneg (sq_nonneg δ) (sq_nonneg (‖v true‖-‖v false‖))]

theorem spatial_grid_error (A : Mat) (f : PacketPoint → Bool → Bool → ℂ)
    (a : ∀ v k i,gridPair (A *ᵥ v) k i=∑ j,f (gridPoint 0 k) i j*gridPair v k j)
    (P : SpatialPolynomial) {δ : ℝ} (d : 0≤δ)
    (b : ∀ x i j,‖f x i j-slabSymbol P.terms x i j‖≤δ) (v : J → ℂ) :
    cLength ((A-P.matrix) *ᵥ v)≤2*δ*cLength v := by
  apply coeff_of_square (by positivity)
  change cMass _≤_
  apply le_of_mul_le_mul_left _ (slab_volume_pos (n:=n) (M:=M))
  rw [←grid_pair_energy,mul_left_comm V,←grid_pair_energy,mul_sum]
  refine sum_le_sum fun k _ => ?_
  have e (i : Bool) : gridPair ((A-P.matrix) *ᵥ v) k i=
      ∑ j,(f (gridPoint 0 k) i j-slabSymbol P.terms (gridPoint 0 k) i j)*gridPair v k j := by
    simp only [sub_mul,sum_sub_distrib,←a,←spatial_grid]
    simp only [sub_mulVec,gridPair,gridTransform,sum_sub_distrib,
      Pi.sub_apply,mul_sub]
  rw [funext e]
  exact two_rows _ (b _) _

end
end SlabHeat3D
