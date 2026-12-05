import SlabHeat3D.ShortComparison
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

/-- Convert the uniform multiplier error to the normalized HS error,
counting both coordinates in the numerator and sites in the denominator. -/
theorem spatial_distance (A D : Mat) {δ : ℝ} (d : 0≤δ)
    (h : ∀ v,cLength ((A-D) *ᵥ v)≤2*δ*cLength v) :
    hsDistance A D≤Real.sqrt 2*(2*δ) := by
  have card : (Fintype.card J:ℝ)=2*V := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,card_face,slabVolume,area]
    push_cast
    ring
  have m (j : J) : (∑ i,‖A i j-D i j‖^2)≤(2*δ)^2 := by
    have a := h (Pi.single j 1)
    rw [mulVec_single_one,single_length,mul_one] at a
    have b := pow_le_pow_left₀ (coeff_nonneg _) a 2
    rw [c_length_sq] at b
    exact b
  rw [hsDistance,←Real.sqrt_sq (show 0≤2*δ by positivity),
    ←Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  apply Real.sqrt_le_sqrt
  rw [normalizedHSSq,div_le_iff₀ slab_volume_pos]
  unfold cMass
  rw [sum_comm]
  refine (sum_le_sum fun j _ => m j).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,card]
  ring

theorem spatial_pair (A D : Mat) {G δ : ℝ} (p : 0≤G) (a : PairBound A G)
    (d : δ≤1) (h : ∀ v,cLength ((A-D) *ᵥ v)≤2*δ*cLength v) :
    PairBound D (G+2) := by
  apply matrix_pair_of_action
  intro v
  have e : D *ᵥ v=A *ᵥ v-(A-D) *ᵥ v := by rw [sub_mulVec,sub_sub_cancel]
  rw [e,add_mul]
  exact (coeff_sub _ _).trans (add_le_add (matrix_pair_action p a v)
    ((h v).trans (mul_le_mul_of_nonneg_right (by linarith) (coeff_nonneg _))))

/-- Replace the two bare energy factors around the same polynomial. -/
theorem spatial_sandwich (A D L : Mat) {G : ℝ} (p : 0≤G)
    (a : PairBound A G) (b : PairBound D G) (l : PairBound L 3) :
    hsDistance (A*L*A) (D*L*D)≤6*G*hsDistance A D := by
  have t := hs_distance_right A (A*L) (D*L) p (matrix_pair_action p (pair_transpose a))
  have s := hs_distance_right L A D (by norm_num : (0:ℝ)≤3)
    (matrix_pair_action (by norm_num) (pair_transpose l))
  have v := hs_distance_left (D*L) A D (by positivity : 0≤G*3)
    (matrix_pair_action (by positivity) (matrix_pair_mul p (by norm_num) b l))
  exact (hs_distance_triangle _ (D*L*A) _).trans
    ((add_le_add (t.trans (mul_le_mul_of_nonneg_left s p)) v).trans_eq (by ring))

end
end SlabHeat3D
