import SlabHeat3D.ShortOperator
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
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
theorem short_distance_symm (A D : Mat) : hsDistance A D=hsDistance D A := by
  simp only [hsDistance,normalizedHSSq,cMass,norm_sub_rev (D _ _) (A _ _)]

theorem short_sandwich (P A D Q : RM) {a b : ℝ} (p : 0≤a) (r : 0≤b)
    (h : PairBound (complexStiffness P) a) (k : PairBound (complexStiffness Q) b) :
    hsDistance (complexStiffness (P*(A*Q))) (complexStiffness (P*(D*Q)))≤
      a*(b*hsDistance (complexStiffness A) (complexStiffness D)) := by
  simp only [short_complex_mul]
  exact (hs_distance_left _ _ _ p (matrix_pair_action p h)).trans (mul_le_mul_of_nonneg_left
    (hs_distance_right _ _ _ r (matrix_pair_action r (pair_transpose k))) p)

/-- R5 §3, the inverse identity in the two native coordinate blocks.
The identity on momenta cancels in the middle difference. -/
theorem short_inverse_distance (H D : Root) {a b : ℝ} (p : 0≤a)
    (h : ShortBounds H a b) (k : ShortBounds D a b) :
    hsDistance (complexStiffness (shortChart D⁻¹)) (complexStiffness (shortChart H⁻¹))≤
      a*(a*hsDistance (complexStiffness (shortChart H)) (complexStiffness (shortChart D))) := by
  have e := short_sandwich (shortChart D⁻¹) (shortChart H) (shortChart D) (shortChart H⁻¹)
    p p (short_initial_bound D p k) (short_initial_bound H p h)
  rw [(short_chart_inverse H h.positive).1,Matrix.mul_one,
    ←Matrix.mul_assoc,(short_chart_inverse D k.positive).2,Matrix.one_mul] at e
  exact e

end
end SlabHeat3D
