import SlabHeat3D.PairSlice
import SlabHeat3D.FourEntryMean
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
variable {G : ℝ}

/-- The transpose on the right is bilinear, including when the original
record frequency is nonzero. Each summand changes just one matrix. -/
theorem bracket_distance (p : 0≤G) (A C B A' C' B' : Mat)
    (a' : PairBound A' G) (c : PairBound C G) (b : PairBound B G) (c' : PairBound C' G) :
    hsDistance (A*C*Bᵀ) (A'*C'*B'ᵀ)≤
      G^2*(hsDistance A A'+hsDistance C C'+hsDistance B B') := by
  have bt := matrix_pair_action (A:=B) p b
  have u : hsDistance (A*C*Bᵀ) (A'*C*Bᵀ)≤G*(G*hsDistance A A') := by
    apply (hs_distance_right _ _ _ p (by rw [transpose_transpose]; exact bt)).trans
    exact mul_le_mul_of_nonneg_left
      (hs_distance_right C A A' p (matrix_pair_action (A:=Cᵀ) p (pair_transpose c))) p
  have v : hsDistance (A'*C*Bᵀ) (A'*C'*Bᵀ)≤G*(G*hsDistance C C') := by
    apply (hs_distance_right _ _ _ p (by rw [transpose_transpose]; exact bt)).trans
    exact mul_le_mul_of_nonneg_left (hs_distance_left _ _ _ p (matrix_pair_action p a')) p
  have w : hsDistance (A'*C'*Bᵀ) (A'*C'*B'ᵀ)≤G^2*hsDistance B B' := by
    rw [sq,←hs_distance_transpose B B']
    exact hs_distance_left _ _ _ (mul_nonneg p p)
      (matrix_pair_action (mul_nonneg p p) (matrix_pair_mul p p a' c'))
  refine (hs_distance_triangle _ (A'*C'*Bᵀ) _).trans ?_
  exact (add_le_add ((hs_distance_triangle _ (A'*C*Bᵀ) _).trans (add_le_add u v)) w).trans_eq
    (by ring)

theorem bracket_slice_comparison (p : 0≤G) (A C B A' C' B' : Mat)
    (a : PairBound A G) (c : PairBound C G) (b : PairBound B G)
    (a' : PairBound A' G) (c' : PairBound C' G) (b' : PairBound B' G)
    {d : ℝ} (da : hsDistance A A'≤d) (db : hsDistance B B'≤d) (s t : Bool) :
    SliceComparison (G^3) (G^2*(d+hsDistance C C'+d))
      (pairSlice (A*C*Bᵀ) s t) (pairSlice (A'*C'*B'ᵀ) s t) := by
  have h (D E F : Mat) (u : PairBound D G) (v : PairBound E G) (w : PairBound F G) :
      PairBound (D*E*Fᵀ) (G^3) := by
    rw [pow_succ,sq]
    exact matrix_pair_mul (mul_nonneg p p) p (matrix_pair_mul p p u v) (pair_transpose w)
  have x := h A C B a c b
  have y := h A' C' B' a' c' b'
  refine ⟨fun _ => x.entry _ _,fun _ => y.entry _ _,
    pair_slice_length (pow_nonneg p _) x s t,pair_slice_length (pow_nonneg p _) y s t,?_⟩
  exact (pair_slice_difference _ _ s t).trans (mul_le_mul_of_nonneg_left
    ((bracket_distance p A C B A' C' B' a' c b c').trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add da le_rfl) db) (sq_nonneg _))) (Real.sqrt_nonneg _))

end
end SlabHeat3D
