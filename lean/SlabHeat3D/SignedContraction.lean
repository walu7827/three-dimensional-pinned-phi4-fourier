import SlabHeat3D.BracketDistance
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
/-- R5 (39)–(40). Read position directly or momentum after F.
The right momentum rows carry the time reversal. -/
def recordBracket (C F : Mat) (s t : Bool) :=
  pairSlice ((if s then F else 1)*C*(if t then reverseColumns F else 1)ᵀ) s t

theorem record_bracket_entry (C F : Mat) (s t : Bool) (ij : I × I) :
    recordBracket C F s t ij =
      ∑ b,∑ a,(if s then F else 1) (energyIndex s ij.1) a*C a b*
        (if t then reverseColumns F else 1) (energyIndex t ij.2) b := by
  simp only [recordBracket,pairSlice,Matrix.mul_apply,transpose_apply,Finset.sum_mul]

def signedContraction (C F : Mat) : ℂ :=
  let R := recordBracket C F
  let Q := R false false
  6*fourMean Q Q Q (R true true)+18*fourMean Q Q (R false true) (R true false)

theorem signed_contraction_formula (C F : Mat) :
    let R := recordBracket C F
    let Q := R false false
    signedContraction C F =
      (∑ z, (6*Q z^3*R true true z+18*Q z^2*R false true z*R true false z))/
        (slabVolume n M:ℂ) := by
  dsimp only [signedContraction,fourMean]
  rw [←mul_div_assoc,←mul_div_assoc,←add_div,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro z _
  ring

theorem hs_same (A : Mat) : hsDistance A A=0 := by
  simp [hsDistance,normalizedHSSq,cMass]

private theorem record_comparison {G : ℝ} (g : 1≤G) (C F D H : Mat)
    (c : PairBound C G) (f : PairBound F G) (d : PairBound D G) (h : PairBound H G)
    (s t : Bool) :
    SliceComparison (G^3) (G^2*(hsDistance F H+hsDistance C D+hsDistance F H))
      (recordBracket C F s t) (recordBracket D H s t) := by
  have p := zero_le_one.trans g
  have i : PairBound (1 : Mat) G := by
    apply matrix_pair_of_action
    intro z
    rw [one_mulVec]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) g
  have e : hsDistance (1 : Mat) (1 : Mat)≤hsDistance F H := by
    rw [hs_same (1 : Mat)]
    exact Real.sqrt_nonneg _
  refine bracket_slice_comparison p (if s then F else 1) C (if t then reverseColumns F else 1)
    (if s then H else 1) D (if t then reverseColumns H else 1) ?_ c ?_ ?_ d ?_ ?_ ?_ s t
  · split <;> assumption
  · split
    · exact reverse_columns_pair f
    · exact i
  · split <;> assumption
  · split
    · exact reverse_columns_pair h
    · exact i
  · split
    · exact le_rfl
    · exact e
  · split
    · exact le_of_eq (reverse_columns_distance F H)
    · exact e

private theorem combine_two {a b c d : ℂ} {x : ℝ} (h : ‖a-b‖≤x) (k : ‖c-d‖≤x) :
    ‖(6*a+18*c)-(6*b+18*d)‖≤6*x+18*x := by
  rw [show (6*a+18*c)-(6*b+18*d)=6*(a-b)+18*(c-d) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  norm_num
  gcongr

/-- R5 §3 applied to both summands of (40). The same record occurs
on two sides. The covariance can change separately. -/
theorem signed_contraction_distance {G : ℝ} (g : 1≤G) (C F D H : Mat)
    (c : PairBound C G) (f : PairBound F G) (d : PairBound D G) (h : PairBound H G) :
    ‖signedContraction C F-signedContraction D H‖≤
      (96*(G^3)^3*G^2)*(hsDistance F H+hsDistance C D+hsDistance F H) := by
  have r := record_comparison g C F D H c f d h
  have q := r false false
  exact (combine_two (four_mean_difference q q q (r true true))
    (four_mean_difference q q (r false true) (r true false))).trans_eq (by ring)

end
end SlabHeat3D
