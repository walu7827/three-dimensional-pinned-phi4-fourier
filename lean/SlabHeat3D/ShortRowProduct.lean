import SlabHeat3D.ShortRowJoin
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem row_frame_of_pair {A : X → X → ℂ} {K : ℝ} (p : 0≤K) (a : PairBound A K) :
    ReturnFrame A K := fun z => coeff_of_square p (input_row_mass p (pair_transpose a) z)

theorem row_frame_pair {A : X → X → ℂ} {K : ℝ} (a : ReturnFrame A K) :
    PairBound A K := by
  intro x y
  have e : cPair A x y=∑ i,x i*∑ j,y j*A i j := by
    simp only [cPair,mul_sum,mul_comm (y _),mul_assoc]
  rw [e]
  exact ((return_dot_norm _ _).trans
    (mul_le_mul_of_nonneg_left (a y) (coeff_nonneg _))).trans_eq (by ring)

theorem row_pointwise_frame {A B : X → X → ℂ} {K L : ℝ}
    (k : 0≤K) (l : 0≤L) (a : ReturnFrame A K) (b : ReturnFrame B L) :
    ReturnFrame (fun i j => A i j*B i j) (K*L) := by
  apply row_frame_of_pair (mul_nonneg k l)
  simpa only [one_mul] using return_three_bound (H:=fun _ _ => 1) zero_le_one k l
    (fun _ _ => le_of_eq norm_one) a b

theorem row_pointwise_hs (A : X → X → ℂ) {B : X → X → ℂ} {L : ℝ}
    (l : 0≤L) (b : ReturnFrame B L) :
    rowHS (fun i j => A i j*B i j)≤L*rowHS A := by
  apply (sq_le_sq₀ (row_hs_nonneg _) (mul_nonneg l (row_hs_nonneg _))).mp
  rw [row_hs_sq,mul_pow,row_hs_sq,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [norm_mul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((row_frame_pair b).entry i j) 2)
    (sq_nonneg _)

theorem row_approx_product {V K L e f : ℝ} {A B C D : X → X → ℂ}
    (a : RowHSApprox V A B K e) (b : RowHSApprox V C D L f) :
    RowHSApprox V (fun i j => A i j*C i j) (fun i j => B i j*D i j) (K*L) (L*e+K*f) := by
  refine ⟨mul_nonneg a.pos b.pos,row_pointwise_frame a.pos b.pos a.first b.first,
    row_pointwise_frame a.pos b.pos a.second b.second,?_⟩
  apply row_gap_split (C:=fun i j => (A-B) i j*C i j) (D:=fun i j => (C-D) i j*B i j)
  · funext i j
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  · exact row_gap_factor b.pos a.gap (row_pointwise_hs _ b.pos b.first)
  · exact row_gap_factor a.pos b.gap (row_pointwise_hs _ a.pos a.second)

end
end SlabHeat3D
