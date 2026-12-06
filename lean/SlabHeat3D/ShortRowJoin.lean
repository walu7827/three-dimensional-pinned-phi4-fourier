import SlabHeat3D.ShortRowGap
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def rowJoin (A : X → Y → ℂ) (B : Z → Y → ℂ) (i : X) (j : Z) :=
  ∑ l,A i l*B j l

theorem row_join_hs (A : X → Y → ℂ) {B : Z → Y → ℂ} {L : ℝ} (p : 0≤L)
    (b : ReturnFrame B L) : rowHS (rowJoin A B)≤L*rowHS A := by
  apply (sq_le_sq₀ (row_hs_nonneg _) (mul_nonneg p (row_hs_nonneg _))).mp
  rw [row_hs_sq,mul_pow,row_hs_sq,mul_sum]
  apply sum_le_sum
  intro i _
  have u := pow_le_pow_left₀ (coeff_nonneg _) (b (A i)) 2
  rw [mul_pow,c_length_sq,c_length_sq] at u
  exact u

theorem row_gap_split {V K L e f : ℝ} {A B C D : X → Y → ℂ}
    (h : A-B=C+D)
    (c : (Real.sqrt V)⁻¹*rowHS C≤L*e) (d : (Real.sqrt V)⁻¹*rowHS D≤K*f) :
    rowGap V A B≤L*e+K*f := by
  unfold rowGap
  rw [h]
  exact (mul_le_mul_of_nonneg_left (row_hs_add C D) (by positivity :
    0≤(Real.sqrt V)⁻¹)).trans (by rw [mul_add]; exact add_le_add c d)

theorem row_gap_factor {V L e : ℝ} {A B : X → Y → ℂ} (l : 0≤L)
    (g : rowGap V A B≤e) {T : Type*} [Fintype T] {C : Z → T → ℂ}
    (h : rowHS C≤L*rowHS (A-B)) : (Real.sqrt V)⁻¹*rowHS C≤L*e :=
  (mul_le_mul_of_nonneg_left h (by positivity : 0≤(Real.sqrt V)⁻¹)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left g l)

theorem row_approx_join {V K L e f : ℝ} {A B : X → Y → ℂ} {C D : Z → Y → ℂ}
    (a : RowHSApprox V A B K e) (b : RowHSApprox V C D L f) :
    RowHSApprox V (rowJoin A C) (rowJoin B D) (K*L) (L*e+K*f) := by
  refine ⟨mul_nonneg a.pos b.pos,return_frame_join a.pos b.pos a.first b.first,
    return_frame_join a.pos b.pos a.second b.second,?_⟩
  apply row_gap_split (C:=rowJoin (A-B) C) (D:=rowJoin B (C-D))
  · funext i j
    simp only [Pi.sub_apply,Pi.add_apply,rowJoin,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · exact row_gap_factor b.pos a.gap (row_join_hs _ b.pos b.first)
  · apply row_gap_factor a.pos b.gap
    rw [←row_hs_flip]
    have u : (fun j i => rowJoin B (C-D) i j)=rowJoin (C-D) B := by
      funext j i
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [u]
    exact row_join_hs _ a.pos a.second

end
end SlabHeat3D
