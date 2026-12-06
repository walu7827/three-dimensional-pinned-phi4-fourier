import SlabHeat3D.Mixed44Shifts
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M

local notation "Square" => Matrix S S ℂ

theorem mixed44_corner {A B : Mat} {K d : ℝ} (h : RowHSApprox Vol A B K d) :
    RowHSApprox Vol (fun i j : S => A (.inl i) (.inl j))
      (fun i j : S => B (.inl i) (.inl j)) K d := by
  have b := row_approx_join (short_position_rows h) (row_approx_same Vol zero_le_one pos44_frame)
  have e (X : Mat) : rowJoin (fun i : S => X (.inl i)) pos44=fun i j => X (.inl i) (.inl j) := by
    funext i j
    simp [rowJoin,pos44,mul_ite,eq_comm]
  rwa [e,e,mul_one,one_mul,mul_zero,add_zero] at b

theorem mixed44_mul {A B C D : Square} {K L e f : ℝ}
    (a : RowHSApprox Vol A B K e) (b : RowHSApprox Vol C D L f) :
    RowHSApprox Vol (A*C) (B*D) (K*L) (L*e+K*f) :=
  row_approx_join a (row_approx_flip b)

theorem mixed44_scale {A : Square} {K : ℝ} (h : ReturnFrame A K) (c : ℂ) :
    ReturnFrame (fun i j => c*A i j) (‖c‖*K) := by
  intro z
  simp only [mul_left_comm (z _) c,←mul_sum,length_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z) (norm_nonneg _)

theorem mixed44_neg {A B : Square} {K d : ℝ} (h : RowHSApprox Vol A B K d) :
    RowHSApprox Vol (-A) (-B) K d := by
  refine ⟨h.pos,?_,?_,?_⟩
  · simpa using mixed44_scale h.first (-1)
  · simpa using mixed44_scale h.second (-1)
  · simpa using row_gap_scale h.gap (-1)

theorem mixed44_frame {A B : Square} {K : ℝ} (k : 0≤K)
    (a : ReturnFrame A K) (b : ReturnFrame B K) :
    ReturnFrame (Matrix.fromBlocks 0 A B 0 : Mat) K := by
  intro z
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg k (coeff_nonneg _))).mp
  have u := pow_le_pow_left₀ (coeff_nonneg _) (a (fun i => z (.inr i))) 2
  have v := pow_le_pow_left₀ (coeff_nonneg _) (b (fun i => z (.inl i))) 2
  simp only [mul_pow,c_length_sq,cMass] at u v ⊢
  simp only [Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,mul_zero,
    sum_const_zero,add_zero,zero_add,mul_add]
  rw [add_comm]
  exact add_le_add v u

theorem mixed44_blocks {A B C : Square} {K d : ℝ}
    (a : RowHSApprox Vol A C K d) (b : RowHSApprox Vol B C K d) :
    RowHSApprox Vol (Matrix.fromBlocks 0 A B 0 : Mat) (Matrix.fromBlocks 0 C C 0) K (d+d) := by
  refine ⟨a.pos,mixed44_frame a.pos a.first b.first,mixed44_frame a.pos a.second b.second,?_⟩
  have e : rowHS ((Matrix.fromBlocks 0 A B 0 : Mat)-Matrix.fromBlocks 0 C C 0)≤
      rowHS (A-C)+rowHS (B-C) := by
    apply (sq_le_sq₀ (row_hs_nonneg _) (add_nonneg (row_hs_nonneg _) (row_hs_nonneg _))).mp
    rw [add_sq]
    have v := mul_nonneg (mul_nonneg (show (0:ℝ)≤2 by norm_num) (row_hs_nonneg (A-C)))
      (row_hs_nonneg (B-C))
    simp only [row_hs_sq,Fintype.sum_sum_type,Matrix.sub_apply,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      sub_self,norm_zero,zero_pow (by decide : 2≠0),sum_const_zero,zero_add,add_zero]
    exact add_le_add (le_add_of_nonneg_right v) le_rfl
  refine (mul_le_mul_of_nonneg_left e (show 0≤(Real.sqrt Vol)⁻¹ by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add a.gap b.gap

end
end SlabHeat3D.EulerSum
