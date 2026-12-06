import SlabHeat3D.Transfer44Switch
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

theorem move44_approx {A B : Mat} {K d : ℝ} (h : RowHSApprox Vol A B K d) :
    RowHSApprox Vol (moveRows44 A) (moveRows44 B) K d := by
  have r {X : Mat} (x : ReturnFrame X K) : ReturnFrame (moveRows44 X) K := by
    intro z
    have e := (Equiv.sumComm S S).sum_comp (fun i => ‖∑ j,z j*X i j‖^2)
    exact (congrArg Real.sqrt e).le.trans (x z)
  refine ⟨h.pos,r h.first,r h.second,?_⟩
  have e : rowHS (moveRows44 A-moveRows44 B)=rowHS (A-B) := by
    apply (sq_eq_sq₀ (row_hs_nonneg _) (row_hs_nonneg _)).mp
    rw [row_hs_sq,row_hs_sq]
    exact (Equiv.sumComm S S).sum_comp (fun i => ∑ j,‖A i j-B i j‖^2)
  exact (congrArg ((Real.sqrt Vol)⁻¹*·) e).le.trans h.gap

theorem switch44_frame {A : Mat} {K : ℝ} (k : 0≤K) (h : ReturnFrame A K) : ReturnFrame (switch44 A) K := by
  have b := row_approx_join (short_position_rows (row_approx_same Vol k h))
    (row_approx_same Vol zero_le_one pos44_frame)
  have e : rowJoin (fun i : S => A (.inl i)) pos44=fun i j => A (.inl i) (.inl j) := by
    funext i j
    simp [rowJoin,pos44,mul_ite,eq_comm]
  rw [e,mul_one] at b
  intro z
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg k (coeff_nonneg _))).mp
  have f (v : S → ℂ) := pow_le_pow_left₀ (coeff_nonneg _) (b.first v) 2
  simp only [mul_pow,c_length_sq,cMass] at f ⊢
  simp only [Fintype.sum_sum_type,switch44,mul_zero,sum_const_zero,add_zero,zero_add,mul_add]
  rw [add_comm]
  exact add_le_add (f _) (f _)

theorem switch44_approx {A B : Mat} {K d : ℝ} (h : RowHSApprox Vol A B K d) :
    RowHSApprox Vol (switch44 A) (switch44 B) K (2*d) := by
  refine ⟨h.pos,switch44_frame h.pos h.first,switch44_frame h.pos h.second,?_⟩
  have e : rowHS (switch44 A-switch44 B)≤2*rowHS (A-B) := by
    apply (sq_le_sq₀ (row_hs_nonneg _) (mul_nonneg (by norm_num) (row_hs_nonneg _))).mp
    simp only [mul_pow,row_hs_sq,Fintype.sum_sum_type,Matrix.sub_apply,
      switch44,sub_self,norm_zero,zero_pow (by decide : 2≠0),sum_const_zero,zero_add,add_zero]
    simp_rw [sum_add_distrib]
    have w (i j : S → J) : 0≤∑ x,∑ y,‖A (i x) (j y)-B (i x) (j y)‖^2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    linarith [w Sum.inl Sum.inl,w Sum.inl Sum.inr,w Sum.inr Sum.inl,w Sum.inr Sum.inr]
  exact (mul_le_mul_of_nonneg_left e (show 0≤(Real.sqrt Vol)⁻¹ by positivity)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h.gap (by norm_num))

end
end SlabHeat3D.EulerSum
