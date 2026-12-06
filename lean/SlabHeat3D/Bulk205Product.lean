import SlabHeat3D.Band204Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Compress the tensor product to equal input and output indices. The
two sums between the diagonal inclusions cost no dimension factor. -/
theorem had_norm205 (A B : Matrix ι ι ℝ) : ‖A ⊙ B‖≤‖A‖*‖B‖ := by
  apply op192 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  let y := fun i j => B i j*x j
  calc
    _ = ∑ i,(∑ j,A i j*y i j)^2 := by simp only [hadamard_apply,y,mul_assoc]
    _ ≤ ∑ i,∑ k,(∑ j,A k j*y i j)^2 := sum_le_sum fun i _ =>
      single_le_sum (f:=fun k => (∑ j,A k j*y i j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    _ ≤ ∑ i,‖A‖^2*∑ j,y i j^2 := sum_le_sum fun i _ => array192 (A:=A) le_rfl (y i)
    _ = ‖A‖^2*∑ j,(∑ i,Bᵀ j i^2)*x j^2 := by
      rw [←mul_sum,sum_comm]
      simp only [y,mul_pow,transpose_apply,sum_mul]
    _ ≤ ‖A‖^2*∑ j,‖B‖^2*x j^2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
      have h := array192 (A:=B) le_rfl (Pi.single j 1)
      simpa [Pi.single_apply,mul_ite,ite_pow] using h
    _ = _ := by rw [←mul_sum,mul_pow,mul_assoc]

theorem had_accuracy205 {C D δ : ℝ} (hc : 0≤C) (hd : 0≤D) (h : 0<δ) :
    ∃ η : ℝ,0<η ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (A F B G : Matrix ι ι ℝ),‖A‖≤C → ‖B‖≤D →
      ‖A-F‖≤η → ‖B-G‖≤η → ‖A ⊙ B-F ⊙ G‖≤δ := by
  let η := min 1 (δ/(C+D+1))
  have pos : 0<C+D+1 := by positivity
  refine ⟨η,by unfold η; positivity,?_⟩
  intro i _ _ A F B G ha hb hf hg
  have hp := (norm_nonneg _).trans hf
  have b : ‖F‖≤C+1 := by
    have u := norm_sub_le A (A-F)
    rw [sub_sub_cancel] at u
    exact u.trans (add_le_add ha (hf.trans (min_le_left _ _)))
  rw [show A ⊙ B-F ⊙ G=(A-F) ⊙ B+F ⊙ (B-G) by ext; simp [hadamard_apply]; ring]
  refine (norm_add_le _ _).trans ((add_le_add
    ((had_norm205 _ _).trans (mul_le_mul hf hb (norm_nonneg _) hp))
    ((had_norm205 _ _).trans (mul_le_mul b hg (norm_nonneg _) (by positivity)))).trans ?_)
  have v := (le_div_iff₀ pos).mp (show η≤δ/(C+D+1) from min_le_right ..)
  linarith

end
end SlabHeat3D.EulerSum
