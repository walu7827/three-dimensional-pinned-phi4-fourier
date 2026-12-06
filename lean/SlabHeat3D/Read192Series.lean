import SlabHeat3D.Read192Birth
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

variable {E : Type} [NormedRing E] [NormOneClass E] [NormedAlgebra ℝ E] [CompleteSpace E]

def series192 (d : ℕ) (A : E) := ∑ k ∈ Finset.range d,(k.factorial : ℝ)⁻¹ • A^k

private theorem tail192 {C : ℝ} {A : E} (ha : ‖A‖≤C) (d : ℕ) :
    ‖NormedSpace.exp A-series192 d A‖≤
      ∑' k : ℕ, ((k+d).factorial : ℝ)⁻¹*C^(k+d) := by
  have b := (summable_nat_add_iff d).mpr (norm_expSeries_summable' (𝕂:=ℝ) A)
  have c := (summable_nat_add_iff d).mpr (expSeries_summable' (𝕂:=ℝ) C)
  simp only [NormedSpace.exp_eq_tsum ℝ]
  rw [←(expSeries_summable' (𝕂:=ℝ) A).sum_add_tsum_nat_add d,
    series192,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm b).trans
  refine b.tsum_le_tsum (fun k => ?_) c
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans (pow_le_pow_left₀
    (norm_nonneg _) ha _)) (by positivity)

omit [NormedAlgebra ℝ E] [CompleteSpace E] in
private theorem power_error192 {C η : ℝ} (hc : 1≤C) {A B : E}
    (ha : ‖A‖≤C) (hb : ‖B‖≤C) (e : ‖A-B‖≤η) (k : ℕ) :
    ‖A^k-B^k‖≤k*C^k*η := by
  have cp : 0≤C := zero_le_one.trans hc
  have ep := (norm_nonneg _).trans e
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,show A^k*A-B^k*B=(A^k-B^k)*A+B^k*(A-B) by
      rw [sub_mul,mul_sub]; abel]
    apply (norm_add_le _ _).trans
    refine (add_le_add ((norm_mul_le _ _).trans (mul_le_mul ih ha (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul ((norm_pow_le _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) hb k)) e (norm_nonneg _) (by positivity)))).trans ?_
    rw [Nat.cast_succ,pow_succ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg (pow_nonneg cp k) ep)]

/-- Choose the truncation and the generator accuracy before the dimension.
The powers need no commutation between the two generators. -/
theorem series_accuracy192 {C δ : ℝ} (hc : 0≤C) (hd : 0<δ) :
    ∃ (d : ℕ) (η : ℝ),0<η ∧ ∀ {E : Type} [NormedRing E] [NormOneClass E]
      [NormedAlgebra ℝ E] [CompleteSpace E] (A B : E),
      ‖A‖≤C → ‖A-B‖≤η → ‖NormedSpace.exp A-series192 d B‖≤δ := by
  obtain ⟨d,bd⟩ := ((tendsto_sum_nat_add (fun k => (k.factorial : ℝ)⁻¹*C^k)).eventually
    (gt_mem_nhds (half_pos hd))).exists
  let L := ∑ k ∈ Finset.range d,(k.factorial : ℝ)⁻¹*(k*(C+1)^k)
  have lp : 0≤L := by unfold L; positivity
  let η := min 1 (δ/2/(L+1))
  have ep : 0<η := by unfold η; positivity
  refine ⟨d,η,ep,?_⟩
  intro E _ _ _ _ A B ha e
  have hb : ‖B‖≤C+1 := by
    have u := norm_sub_le A (A-B)
    rw [sub_sub_cancel] at u
    exact u.trans (add_le_add ha (e.trans (min_le_left _ _)))
  have b : L*η≤δ/2 := by
    have q : η*(L+1)≤δ/2 := (le_div_iff₀ (by positivity : 0<L+1)).mp (min_le_right _ _)
    nlinarith only [q,ep]
  calc
    _ ≤ ‖NormedSpace.exp A-series192 d A‖+‖series192 d A-series192 d B‖ :=
      by simpa only [dist_eq_norm] using dist_triangle (NormedSpace.exp A) (series192 d A) (series192 d B)
    _ ≤ δ/2+δ/2 := add_le_add ((tail192 ha d).trans bd.le) (le_trans ?_ b)
    _ = δ := add_halves _
  unfold series192 L
  rw [←Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_error192 (by linarith : 1≤C+1)
    (by linarith : ‖A‖≤C+1) hb e k) (by positivity)

end
end SlabHeat3D.EulerSum
