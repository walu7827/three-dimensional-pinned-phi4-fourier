import SlabHeat3D.M4WeightLocA

/-!
# M4, le:dir-return: the slab weight and its local part

`S_s=sym(1+τ(symA-C_nH_b+δ_bX))` and `S_{loc}=sym(1+τ(symAL-C_nH_b+δ_bX))` differ by
`τn^{-1}sym∑hcorr` (`ss_sub_sloc`), so `‖S_s-S_{loc}‖≤|τ||S|K_A/n` (`ss_sloc_norm`).
-/

namespace SlabHeat3D
open Finset Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem ss_sub_sloc {ι : Type} (U : Matrix I I ℝ) (ν : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ)
    (fE fO : ι → ℤ → Face M → ℝ) (t τ Cn δb : ℝ) (Hb X : Matrix J J ℝ) :
    (1/2:ℝ) • ((1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • X))+(1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • X))ᵀ)-
      (1/2:ℝ) • ((1+τ • (symAL U S c d fE fO t-Cn • Hb+δb • X))+(1+τ • (symAL U S c d fE fO t-Cn • Hb+δb • X))ᵀ)=
    (1/2:ℝ) • (τ • ((1/(n:ℝ)) • ∑ i ∈ S,hcorr ν (cX (c i) t) (cX (d i) t) (fE i) (fO i))+
      (τ • ((1/(n:ℝ)) • ∑ i ∈ S,hcorr ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)))ᵀ) := by
  rw [symA_split]
  simp only [transpose_add,transpose_smul,transpose_sub]
  rw [← smul_sub]
  congr 1
  simp only [smul_add,smul_sub]
  abel

theorem ss_sloc_norm {ι : Type} (U : Matrix I I ℝ) (ν : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ)
    (fE fO : ι → ℤ → Face M → ℝ) (t τ Cn δb : ℝ) (Hb X : Matrix J J ℝ) {KA : ℝ}
    (hKA : ∀ i ∈ S,‖hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)‖ ≤ KA) :
    ‖(1/2:ℝ) • ((1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • X))+(1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • X))ᵀ)-
      (1/2:ℝ) • ((1+τ • (symAL U S c d fE fO t-Cn • Hb+δb • X))+(1+τ • (symAL U S c d fE fO t-Cn • Hb+δb • X))ᵀ)‖ ≤
    |τ| *(S.card*KA)/n := by
  rw [ss_sub_sloc]
  set Y := τ • ((1/(n:ℝ)) • ∑ i ∈ S,hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i))
  have hsum : ‖∑ i ∈ S,hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)‖ ≤ S.card*KA :=
    (norm_sum_le _ _).trans ((sum_le_sum hKA).trans_eq (by rw [sum_const,nsmul_eq_mul]))
  have hY : ‖Y‖ ≤ |τ| *(S.card*KA)/n := by
    simp only [Y,norm_smul,Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    rw [abs_of_pos (by positivity : (0:ℝ)<1/(n:ℝ)),mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg n)
  have hYT : ‖Yᵀ‖ ≤ |τ| *(S.card*KA)/n := by rw [EulerSum.transpose_norm192]; exact hY
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  calc 1/2*‖Y+Yᵀ‖ ≤ 1/2*(‖Y‖+‖Yᵀ‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 1/2*(|τ| *(S.card*KA)/n+|τ| *(S.card*KA)/n) := by gcongr
    _ = _ := by ring

end
end SlabHeat3D
