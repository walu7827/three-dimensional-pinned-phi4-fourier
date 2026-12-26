import SlabHeat3D.M4EtaRise
import SlabHeat3D.M4CoarseY
import SlabHeat3D.M4RetNewest
import SlabHeat3D.M4DirLevelScale

/-!
# M4: the last insertion in the interval step

growing.tex, le:gr-sum: "`\sup_i‖b_0\mathcal P_{j_i}Z_{i,P_*}‖\le e^{-cP_*}` […] the norm of
`Z_{i,P_*}` is at most `2^{-P_*}\sqrt{\sup Y}` […] From here on the last insertion is paired only
with summed tensors and is never multiplied by the coarse bound."

The term `hη4` of `interval_energy` is `2b_0⟨(c_i\mathcal S)^{⊗j}Z_i,\mathcal PZ_{i,P}⟩` with
`c_i^j=w_i^2`, `Z_i=\sum_{l\le P}Z_{i,l}`. With `Y\ge\sum_l4^l‖w_iZ_{i,l}‖^2`, every
`‖w_iZ_{i,l}‖\le2^{-l}\sqrt Y`, so `‖w_iZ_i‖\le2\sqrt Y` and `‖w_iZ_{i,P}‖\le2^{-P}\sqrt Y`; with
`‖\mathcal PZ_{i,P}‖\le p‖Z_{i,P}‖+q` (le:gr-loc first line, along the recursion) and `‖\mathcal S‖\le σ`
the term is at most `4b_0σ^j(p2^{-P}Y+\sqrt Y w_iq)` (`last_ins_le`). Its first part is
`e^{-cP_*}` times `e^{Ck^2}`, not `n^{-c}`: it is small on the scale `e^{-ck}` of (weak), not in the sense of `Negl`.
-/

namespace SlabHeat3D
open Matrix Finset Tensor
open scoped Matrix.Norms.L2Operator

variable {J : Type} [Fintype J] [DecidableEq J]

theorem pow2_norm_le {Y : ℝ} {P : ℕ} {X : ℕ → ℝ} (hX : ∀ l,0 ≤ X l)
    (hY : ∑ l ∈ range (P+1),(4:ℝ)^l*X l^2 ≤ Y) {l : ℕ} (hl : l ≤ P) : X l ≤ (2:ℝ)^(-(l:ℤ))*Real.sqrt Y := by
  have h1 : (4:ℝ)^l*X l^2 ≤ Y :=
    (single_le_sum (f := fun l => (4:ℝ)^l*X l^2) (fun l _ => by positivity) (mem_range.2 (by omega))).trans hY
  have e : (4:ℝ)^l*X l^2=((2:ℝ)^l*X l)^2 := by
    rw [mul_pow,← pow_mul,show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm 2 l]
  rw [e] at h1
  have h2 : (2:ℝ)^l*X l ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le h1
  have h3 : (0:ℝ)<2^l := by positivity
  rw [_root_.zpow_neg,zpow_natCast,← div_eq_inv_mul,le_div_iff₀ h3,mul_comm]
  exact h2

theorem geom_sum_le (P : ℕ) : ∑ l ∈ range (P+1),(2:ℝ)^(-(l:ℤ)) ≤ 2 := by
  have e : ∀ l : ℕ,(2:ℝ)^(-(l:ℤ))=(1/2)^l := fun l => by rw [_root_.zpow_neg,zpow_natCast,one_div,inv_pow]
  simp only [e]
  rw [geom_sum_eq (by norm_num)]
  have : 0 < (1/2:ℝ)^(P+1) := by positivity
  norm_num
  linarith

/-- **The last insertion paired with the summed tensor.** -/
theorem last_ins_le {i P : ℕ} (X : ℕ → Ten J (2*i+4)) (Pc : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4))
    (S : Matrix J J ℝ) {w c b0 σ p q Y : ℝ} (hw : 0 ≤ w) (hc : c^(2*i+4)=w^2) (hb0 : 0 ≤ b0) (hσ : ‖S‖ ≤ σ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hY : ∑ l ∈ range (P+1),(4:ℝ)^l*‖w • X l‖^2 ≤ Y)
    (hPc : ‖Pc (X P)‖ ≤ p*‖X P‖+q) :
    abs (2*b0*inner ℝ (prodOp (fun _ => c • S) (∑ l ∈ range (P+1),X l)) (Pc (X P))) ≤
      4*b0*σ^(2*i+4)*(p*((2:ℝ)^(-(P:ℤ))*Y)+Real.sqrt Y*(w*q)) := by
  have hσ0 : 0 ≤ σ := (norm_nonneg S).trans hσ
  have hY0 : 0 ≤ Y := (sum_nonneg fun l _ => by positivity).trans hY
  have hx := fun l (hl : l ≤ P) => pow2_norm_le (X := fun l => ‖w • X l‖) (fun _ => norm_nonneg _) hY hl
  have hsum : w*‖∑ l ∈ range (P+1),X l‖ ≤ 2*Real.sqrt Y := by
    calc w*‖∑ l ∈ range (P+1),X l‖=‖w • ∑ l ∈ range (P+1),X l‖ := by rw [norm_smul,Real.norm_of_nonneg hw]
      _ = ‖∑ l ∈ range (P+1),w • X l‖ := by rw [smul_sum]
      _ ≤ ∑ l ∈ range (P+1),‖w • X l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ range (P+1),(2:ℝ)^(-(l:ℤ))*Real.sqrt Y :=
          sum_le_sum fun l hl => hx l (Nat.lt_succ_iff.1 (mem_range.1 hl))
      _ = (∑ l ∈ range (P+1),(2:ℝ)^(-(l:ℤ)))*Real.sqrt Y := by rw [sum_mul]
      _ ≤ 2*Real.sqrt Y := mul_le_mul_of_nonneg_right (geom_sum_le P) (Real.sqrt_nonneg _)
  have hlast : w*‖X P‖ ≤ (2:ℝ)^(-(P:ℤ))*Real.sqrt Y := by
    have := hx P le_rfl; rwa [norm_smul,Real.norm_of_nonneg hw] at this
  rw [prodOp_const_smul,hc,ContinuousLinearMap.smul_apply,inner_smul_left]
  simp only [conj_trivial]
  set Zs := ∑ l ∈ range (P+1),X l
  have hS : ‖prodOp (fun _ : Fin (2*i+4) => S) Zs‖ ≤ σ^(2*i+4)*‖Zs‖ := by
    have := prodOp_norm_le (fun _ : Fin (2*i+4) => S) (c := fun _ => σ) (fun _ => hσ0) (fun _ => hσ) Zs
    simpa [prod_const,card_univ,Fintype.card_fin] using this
  have hin := abs_real_inner_le_norm (prodOp (fun _ : Fin (2*i+4) => S) Zs) (Pc (X P))
  have hσj : 0 ≤ σ^(2*i+4) := pow_nonneg hσ0 _
  have k1 : abs (inner ℝ (prodOp (fun _ : Fin (2*i+4) => S) Zs) (Pc (X P))) ≤ σ^(2*i+4)*‖Zs‖*(p*‖X P‖+q) :=
    hin.trans (mul_le_mul hS hPc (norm_nonneg _) (mul_nonneg hσj (norm_nonneg _)))
  have hp2 : 0 ≤ (2:ℝ)^(-(P:ℤ)) := by positivity
  have k2 : w^2*(σ^(2*i+4)*‖Zs‖*(p*‖X P‖+q)) ≤ σ^(2*i+4)*(2*Real.sqrt Y)*(p*((2:ℝ)^(-(P:ℤ))*Real.sqrt Y)+w*q) := by
    have e : w^2*(σ^(2*i+4)*‖Zs‖*(p*‖X P‖+q))=σ^(2*i+4)*(w*‖Zs‖)*(p*(w*‖X P‖)+w*q) := by ring
    rw [e]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hsum hσj) (add_le_add (mul_le_mul_of_nonneg_left hlast hp) le_rfl)
      (by positivity) (by positivity)
  have hsY : Real.sqrt Y*Real.sqrt Y=Y := Real.mul_self_sqrt hY0
  rw [show 2*b0*(w^2*inner ℝ (prodOp (fun _ : Fin (2*i+4) => S) Zs) (Pc (X P)))=(2*b0)*(w^2*inner ℝ (prodOp (fun _ : Fin (2*i+4) => S) Zs) (Pc (X P))) from rfl,
    abs_mul (2*b0),abs_mul (w^2),abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*b0),abs_of_nonneg (sq_nonneg w)]
  have k3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 (sq_nonneg w)) (by positivity : (0:ℝ) ≤ 2*b0)
  have k4 := mul_le_mul_of_nonneg_left k2 (by positivity : (0:ℝ) ≤ 2*b0)
  have e2 : 2*b0*(σ^(2*i+4)*(2*Real.sqrt Y)*(p*((2:ℝ)^(-(P:ℤ))*Real.sqrt Y)+w*q))=
      4*b0*σ^(2*i+4)*(p*((2:ℝ)^(-(P:ℤ))*(Real.sqrt Y*Real.sqrt Y))+Real.sqrt Y*(w*q)) := by ring
  rw [hsY] at e2
  calc 2*b0*(w^2*abs (inner ℝ (prodOp (fun _ : Fin (2*i+4) => S) Zs) (Pc (X P)))) ≤
        2*b0*(w^2*(σ^(2*i+4)*‖Zs‖*(p*‖X P‖+q))) := k3
    _ ≤ _ := k4.trans (le_of_eq e2)

end SlabHeat3D
