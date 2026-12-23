import SlabHeat3D.M4RetFlow
import SlabHeat3D.Bulk205Product
import SlabHeat3D.M4GrShiftProp

/-!
# M4, le:gr-loc: operator-norm cuts for `T_ret`

growing.tex, proof of le:gr-loc: "The cut bonds are treated as in Lemma gr-shift: far columns
by the exponential estimate, near columns by bounded entries". Generic tools in the matrix
`L²` operator norm: the rectangular Schur test (`opn_schur`), depth masks `farM`, and the two
cuts used to move a far-column projection through local factors (`local_cut`) and to pay a
face-localized difference on far columns or rows (`face_cut`, `face_cut_row`).
-/

namespace SlabHeat3D
open Finset Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section generic
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- **Rectangular Schur test** in the `L²` operator norm. -/
theorem opn_schur (A : Matrix α β ℝ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hrow : ∀ a,∑ b,|A a b| ≤ R)
    (hcol : ∀ b,∑ a,|A a b| ≤ C) : ‖A‖ ≤ Real.sqrt (R*C) := by
  apply EulerSum.op192 (Real.sqrt_nonneg _)
  intro v
  rw [Real.sq_sqrt (mul_nonneg hR hC)]
  have row : ∀ a,(∑ b,A a b*v b)^2 ≤ R*∑ b,(abs (A a b))*v b^2 := by
    intro a
    have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun b => Real.sqrt |A a b|)
      (fun b => Real.sqrt (abs (A a b))*|v b|)
    have e1 : ∀ b,Real.sqrt (abs (A a b))*(Real.sqrt (abs (A a b))*|v b|)=(abs (A a b))*|v b| := fun b => by
      rw [← mul_assoc,Real.mul_self_sqrt (abs_nonneg _)]
    have e2 : ∀ b,(Real.sqrt (abs (A a b))*|v b|)^2=(abs (A a b))*v b^2 := fun b => by
      rw [mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs]
    simp only [e1,e2,Real.sq_sqrt (abs_nonneg _)] at cs
    have ab : |∑ b,A a b*v b| ≤ ∑ b,(abs (A a b))*|v b| :=
      (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun b _ => abs_mul _ _))
    have h1 : (∑ b,A a b*v b)^2 ≤ (∑ b,(abs (A a b))*|v b|)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ab 2
    have h2 : 0 ≤ ∑ b,(abs (A a b))*v b^2 := sum_nonneg fun b _ => by positivity
    calc _ ≤ _ := h1
      _ ≤ _ := cs
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow a) h2
  calc ∑ a,(∑ b,A a b*v b)^2 ≤ ∑ a,R*∑ b,(abs (A a b))*v b^2 := sum_le_sum fun a _ => row a
    _ = R*∑ b,v b^2*∑ a,|A a b| := by
        rw [← mul_sum,sum_comm]; congr 1; exact sum_congr rfl fun b _ => by
          rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    _ ≤ R*∑ b,v b^2*C := mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hcol b) (sq_nonneg _)) hR
    _ = R*C*∑ b,v b^2 := by rw [← sum_mul]; ring

/-- Schur with an entry bound `|A_{ab}|≤w_{ab}`, equal row and column budgets. -/
theorem opn_entry (A : Matrix α β ℝ) (w : α → β → ℝ) {S : ℝ} (hS : 0 ≤ S) (hA : ∀ a b,|A a b| ≤ w a b)
    (hrow : ∀ a,∑ b,w a b ≤ S) (hcol : ∀ b,∑ a,w a b ≤ S) : ‖A‖ ≤ S := by
  have h := opn_schur A hS hS (fun a => (sum_le_sum fun b _ => hA a b).trans (hrow a))
    (fun b => (sum_le_sum fun a _ => hA a b).trans (hcol b))
  rwa [Real.sqrt_mul_self hS] at h

/-- The far mask `E_{>R}` for a depth function. -/
def farM (dep : α → ℕ) (R : ℕ) : Matrix α α ℝ := diagonal fun a => if R<dep a then 1 else 0

theorem farM_mul (dep : β → ℕ) (R : ℕ) (X : Matrix α β ℝ) (a : α) (b : β) :
    (X*farM dep R) a b=if R<dep b then X a b else 0 := by
  simp [farM,mul_diagonal]

theorem mul_farM (dep : α → ℕ) (R : ℕ) (X : Matrix α β ℝ) (a : α) (b : β) :
    (farM dep R*X) a b=if R<dep a then X a b else 0 := by
  simp [farM,diagonal_mul]

theorem near_mul (dep : α → ℕ) (R : ℕ) (X : Matrix α β ℝ) (a : α) (b : β) :
    (((1:Matrix α α ℝ)-farM dep R)*X) a b=if R<dep a then 0 else X a b := by
  rw [Matrix.sub_mul,Matrix.one_mul,sub_apply,mul_farM]; split_ifs <;> simp

theorem exp_split {μ d c : ℝ} (hμ : 0 ≤ μ) (h : c ≤ d) :
    Real.exp (-μ*d) ≤ Real.exp (-(μ/2)*c)*Real.exp (-(μ/2)*d) := by
  rw [← Real.exp_add,Real.exp_le_exp]; nlinarith

/-- **Local cut**: a local factor carries far columns to far rows up to `e^{-μ(R-R')/2}`. -/
theorem local_cut (X : Matrix α β ℝ) (dA : α → ℕ) (dB : β → ℕ) (d : α → β → ℝ) {Q μ S : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 ≤ μ) (hS : 0 ≤ S) (hX : ∀ a b,|X a b| ≤ Q*Real.exp (-μ*d a b))
    (hd : ∀ a b,(dB b:ℝ)-dA a ≤ d a b)
    (hrow : ∀ a,∑ b,Real.exp (-(μ/2)*d a b) ≤ S) (hcol : ∀ b,∑ a,Real.exp (-(μ/2)*d a b) ≤ S)
    (R' R : ℕ) : ‖((1:Matrix α α ℝ)-farM dA R')*X*farM dB R‖ ≤ Q*Real.exp (-(μ/2)*((R:ℝ)-R'))*S := by
  set E := Q*Real.exp (-(μ/2)*((R:ℝ)-R'))
  have hE : 0 ≤ E := by positivity
  refine opn_entry _ (fun a b => E*Real.exp (-(μ/2)*d a b)) (by positivity) (fun a b => ?_) (fun a => ?_) (fun b => ?_)
  · show _ ≤ E*Real.exp (-(μ/2)*d a b)
    rw [farM_mul,near_mul]
    split_ifs with h1 h2
    · rw [abs_zero]; positivity
    · refine (hX a b).trans ?_
      rw [show E*Real.exp (-(μ/2)*d a b)=Q*(Real.exp (-(μ/2)*((R:ℝ)-R'))*Real.exp (-(μ/2)*d a b)) by ring]
      refine mul_le_mul_of_nonneg_left (exp_split hμ ?_) hQ
      have := hd a b
      have e1 : (R:ℝ)+1 ≤ dB b := by exact_mod_cast h1
      have e2 : (dA a:ℝ) ≤ R' := by exact_mod_cast not_lt.mp h2
      linarith
    · rw [abs_zero]; positivity
  · show ∑ b,E*Real.exp (-(μ/2)*d a b) ≤ E*S
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hrow a) hE
  · show ∑ a,E*Real.exp (-(μ/2)*d a b) ≤ E*S
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hcol b) hE

/-- **Face cut on columns**: `‖XE_{>R}‖≤Qe^{-μR/2}S` for a face-localized `X`. -/
theorem face_cut (X : Matrix α β ℝ) (dB : β → ℕ) (f : α → β → ℝ) {Q μ S : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 ≤ μ) (hS : 0 ≤ S) (hX : ∀ a b,|X a b| ≤ Q*Real.exp (-μ*f a b))
    (hf : ∀ a b,(dB b:ℝ) ≤ f a b)
    (hrow : ∀ a,∑ b,Real.exp (-(μ/2)*f a b) ≤ S) (hcol : ∀ b,∑ a,Real.exp (-(μ/2)*f a b) ≤ S)
    (R : ℕ) : ‖X*farM dB R‖ ≤ Q*Real.exp (-(μ/2)*R)*S := by
  set E := Q*Real.exp (-(μ/2)*R)
  have hE : 0 ≤ E := by positivity
  refine opn_entry _ (fun a b => E*Real.exp (-(μ/2)*f a b)) (by positivity) (fun a b => ?_) (fun a => ?_) (fun b => ?_)
  · show _ ≤ E*Real.exp (-(μ/2)*f a b)
    rw [farM_mul]
    split_ifs with h1
    · refine (hX a b).trans ?_
      rw [show E*Real.exp (-(μ/2)*f a b)=Q*(Real.exp (-(μ/2)*R)*Real.exp (-(μ/2)*f a b)) by ring]
      refine mul_le_mul_of_nonneg_left (exp_split hμ ?_) hQ
      have := hf a b
      have e1 : (R:ℝ)+1 ≤ dB b := by exact_mod_cast h1
      linarith
    · rw [abs_zero]; positivity
  · show ∑ b,E*Real.exp (-(μ/2)*f a b) ≤ E*S
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hrow a) hE
  · show ∑ a,E*Real.exp (-(μ/2)*f a b) ≤ E*S
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hcol b) hE

theorem farM_tr (dA : α → ℕ) (R : ℕ) : (farM dA R)ᵀ=farM dA R := by simp [farM,diagonal_transpose]

theorem opn_tr (A : Matrix α β ℝ) : ‖Aᵀ‖=‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial,Matrix.l2_opNorm_conjTranspose]

/-- **Face cut on rows**. -/
theorem face_cut_row (X : Matrix α β ℝ) (dA : α → ℕ) (f : α → β → ℝ) {Q μ S : ℝ}
    (hQ : 0 ≤ Q) (hμ : 0 ≤ μ) (hS : 0 ≤ S) (hX : ∀ a b,|X a b| ≤ Q*Real.exp (-μ*f a b))
    (hf : ∀ a b,(dA a:ℝ) ≤ f a b)
    (hrow : ∀ a,∑ b,Real.exp (-(μ/2)*f a b) ≤ S) (hcol : ∀ b,∑ a,Real.exp (-(μ/2)*f a b) ≤ S)
    (R : ℕ) : ‖farM dA R*X‖ ≤ Q*Real.exp (-(μ/2)*R)*S := by
  have h := face_cut Xᵀ dA (fun b a => f a b) hQ hμ hS (fun b a => hX a b) (fun b a => hf a b) hcol hrow R
  rw [← opn_tr,transpose_mul,farM_tr]
  exact h

theorem opn_of_en (A : Matrix α β ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ v,FiniteMin.en (A *ᵥ v) ≤ c*FiniteMin.en v) :
    ‖A‖ ≤ c := by
  apply EulerSum.op192 hc
  intro v
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (h v) 2
  rw [mul_pow,FiniteMin.en_sq,FiniteMin.en_sq] at h2
  simpa [dotProduct,mulVec,sq] using h2

theorem en_opn (A : Matrix α β ℝ) (v : β → ℝ) : FiniteMin.en (A *ᵥ v) ≤ ‖A‖*FiniteMin.en v := by
  have := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  simpa [FiniteMin.en] using this

end generic

section slab
open EulerSum Tensor
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem legOp_opn (X : Matrix J J ℝ) {j : ℕ} (i : Fin j) (W : Ten J j) : ‖legOp X i W‖ ≤ ‖X‖*‖W‖ :=
  norm_legOp_le X i (norm_nonneg _) (EulerSum.array192 le_rfl) W

theorem farP_eq (R : ℕ) : farP (n:=n) (M:=M) R=farM (fun z : J => faceDepth (jSite z)) R := rfl

/-- **Far and near columns** of a one-leg operator. -/
theorem legOp_split (D : Matrix J J ℝ) (R : ℕ) {j : ℕ} (i : Fin j) (W : Ten J j) :
    ‖legOp D i W‖ ≤ ‖D*farP R‖*‖W‖+‖D‖*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i W‖ := by
  have e : D=D*farP R+∑ l ∈ nearSet R,D*layerP l := by
    rw [← Matrix.mul_sum,← Matrix.mul_add,far_near_sum,Matrix.mul_one]
  have h : legOp D i W=legOp (D*farP R) i W+∑ l ∈ nearSet R,legOp D i (legOp (layerP l) i W) := by
    conv_lhs => rw [e]
    rw [legOp_add,legOp_sum,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [← legOp_mul]; rfl
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add (legOp_opn _ i W) ((norm_sum_le _ _).trans ?_))
  rw [mul_sum]
  exact sum_le_sum fun l _ => legOp_opn D i _

end slab

end

end SlabHeat3D
