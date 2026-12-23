import SlabHeat3D.M4GrLoc

/-!
# M4: the lower bound of the loss multiplier on tensors

growing.tex, le:gr-loc: "By Lemma le:lambda there are `0<c<C` with
`cj‖Z‖²≤⟨Z,Λ_{[j]}Z⟩≤Cj‖Z‖²`." The lower bound: `λ` attains its positive minimum
(`minimum_loss208`), and on the periodic eigenbasis `⟨Z,Λ_{[j]}Z⟩=∑_α(∑_iλ(α_i))|c_α|²`
(`inner_Lam`) with `∑_α|c_α|²=‖Z‖²` (`tparseval`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- `jλ_{\min}‖Z‖²≤⟨Z,Λ_{[j]}Z⟩` for any `λ_{\min}≤λ`. -/
theorem inner_Lam_ge {ν : ℝ} (p : 0<ν) {lam : ℝ} (hlam : ∀ k,lam ≤ loss208 ν k) {j : ℕ} (Z : Ten J j) :
    j*lam*‖Z‖^2 ≤ inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) := by
  rw [inner_Lam p,tparseval pe_orth pe_compl,mul_sum]
  refine sum_le_sum fun α _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc (j:ℝ)*lam=∑ _i : Fin j,lam := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => hlam _

/-- **The positive lower bound**: `∃c>0, cj‖Z‖²≤⟨Z,Λ_{[j]}Z⟩`. -/
theorem lam_lower {ν : ℝ} (p : 0<ν) : ∃ c : ℝ,0<c ∧ ∀ (n M : ℕ) [NeZero M] {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),
    c*j*‖Z‖^2 ≤ inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) := by
  obtain ⟨x,hx,hm⟩ := minimum_loss208 (ν:=ν) p
  refine ⟨loss208 ν x,hx,fun n M _ j Z => ?_⟩
  have := inner_Lam_ge (n:=n) (M:=M) p hm Z
  linarith

end

end SlabHeat3D
