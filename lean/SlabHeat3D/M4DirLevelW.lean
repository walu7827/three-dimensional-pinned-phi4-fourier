import SlabHeat3D.M4DirLevelRetC
import SlabHeat3D.M4Ret2FrzSym

/-!
# M4, pr:dir-energy: the three weights of one level

For `S_w=1+τ(A-C_nH_b+δ_bX)` with `H_b`, `X` symmetric, put `S_s=\frac12(S_w+S_w^T)` (the energy weight),
`S_0=S_s+τC_nH_b` and `S_{00}=\frac12((1+τA)+(1+τA)^T)`. Then `S_0-S_{00}=τδ_bX` and
`S_s-S_0=-τC_nH_b` (`level_weights_alg`); with `H_b=\sum_lc_l\mathrm{faceHM}_l` the latter is a face form
(`level_weights_face`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype J] in
theorem level_weights_alg {A Hb X : Matrix J J ℝ} (hH : Hbᵀ=Hb) (hX : Xᵀ=X) (τ Cn δb : ℝ) :
    let Sw := 1+τ • (A-Cn • Hb+δb • X)
    let Ss := (1/2:ℝ) • (Sw+Swᵀ)
    let S0 := Ss+(τ*Cn) • Hb
    let S00 := (1/2:ℝ) • ((1+τ • A)+(1+τ • A)ᵀ)
    S0-S00=(τ*δb) • X ∧ Ss-S0=-((τ*Cn) • Hb) := by
  intro Sw Ss S0 S00
  constructor
  · simp only [S0,S00,Ss,Sw,transpose_add,transpose_one,transpose_smul,transpose_sub,hH,hX]
    ext a b
    simp only [add_apply,sub_apply,smul_apply,smul_eq_mul,one_apply,transpose_apply]
    ring
  · simp only [S0]; abel

omit [Fintype J] [DecidableEq J] in
theorem level_weights_face {Hb : Matrix J J ℝ} (F : ℕ → Matrix J J ℝ) {N : ℕ} {cb : ℕ → ℝ}
    (hHf : Hb=∑ l ∈ range N,cb l • F l) (κ : ℝ) :
    -(κ • Hb)=∑ l ∈ range N,(-(κ*cb l)) • F l := by
  rw [hHf,smul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [smul_smul,neg_smul]

end
end SlabHeat3D
