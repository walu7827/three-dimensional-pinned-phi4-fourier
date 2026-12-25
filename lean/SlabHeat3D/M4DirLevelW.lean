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

/-- **The column sums of `U^2` are bounded**: `\sum_l|(U^2)_{lu}|\le ν^2+3e_0/ν^2+12` for `ε\le e_0`
(`hartree_row`, symmetry of `U^2`). -/
theorem root_sq_col {n M : ℕ} [NeZero M] {ν ε e0 : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) (he : ε ≤ e0)
    (u : Site n M) :
    ∑ l,|(hartreeEnergyRoot n M hν zero_le_one hε hs*hartreeEnergyRoot n M hν zero_le_one hε hs) l u| ≤
      ν^2+3*e0*(1/ν^2)+12 := by
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set v := hartreeProfile n M hν zero_le_one hε hs
  have hU : Uᵀ=U := hroot_symm hν zero_le_one hε hs
  have hK : U*U=hartreeMatrix ν 1 ε v := physical_energy_root_square hν zero_le_one hε hs
  have hvb : ∀ l,0<v l ∧ v l ≤ 1/ν^2 := (physical_hartree_self_consistent (n:=n) (M:=M) hν zero_le_one hε hs).1
  have hsym : ∀ l,(U*U) l u=(U*U) u l := fun l => by
    rw [← transpose_apply (U*U) u l,transpose_mul,hU]
  simp only [hsym]
  rw [hK]
  refine (hartree_row ν 1 ε zero_le_one v u).trans ?_
  rw [abs_of_pos (by have := (hvb u).1; positivity)]
  have : 3*ε*v u ≤ 3*e0*(1/ν^2) :=
    mul_le_mul (by linarith) (hvb u).2 (le_of_lt (hvb u).1) (by linarith)
  linarith

end
end SlabHeat3D
