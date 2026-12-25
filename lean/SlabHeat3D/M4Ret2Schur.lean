import SlabHeat3D.M4Ret2Leg
import SlabHeat3D.M4GrShiftLayer
import SlabHeat3D.M4Ret2FrzS
import SlabHeat3D.M4Ret2Face

/-!
# M4, le:dir-return second line: a weight change inside the kernel costs its maximal entry

directional.tex, proof of le:dir-return: "after inserting one output `S` between physical columns
the integrable maximal entry `Cϱ(t)` persists". For the entrywise cube,
`L^{∘3}-L'^{∘3}=(L-L')∘(L∘L+L∘L'+L'∘L')`; by the Schur test, with row and column square sums
`\le‖L‖^2`, `‖L^{∘3}-L'^{∘3}‖\le\frac32\,m\,(‖L‖^2+‖L'‖^2)` when every entry of `L-L'` is at most `m`
(`cube_diff_entry`). Only one factor is an entry, so a decaying maximal entry of the weight change
makes its cost integrable in time instead of proportional to the cut `T`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

theorem row_sq_le (L : Matrix I I ℝ) (x : I) : ∑ y,L x y^2 ≤ ‖L‖^2 := by
  have := col_sq_le Lᵀ x
  rwa [opn_tr] at this

/-- **The entrywise cube difference by the maximal entry of the difference.** -/
theorem cube_diff_entry (L L' : Matrix I I ℝ) {m : ℝ} (hm : ∀ x y,|(L-L') x y| ≤ m) :
    ‖cubeM L-cubeM L'‖ ≤ (3/2)*m*(‖L‖^2+‖L'‖^2) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm (Classical.arbitrary _) (Classical.arbitrary _))
  set N := cubeM L-cubeM L'
  have hN : ∀ x y,|N x y| ≤ (3/2)*m*(L x y^2+L' x y^2) := by
    intro x y
    have e : N x y=(L-L') x y*(L x y*L x y+L x y*L' x y+L' x y*L' x y) := by
      simp only [N,cube_sub,hadamard_apply,add_apply]
    rw [e,abs_mul]
    have h1 : |L x y*L x y+L x y*L' x y+L' x y*L' x y| ≤ (3/2)*(L x y^2+L' x y^2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (L x y-L' x y),sq_nonneg (L x y+L' x y)]
    calc |(L-L') x y| * |L x y*L x y+L x y*L' x y+L' x y*L' x y| ≤ m*((3/2)*(L x y^2+L' x y^2)) :=
          mul_le_mul (hm x y) h1 (abs_nonneg _) hm0
      _ = _ := by ring
  set R := (3/2)*m*(‖L‖^2+‖L'‖^2)
  have hR : 0 ≤ R := by positivity
  have hrow : ∀ x,∑ y,|N x y| ≤ R := by
    intro x
    calc ∑ y,|N x y| ≤ ∑ y,(3/2)*m*(L x y^2+L' x y^2) := sum_le_sum fun y _ => hN x y
      _ = (3/2)*m*(∑ y,L x y^2+∑ y,L' x y^2) := by rw [← mul_sum,sum_add_distrib]
      _ ≤ R := mul_le_mul_of_nonneg_left (add_le_add (row_sq_le L x) (row_sq_le L' x)) (by positivity)
  have hcol : ∀ y,∑ x,|N x y| ≤ R := by
    intro y
    calc ∑ x,|N x y| ≤ ∑ x,(3/2)*m*(L x y^2+L' x y^2) := sum_le_sum fun x _ => hN x y
      _ = (3/2)*m*(∑ x,L x y^2+∑ x,L' x y^2) := by rw [← mul_sum,sum_add_distrib]
      _ ≤ R := mul_le_mul_of_nonneg_left (add_le_add (col_sq_le L y) (col_sq_le L' y)) (by positivity)
  refine mat_norm_of_vec N hR fun v => ?_
  have := schur_rc N hR hrow hcol v
  calc ∑ x,(N *ᵥ v) x^2=∑ c,(∑ s,N c s*v s)^2 := rfl
    _ ≤ R*R*∑ c,v c^2 := this
    _ = R^2*∑ x,v x^2 := by ring

local notation "J" => SlabCoord I

/-- **Changing the weight inside the kernel, by the maximal entry of the change** (cf. `retW_wdiff`,
which pays `‖S-S_1‖` in operator norm): if every entry of `\mathrm{line}_A((S-S_1)E)` is at most `m`,
`‖K(SE)E^T-K(S_1E)E^T‖\le3m(a^2σ)^2`. -/
theorem retW_wdiff_entry {A : Matrix I I ℝ} {S S₁ E : Matrix J J ℝ} {a σ m : ℝ} (hσ : 0 ≤ σ)
    (hA : ‖A‖ ≤ a) (hS : ‖S‖ ≤ σ) (hS₁ : ‖S₁‖ ≤ σ) (hE : ‖E‖ ≤ 1)
    (hm : ∀ x y,|lineM A ((S-S₁)*E) x y| ≤ m) :
    ‖kerM A (S*E)*Eᵀ-kerM A (S₁*E)*Eᵀ‖ ≤ 3*m*(a^2*σ)^2 := by
  have hX : ‖S*E‖ ≤ σ := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hS hE (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hY : ‖S₁*E‖ ≤ σ := (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hS₁ hE (norm_nonneg _) hσ).trans_eq (mul_one _))
  have hL : ‖lineM A (S*E)‖ ≤ a^2*σ := (line_norm _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) hX (norm_nonneg _) (by positivity))
  have hL' : ‖lineM A (S₁*E)‖ ≤ a^2*σ := (line_norm _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) hY (norm_nonneg _) (by positivity))
  have hd : ∀ x y,|(lineM A (S*E)-lineM A (S₁*E)) x y| ≤ m := by
    intro x y; rw [lineM_sub,← Matrix.sub_mul]; exact hm x y
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hd (Classical.arbitrary _) (Classical.arbitrary _))
  rw [← Matrix.sub_mul]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [opn_tr]
  refine (mul_le_of_le_one_right (norm_nonneg _) hE).trans ?_
  rw [ker_sub]
  refine (sandwich_norm _).trans ((cube_diff_entry _ _ hd).trans ?_)
  have q : 0 ≤ a^2*σ := by positivity
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hL 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hL' 2
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : (0:ℝ) ≤ (3/2)*m)]

end
end SlabHeat3D
