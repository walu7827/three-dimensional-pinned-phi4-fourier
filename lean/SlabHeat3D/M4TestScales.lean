import SlabHeat3D.M4TestParams
import SlabHeat3D.M4TstarData
import SlabHeat3D.M4DescTestNegl

/-!
# M4: the scales of the growing-degree test

With `k` the cut degree and `u=\log(2+k)`: the last level is linear in `k`
(`m\le34(1+k)`, `mTest_lin`); `\log(2+T_*)\le2+ku` (`log_two_add_Tst`); the long window
`(m+2P_*+3)(B+2)` of the test is at most `225(1+k^9u^2)` (`window_poly`); and
`(1+k)(2+ku)\le6(1+k^2u)` (`lin_log_poly`). These turn the decay constant
`e^{c(1+T/n)}` of the long window and the insertion bound `e^{C(j+1)\log(2+T_*)}` into
`e^{C(1+k^9u^2)}` and `e^{C(1+k^2u)}`.
-/

namespace SlabHeat3D
open Filter

/-- **`m\le34(1+k)`.** -/
theorem mTest_lin (n : ℕ) : (mTest n:ℝ) ≤ 34*(1+(cutDegree n:ℝ)) := by
  have hk : (0:ℝ) ≤ cutDegree n := Nat.cast_nonneg _
  have h1 : (hStar n:ℝ) ≤ penN n+1 := by exact_mod_cast hStar_le n
  have h2 := penN_le n
  have h3 : Real.log ((cutDegree n:ℝ)+1) ≤ cutDegree n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < (cutDegree n:ℝ)+1); linarith
  have e : (mTest n:ℝ)=cutDegree n+hStar n := by unfold mTest; push_cast; ring
  rw [e]; linarith

/-- **`\log(2+T_*)\le2+ku`.** -/
theorem log_two_add_Tst (n : ℕ) : Real.log (2+Tst n) ≤ 2+(cutDegree n:ℝ)*cutU n := by
  have hT : 1 ≤ Tst n := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (cutU_nonneg n))
  rw [Real.log_le_iff_le_exp (by linarith),Real.exp_add]
  have e2 : (7:ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    have h : Real.exp 2=Real.exp 1*Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  unfold Tst at hT ⊢
  nlinarith

theorem cutU_ge_one {n : ℕ} (hK : 1 ≤ (cutDegree n:ℝ)) : 1 ≤ cutU n := by
  unfold cutU
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; linarith

/-- **The long window**: `(m+2P+3)(k+2)\le225(1+k^9u^2)`. -/
theorem window_poly {K u m P : ℝ} (hK : 1 ≤ K) (hu : 1 ≤ u) (hm : m ≤ 34*(1+K)) (hP : P ≤ K^8*u^2+1) :
    (m+2*P+3)*(K+2) ≤ 225*(1+K^9*u^2) := by
  have hK0 : 0 ≤ K := by linarith
  have k2 : K ≤ K^9*u^2 := by
    have a : K ≤ K^9 := by
      calc K=K^1 := (pow_one K).symm
        _ ≤ K^9 := pow_le_pow_right₀ hK (by norm_num)
    have b : 1 ≤ u^2 := by nlinarith
    nlinarith [pow_nonneg hK0 9]
  have k3 : K^2 ≤ K^9*u^2 := by
    have a : K^2 ≤ K^9 := pow_le_pow_right₀ hK (by norm_num)
    have b : 1 ≤ u^2 := by nlinarith
    nlinarith [pow_nonneg hK0 9]
  have k4 : K^8*u^2 ≤ K^9*u^2 := by
    have a : K^8 ≤ K^9 := pow_le_pow_right₀ hK (by norm_num)
    nlinarith [sq_nonneg u]
  have hP0 : P+0 ≤ K^8*u^2+1 := by linarith
  have h2 : 0 ≤ K+2 := by linarith
  have e1 : (m+2*P+3)*(K+2) ≤ (34*(1+K)+2*(K^8*u^2+1)+3)*(K+2) :=
    mul_le_mul_of_nonneg_right (by linarith) h2
  have e2 : (34*(1+K)+2*(K^8*u^2+1)+3)*(K+2)=78+107*K+34*K^2+4*(K^8*u^2)+2*(K^8*u^2*K) := by ring
  have e3 : K^8*u^2*K=K^9*u^2 := by ring
  rw [e2,e3] at e1
  nlinarith

/-- **`(1+k)(2+ku)\le6(1+k^2u)`.** -/
theorem lin_log_poly {K u : ℝ} (hK : 1 ≤ K) (hu : 1 ≤ u) : (1+K)*(2+K*u) ≤ 6*(1+K^2*u) := by
  have hK0 : 0 ≤ K := by linarith
  have a : K ≤ K^2*u := by nlinarith
  have b : K*u ≤ K^2*u := by nlinarith
  nlinarith

end SlabHeat3D
