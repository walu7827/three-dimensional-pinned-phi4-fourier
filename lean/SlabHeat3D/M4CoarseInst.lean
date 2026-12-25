import SlabHeat3D.M4CoarseCount
import SlabHeat3D.M4GrP

/-!
# M4: the rise and insertion costs of the recursion are `e^{C(1+k^2u_*)}`

Inputs of `coarse_coarseB` at the scales of technical.tex (`B_*=k`, `T_*=e^{ku_*}`, `m≤C(1+k)`).
The rise cost `riseK=|nε|((2i+4)^2n^{-1}QR)^{1/2}≤(2i+4)(b_0QR)^{1/2}` with `b_0=nε^2`
(`riseK_le`), and the insertion cost `q=b_0pR` with `p≤e^{C(j+1)log(2+T_*)}` from `gr_P_cost`
(`insert_le`), are at most `e^{C(1+k^2u_*)}` once `b_0`, `R≤k+1`, `i,j≤C(1+k)` (`rise_cost_exp`,
`insert_cost_exp`).
-/

namespace SlabHeat3D
open Filter
noncomputable section

theorem half_le_cutU (n : ℕ) : (1:ℝ)/2 ≤ cutU n := by
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num); norm_num at this ⊢; linarith
  exact hl.trans (cutU_ge n)

/-- `1+k≤2(1+k^2u_*)`. -/
theorem one_add_k_le (n : ℕ) : 1+(cutDegree n:ℝ) ≤ 2*(1+(cutDegree n:ℝ)^2*cutU n) := by
  have hk := (Nat.cast_nonneg (α:=ℝ) (cutDegree n))
  have hu := half_le_cutU n
  rcases Nat.eq_zero_or_pos (cutDegree n) with h|h
  · rw [h]; norm_num
  · have k1 : (1:ℝ) ≤ cutDegree n := by exact_mod_cast h
    have : (cutDegree n:ℝ) ≤ (cutDegree n:ℝ)^2 := by nlinarith
    nlinarith

/-- `log(2+T_*)≤2(1+ku_*)` for `T_*=e^{ku_*}`. -/
theorem log_Tstar_le (n : ℕ) :
    Real.log (2+Real.exp ((cutDegree n:ℝ)*cutU n)) ≤ 2+(cutDegree n:ℝ)*cutU n := by
  have x0 : 0 ≤ (cutDegree n:ℝ)*cutU n := mul_nonneg (Nat.cast_nonneg _) (cutU_nonneg n)
  have e1 : 1 ≤ Real.exp ((cutDegree n:ℝ)*cutU n) := Real.one_le_exp x0
  have : 2+Real.exp ((cutDegree n:ℝ)*cutU n) ≤ Real.exp (2+(cutDegree n:ℝ)*cutU n) := by
    rw [Real.exp_add]
    have : (3:ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1:ℝ)
      have h2 : Real.exp 2 = Real.exp 1^2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith
    nlinarith
  rw [Real.log_le_iff_le_exp (by positivity)]; exact this

/-- **The rise cost**: `riseK≤(2i+4)(b_0QR)^{1/2}` with `b_0=nε^2`. -/
theorem riseK_le {n : ℕ} (hn : 0<n) {ν ε C R b : ℝ} (hQ : 0 ≤ riseQ ν C) (hR : 0 ≤ R)
    (hb : (n:ℝ)*ε^2 ≤ b) (i : ℕ) :
    riseK n ν ε C R i ≤ (2*(i:ℝ)+4)*Real.sqrt (b*riseQ ν C*R) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  unfold riseK
  have e : |(n:ℝ)*ε| *Real.sqrt (((((2*i+3:ℕ):ℝ)+1)^2*(n:ℝ)⁻¹*riseQ ν C)*R) =
      Real.sqrt (((2*(i:ℝ)+4))^2*(((n:ℝ)*ε^2)*riseQ ν C*R)) := by
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul (sq_nonneg _)]
    congr 1; push_cast; field_simp; ring
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hQ) hR

/-- **The rise cost is `e^{C(1+k^2u_*)}`** for `i≤C_2(1+k)`, `R≤k+1`. -/
theorem rise_cost_exp {n : ℕ} {Q b C2 R : ℝ} (hQ : 0 ≤ Q) (hb : 0 ≤ b) (hC2 : 0 ≤ C2)
    (hR0 : 0 ≤ R) (hR : R ≤ (cutDegree n:ℝ)+1) {i : ℕ} (hi : (i:ℝ) ≤ C2*(1+(cutDegree n:ℝ))) :
    (2*(i:ℝ)+4)*Real.sqrt (b*Q*R) ≤
      Real.exp ((2*(2*C2+4+b*Q))*(1+(cutDegree n:ℝ)^2*cutU n)) := by
  set k := (cutDegree n:ℝ)
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  have a1 : 2*(i:ℝ)+4 ≤ Real.exp ((2*C2+4)*(1+k)) := by
    have : 2*(i:ℝ)+4 ≤ (2*C2+4)*(1+k) := by nlinarith
    linarith [Real.add_one_le_exp ((2*C2+4)*(1+k))]
  have a2 : Real.sqrt (b*Q*R) ≤ Real.exp (b*Q*(1+k)) := by
    have : b*Q*R ≤ b*Q*(1+k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h1 : Real.sqrt (b*Q*R) ≤ 1+b*Q*R := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [show 0 ≤ b*Q*R by positivity]
    linarith [Real.add_one_le_exp (b*Q*(1+k))]
  have h := mul_le_mul a1 a2 (Real.sqrt_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have := one_add_k_le n
  have c0 : 0 ≤ 2*C2+4+b*Q := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this c0]

/-- `(1+k)(2+ku_*)≤8(1+k^2u_*)`. -/
theorem k_logT_le (n : ℕ) :
    (1+(cutDegree n:ℝ))*(2+(cutDegree n:ℝ)*cutU n) ≤ 8*(1+(cutDegree n:ℝ)^2*cutU n) := by
  have hk := (Nat.cast_nonneg (α:=ℝ) (cutDegree n))
  have hu := cutU_nonneg n
  have h1 := one_add_k_le n
  have h2 : (cutDegree n:ℝ)*cutU n ≤ 1+(cutDegree n:ℝ)^2*cutU n := by
    rcases Nat.eq_zero_or_pos (cutDegree n) with h|h
    · rw [h]; norm_num
    · have k1 : (1:ℝ) ≤ cutDegree n := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right (show (cutDegree n:ℝ) ≤ (cutDegree n:ℝ)^2 by nlinarith) hu]
  have e : (1+(cutDegree n:ℝ))*(2+(cutDegree n:ℝ)*cutU n) =
      2+(cutDegree n:ℝ)*cutU n+2*(cutDegree n:ℝ)+(cutDegree n:ℝ)^2*cutU n := by ring
  rw [e]; nlinarith

/-- **The insertion cost is `e^{C(1+k^2u_*)}`**: `q=b_0pR` with `‖𝒫_j‖≤p≤e^{C_p(j+1)log(2+T_*)}`,
`j+1≤C_3(1+k)`, `R≤k+1`, `0≤b_0≤b`. -/
theorem insert_cost_exp {n j : ℕ} {b0 b p R Cp C3 : ℝ} (hb0 : 0 ≤ b0) (hb : b0 ≤ b) (hp0 : 0 ≤ p)
    (hCp : 0 ≤ Cp) (hC3 : 0 ≤ C3) (hR0 : 0 ≤ R) (hR : R ≤ (cutDegree n:ℝ)+1)
    (hp : p ≤ Real.exp (Cp*((j:ℝ)+1)*Real.log (2+Real.exp ((cutDegree n:ℝ)*cutU n))))
    (hj : (j:ℝ)+1 ≤ C3*(1+(cutDegree n:ℝ))) :
    b0*p*R ≤ Real.exp ((8*Cp*C3+2*b)*(1+(cutDegree n:ℝ)^2*cutU n)) := by
  set k := (cutDegree n:ℝ)
  set u := cutU n
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  have u0 : 0 ≤ u := cutU_nonneg n
  have b0' : 0 ≤ b := hb0.trans hb
  have lT := log_Tstar_le n
  have lT0 : 0 ≤ Real.log (2+Real.exp (k*u)) := Real.log_nonneg (by linarith [Real.exp_pos (k*u)])
  have p1 : p ≤ Real.exp ((8*Cp*C3)*(1+k^2*u)) := by
    refine hp.trans (Real.exp_le_exp.2 ?_)
    have j0 : (0:ℝ) ≤ (j:ℝ)+1 := by positivity
    have a : ((j:ℝ)+1)*Real.log (2+Real.exp (k*u)) ≤ (C3*(1+k))*(2+k*u) :=
      mul_le_mul hj lT lT0 (by positivity)
    have c := k_logT_le n
    have : Cp*((j:ℝ)+1)*Real.log (2+Real.exp (k*u)) ≤ Cp*(C3*(8*(1+k^2*u))) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (a.trans ?_) hCp
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left c hC3
    linarith
  have bR : b0*R ≤ Real.exp ((2*b)*(1+k^2*u)) := by
    have h1 : b0*R ≤ b*(1+k) := mul_le_mul hb (by linarith) hR0 b0'
    have h2 : b*(1+k) ≤ (2*b)*(1+k^2*u) := by
      have := one_add_k_le n; nlinarith [mul_le_mul_of_nonneg_left this b0']
    linarith [Real.add_one_le_exp ((2*b)*(1+k^2*u))]
  have e : b0*p*R = (b0*R)*p := by ring
  rw [e]
  have h := mul_le_mul bR p1 hp0 (Real.exp_pos _).le
  rw [← Real.exp_add] at h
  exact h.trans (le_of_eq (by ring_nf))

end
end SlabHeat3D
