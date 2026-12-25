import SlabHeat3D.M4AsympDeg

/-!
# M4, pr:dir-energy: the margin is uniform in the growing degree

The one-level absorption `level_absorb_full` needs `hsmall`. Its terms with `(7/4)^{j-1}4^j` carry the
factor `e=κ/n` of the weight correction, and `j\le2m_*(n)+4` grows with `n`. Since
`e^{C(m_*+1)^4}` is a coarse factor (`coarse_mStar_exp`), `j\,(κ/n)(7/4)^{j-1}4^j\le κn^{-1/2}` for every
such `j` eventually, and `hsmall` holds with a margin `ξ<\frac23m` as soon as the `j`-free terms
satisfy `4A_3+4c+2b_0k_1\le(\frac23m-ξ)/2` (`hsmall_eventually`).
-/

namespace SlabHeat3D
open Filter Topology

theorem seven_pow_le (J : ℕ) : (J:ℝ)*7^J ≤ Real.exp (3*J) := by
  have h1 : (J:ℝ) ≤ Real.exp J := by
    have := Real.add_one_le_exp (J:ℝ); linarith
  have h7 : (7:ℝ)^J ≤ Real.exp (2*J) := by
    have e7 : (7:ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1:ℝ)
      have h2 : Real.exp 2=Real.exp 1*Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have : (2.7:ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      nlinarith
    calc (7:ℝ)^J ≤ (Real.exp 2)^J := pow_le_pow_left₀ (by norm_num) e7 J
      _ = Real.exp (2*J) := by rw [← Real.exp_nat_mul]; ring_nf
  calc (J:ℝ)*7^J ≤ Real.exp J*Real.exp (2*J) := mul_le_mul h1 h7 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (3*J) := by rw [← Real.exp_add]; ring_nf

theorem deg_factor_le {j J : ℕ} (hj : j ≤ J) {e : ℝ} (he : 0 ≤ e) :
    j*(e*(7/4:ℝ)^(j-1))*4^j ≤ e*Real.exp (3*J) := by
  have a : (7/4:ℝ)^(j-1)*4^j ≤ 7^j := by
    rcases Nat.eq_zero_or_pos j with h|h
    · subst h; simp
    · have : (4:ℝ)^j=4*4^(j-1) := by rw [← pow_succ']; congr 1; omega
      rw [this, show (7:ℝ)^j=7*7^(j-1) by rw [← pow_succ']; congr 1; omega]
      have : (7/4:ℝ)^(j-1)*4^(j-1)=7^(j-1) := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (show (0:ℝ)<7 by norm_num) (j-1)]
  have b : (j:ℝ)*7^j ≤ J*7^J := by
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ 7 by norm_num) hj
    exact mul_le_mul (by exact_mod_cast hj) this (by positivity) (by positivity)
  calc j*(e*(7/4:ℝ)^(j-1))*4^j=e*(j*((7/4:ℝ)^(j-1)*4^j)) := by ring
    _ ≤ e*(j*7^j) := by gcongr
    _ ≤ e*(J*7^J) := by gcongr
    _ ≤ e*Real.exp (3*J) := by gcongr; exact seven_pow_le J

variable (nS : ℕ → ℕ)

/-- **`hsmall` holds eventually, uniformly in the degree.** -/
theorem hsmall_eventually (hn : Tendsto nS atTop atTop) {m ξ a3 c k1 b0 κ : ℝ} (hm : 0 ≤ m)
    (hb0 : 0 ≤ b0) (hk1 : 0 ≤ k1) (hκ : 0 ≤ κ) (hξ : ξ < m*(2/3))
    (hgap : 4*a3+4*c+2*b0*k1 ≤ (m*(2/3)-ξ)/2) :
    ∀ᶠ k in atTop,∀ j ≤ 2*mStar (nS k)+4,∀ A3 ≤ a3,
      m*(2/3)*j*(j*(κ/(nS k)*(7/4:ℝ)^(j-1))*4^j)+A3*(4*j)+c*(4*j)+
        2*b0*k1*j*(1+j*(κ/(nS k)*(7/4:ℝ)^(j-1))*4^j) ≤ (m*(2/3)-ξ)*j := by
  set g := m*(2/3)-ξ
  have hg : 0 < g := by simp only [g]; linarith
  set K := m*(2/3)+2*b0*k1
  have hK : 0 ≤ K := by positivity
  -- the coarse factor
  have hc := coarse_mStar_exp nS hn (C:=12) (by norm_num) (1/2) (by norm_num)
  -- `n^{-1/2}` is small
  have hsm : ∀ᶠ k in atTop,K*κ*(nS k:ℝ)^(-(1/2:ℝ)) ≤ g/2 := by
    have ht : Tendsto (fun k => (nS k:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp hn)
    have := (ht.const_mul (K*κ)).eventually (gt_mem_nhds (show (K*κ)*0<g/2 by simp; linarith))
    filter_upwards [this] with k hk
    exact hk.le
  filter_upwards [hc,hsm,hn.eventually (eventually_ge_atTop 1)] with k hk hk2 hk1 j hj A3 hA3
  have hn1 : (1:ℝ) ≤ nS k := by exact_mod_cast hk1
  have hn0 : (0:ℝ) < nS k := by linarith
  set N := (nS k:ℝ)
  set Ms := (mStar (nS k):ℝ)
  have hjJ := deg_factor_le hj (e:=κ/N) (by positivity)
  have hexp : Real.exp (3*((2*mStar (nS k)+4 : ℕ):ℝ)) ≤ Real.exp (12*(Ms+1)^4) := by
    apply Real.exp_le_exp.2
    push_cast
    have : 0 ≤ Ms := Nat.cast_nonneg _
    nlinarith [sq_nonneg (Ms+1),sq_nonneg ((Ms+1)^2),mul_nonneg this (sq_nonneg Ms)]
  rw [abs_of_pos (Real.exp_pos _)] at hk
  set X := j*(κ/N*(7/4:ℝ)^(j-1))*4^j
  have hX0 : 0 ≤ X := by positivity
  have hX : X ≤ κ*N^(-(1/2:ℝ)) := by
    have e1 : κ/N*N^(1/2:ℝ)=κ*N^(-(1/2:ℝ)) := by
      rw [Real.rpow_neg hn0.le,div_eq_mul_inv,mul_assoc]
      congr 1
      have hs : N^(1/2:ℝ)*N^(1/2:ℝ)=N := by rw [← Real.rpow_add hn0]; norm_num
      field_simp
      nlinarith [hs, Real.rpow_pos_of_pos hn0 (1/2:ℝ)]
    calc X ≤ κ/N*Real.exp (3*((2*mStar (nS k)+4 : ℕ):ℝ)) := hjJ
      _ ≤ κ/N*Real.exp (12*(Ms+1)^4) := by gcongr
      _ ≤ κ/N*N^(1/2:ℝ) := by gcongr
      _ = _ := e1
  have hKX : K*X ≤ g/2 := by
    calc K*X ≤ K*(κ*N^(-(1/2:ℝ))) := mul_le_mul_of_nonneg_left hX hK
      _ = K*κ*N^(-(1/2:ℝ)) := by ring
      _ ≤ g/2 := hk2
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have h4 : A3*(4*j) ≤ a3*(4*j) := mul_le_mul_of_nonneg_right hA3 (by positivity)
  have : m*(2/3)*j*X+a3*(4*j)+c*(4*j)+2*b0*k1*j*(1+X)=j*(K*X+(4*a3+4*c+2*b0*k1)) := by
    simp only [K]; ring
  have hfin : j*(K*X+(4*a3+4*c+2*b0*k1)) ≤ g*j := by
    have := add_le_add hKX hgap
    nlinarith
  simp only [g] at hfin
  show m*(2/3)*j*X+A3*(4*j)+c*(4*j)+2*b0*k1*j*(1+X) ≤ (m*(2/3)-ξ)*j
  linarith

end SlabHeat3D
