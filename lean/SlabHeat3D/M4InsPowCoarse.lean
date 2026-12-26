import SlabHeat3D.M4SrcNegl

/-!
# M4: the insertion powers of the test are coarse

The descent and insertion errors (`negl_descE`, `negl_insSumS`) carry `l(1+(2i+6)s_a)^l` with
`l\le P_*=\lceil k^8u_*^2\rceil`, `i\le C(1+k)` and `s_a\le T_*^{C_0}=e^{C_0ku_*}`. A base
`1\le X\le e^{D(1+k+ku_*)}` gives `P_*X^{P_*}\le e^{C(1+k^{11}u_*^3)}`, coarse (`coarse_PX`): the
exponent is `P_*\log X\lesssim k^9u_*^3`, below the coarse scale. Hence `coarse_insW`.
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum

variable {nS : ℕ → ℕ}

theorem coarse_PX (hn : Tendsto nS atTop atTop) {D : ℝ} (hD : 0 ≤ D) {XS : ℕ → ℝ}
    (hX : ∀ᶠ k in atTop,1 ≤ XS k ∧ XS k ≤ Real.exp (D*(1+(cutDegree (nS k):ℝ)+(cutDegree (nS k):ℝ)*cutU (nS k)))) :
    Coarse nS (fun k => (Pstar (nS k):ℝ)*XS k^(Pstar (nS k))) := by
  refine coarse_of_le_exp hn (C:=24+24*D) (by positivity) ?_
  filter_upwards [hX] with k hk
  obtain ⟨hX1,hXe⟩ := hk
  set P := Pstar (nS k)
  set K := (cutDegree (nS k):ℝ)
  set u := cutU (nS k)
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hu : 1/2 ≤ u := by have := cutU_ge (nS k); have := Real.log_two_gt_d9; linarith
  have hXP : XS k^P ≤ Real.exp (P*(D*(1+K+K*u))) := by
    calc XS k^P ≤ (Real.exp (D*(1+K+K*u)))^P := pow_le_pow_left₀ (by linarith) hXe P
      _ = _ := by rw [← Real.exp_nat_mul]
  have hP : (P:ℝ) ≤ Real.exp P := by have := Real.add_one_le_exp (P:ℝ); linarith
  have hPle : (P:ℝ) ≤ K^8*u^2+1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ K^8*u^2 by positivity)
    simp only [P,Pstar]; linarith
  have h8 : K^8 ≤ K^11 := kpow_le _ (by norm_num) (by norm_num)
  have h9 : K^9 ≤ K^11 := kpow_le _ (by norm_num) (by norm_num)
  have h1 : K ≤ K^11 := by simpa using kpow_le (cutDegree (nS k)) (a:=1) (b:=11) (by norm_num) (by norm_num)
  have hu2 : u^2 ≤ 2*u^3 := by nlinarith [sq_nonneg u]
  have hu3 : (1:ℝ)/8 ≤ u^3 := by nlinarith [sq_nonneg u]
  have hku := ku_le (nS k)
  have hu0 : 0 ≤ u := by linarith
  have a5 : 0 ≤ K^11*u^3 := by positivity
  have hb : (P:ℝ)*(1+D*(1+K+K*u)) ≤ (24+24*D)*(1+K^11*u^3) := by
    have a1 : K^8*u^2 ≤ 2*(K^11*u^3) := by
      calc K^8*u^2 ≤ K^11*(2*u^3) := mul_le_mul h8 hu2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have a2 : K^8*u^2*K ≤ 2*(K^11*u^3) := by
      have : K^8*u^2*K=K^9*u^2 := by ring
      rw [this]
      calc K^9*u^2 ≤ K^11*(2*u^3) := mul_le_mul h9 hu2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have a3 : K^8*u^2*(K*u) ≤ K^11*u^3 := by
      have : K^8*u^2*(K*u)=K^9*u^3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h9 (by positivity)
    have a6 : K ≤ 8*(K^11*u^3) := by nlinarith
    have a4 : (P:ℝ)*(1+D*(1+K+K*u)) ≤ (K^8*u^2+1)*(1+D*(1+K+K*u)) :=
      mul_le_mul_of_nonneg_right hPle (by positivity)
    have e : (K^8*u^2+1)*(1+D*(1+K+K*u))=K^8*u^2+D*(K^8*u^2)+D*(K^8*u^2*K)+D*(K^8*u^2*(K*u))+1+D+D*K+D*(K*u) := by ring
    have b1 := mul_le_mul_of_nonneg_left a1 hD
    have b2 := mul_le_mul_of_nonneg_left a2 hD
    have b3 := mul_le_mul_of_nonneg_left a3 hD
    have b4 := mul_le_mul_of_nonneg_left a6 hD
    have b5 := mul_le_mul_of_nonneg_left hku hD
    rw [e] at a4
    nlinarith
  have hpos : 0 ≤ (P:ℝ)*XS k^P := by positivity
  rw [abs_of_nonneg hpos]
  calc (P:ℝ)*XS k^P ≤ Real.exp P*Real.exp (P*(D*(1+K+K*u))) := mul_le_mul hP hXP (by positivity) (Real.exp_pos _).le
    _ = Real.exp (P*(1+D*(1+K+K*u))) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 hb

/-- **The insertion powers are coarse**: for `l\le P_*`, `i\le C_2(1+k)`, `0\le s_a\le e^{C_0ku_*}`. -/
theorem coarse_insW (hn : Tendsto nS atTop atTop) (iS lS : ℕ → ℕ) {C0 C2 : ℝ} (hC0 : 0 ≤ C0) (hC2 : 0 ≤ C2)
    {SaS : ℕ → ℝ} (hSa0 : ∀ k,0 ≤ SaS k)
    (hSa : ∀ᶠ k in atTop,SaS k ≤ Real.exp (C0*((cutDegree (nS k):ℝ)*cutU (nS k))))
    (hi : ∀ᶠ k in atTop,(iS k:ℝ) ≤ C2*(1+(cutDegree (nS k):ℝ))) (hl : ∀ᶠ k in atTop,lS k ≤ Pstar (nS k)) :
    Coarse nS (fun k => (lS k:ℝ)*(1+((2*iS k+3+3:ℕ):ℝ)*SaS k)^(lS k)) := by
  set D := 2*C2+7+C0
  have hD : 0 ≤ D := by positivity
  refine (coarse_PX hn hD (XS:=fun k => 1+((2*iS k+3+3:ℕ):ℝ)*SaS k) ?_).mono ?_
  · filter_upwards [hSa,hi] with k h1 h2
    set K := (cutDegree (nS k):ℝ)
    set u := cutU (nS k)
    have hK0 : 0 ≤ K := Nat.cast_nonneg _
    have hu0 : 0 ≤ u := cutU_nonneg _
    refine ⟨by have := hSa0 k; have : (0:ℝ) ≤ ((2*iS k+3+3:ℕ):ℝ) := Nat.cast_nonneg _; nlinarith,?_⟩
    have hE : 1 ≤ Real.exp (C0*(K*u)) := Real.one_le_exp (by positivity)
    have hd : ((2*iS k+3+3:ℕ):ℝ) ≤ (2*C2+6)*(1+K) := by push_cast; nlinarith
    have hX : 1+((2*iS k+3+3:ℕ):ℝ)*SaS k ≤ (2*C2+7)*(1+K)*Real.exp (C0*(K*u)) := by
      have := mul_le_mul hd h1 (hSa0 k) (by positivity)
      nlinarith
    have hlin : (2*C2+7)*(1+K) ≤ Real.exp ((2*C2+7)*(1+K)) := by
      have := Real.add_one_le_exp ((2*C2+7)*(1+K)); linarith
    calc 1+((2*iS k+3+3:ℕ):ℝ)*SaS k ≤ Real.exp ((2*C2+7)*(1+K))*Real.exp (C0*(K*u)) :=
          hX.trans (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le)
      _ = Real.exp ((2*C2+7)*(1+K)+C0*(K*u)) := by rw [← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by
          have a1 : 0 ≤ C0*(1+K) := by positivity
          have a2 : 0 ≤ (2*C2+7)*(K*u) := by positivity
          have e : D*(1+K+K*u)=(2*C2+7)*(1+K)+C0*(1+K)+(2*C2+7)*(K*u)+C0*(K*u) := by simp only [D]; ring
          rw [e]; linarith)
  · filter_upwards [hl] with k hk
    have hX1 : 1 ≤ 1+((2*iS k+3+3:ℕ):ℝ)*SaS k := by
      have := hSa0 k; have : (0:ℝ) ≤ ((2*iS k+3+3:ℕ):ℝ) := Nat.cast_nonneg _; nlinarith
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact mul_le_mul (by exact_mod_cast hk) (pow_le_pow_right₀ hX1 hk) (by positivity) (by positivity)

end SlabHeat3D
