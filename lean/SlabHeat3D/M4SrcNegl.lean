import SlabHeat3D.M4TestParams
import SlabHeat3D.M4EndNegl

/-!
# M4: the remainder of the source work is negligible

`src_slab_S` bounds the weighted source work by `Xχ(r)^2` plus
`2|χ(r)|‖G‖|b_0|w_SK(13/12)(1+nr)^{12/13}(L_χ/n+\sum_{m<P}(4s_a)^{m+1}e^{b_0r}C_χb_0/n)` plus the
weight-switch term. Along the test sequence `P=P_*`, `s_a\le T_*^{C_0}=e^{C_0ku_*}` and `r\le B_*=k`.
The insertion geometric sum is `\le e^{P_*(3+C_0ku_*)}\le e^{C(1+k^{11}u_*^3)}`, coarse
(`coarse_insGeom`; the paper's `P_*\log T_*^{C_0}=C_0k^9u_*^3` is below the coarse scale `k^{11}u_*^3`).
The factor `(1+nr)^{12/13}/n\le2k\,n^{-1/13}` makes the rest negligible (`negl_srcRemB`).
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum

variable {nS : ℕ → ℕ}

theorem kpow_le (k : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : (k:ℝ)^a ≤ (k:ℝ)^b := by
  rcases Nat.eq_zero_or_pos k with h|h
  · subst h; simp [zero_pow (by omega : a ≠ 0),zero_pow (by omega : b ≠ 0)]
  · exact pow_le_pow_right₀ (by exact_mod_cast h) hab

/-- **The insertion geometric sum is coarse.** -/
theorem coarse_insGeom (hn : Tendsto nS atTop atTop) {C0 : ℝ} (hC0 : 0 ≤ C0) {AS : ℕ → ℝ} (hA0 : ∀ k,0 ≤ AS k)
    (hA : ∀ᶠ k in atTop,AS k ≤ Real.exp (C0*((cutDegree (nS k):ℝ)*cutU (nS k)))) :
    Coarse nS (fun k => ∑ m ∈ range (Pstar (nS k)),(4*AS k)^(m+1)) := by
  refine coarse_of_le_exp hn (C:=12+12*C0) (by positivity) ?_
  filter_upwards [hA] with k hk
  set P := Pstar (nS k)
  set K := (cutDegree (nS k):ℝ)
  set u := cutU (nS k)
  set X := 4*AS k+1
  have hX1 : 1 ≤ X := by have := hA0 k; simp only [X]; linarith
  have hsum : ∑ m ∈ range P,(4*AS k)^(m+1) ≤ P*X^P := by
    have : ∀ m ∈ range P,(4*AS k)^(m+1) ≤ X^P := fun m hm => by
      have hm' : m+1 ≤ P := mem_range.1 hm
      calc (4*AS k)^(m+1) ≤ X^(m+1) := pow_le_pow_left₀ (by have := hA0 k; positivity) (by simp only [X]; linarith) _
        _ ≤ X^P := pow_le_pow_right₀ hX1 hm'
    calc ∑ m ∈ range P,(4*AS k)^(m+1) ≤ ∑ m ∈ range P,X^P := sum_le_sum this
      _ = P*X^P := by rw [sum_const,card_range,nsmul_eq_mul]
  have hE : 1 ≤ Real.exp (C0*(K*u)) := Real.one_le_exp (by have := cutU_nonneg (nS k); positivity)
  have hXe : X ≤ Real.exp (2+C0*(K*u)) := by
    calc X ≤ 5*Real.exp (C0*(K*u)) := by simp only [X]; linarith
      _ ≤ Real.exp 2*Real.exp (C0*(K*u)) := by
          have : (5:ℝ) ≤ Real.exp 2 := by
            have e : Real.exp 2=Real.exp 1*Real.exp 1 := by rw [← Real.exp_add]; norm_num
            have := Real.exp_one_gt_d9
            rw [e]; nlinarith
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]
  have hXP : X^P ≤ Real.exp (P*(2+C0*(K*u))) := by
    calc X^P ≤ (Real.exp (2+C0*(K*u)))^P := pow_le_pow_left₀ (by linarith) hXe P
      _ = _ := by rw [← Real.exp_nat_mul]
  have hP : (P:ℝ) ≤ Real.exp P := by have := Real.add_one_le_exp (P:ℝ); linarith
  have hPle : (P:ℝ) ≤ K^8*u^2+1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ K^8*u^2 by positivity)
    simp only [P,Pstar]; linarith
  have hu : 1/2 ≤ u := by
    have := cutU_ge (nS k)
    have := Real.log_two_gt_d9
    linarith
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have h8 : K^8 ≤ K^11 := kpow_le _ (by norm_num) (by norm_num)
  have h9 : K^9 ≤ K^11 := kpow_le _ (by norm_num) (by norm_num)
  have hu2 : u^2 ≤ 2*u^3 := by nlinarith [sq_nonneg u]
  have hku := ku_le (nS k)
  have hb : (P:ℝ)*(3+C0*(K*u)) ≤ (12+12*C0)*(1+K^11*u^3) := by
    have hu0 : 0 ≤ u := by linarith
    have a1 : K^8*u^2 ≤ 2*(K^11*u^3) := by
      calc K^8*u^2 ≤ K^11*(2*u^3) := mul_le_mul h8 hu2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have a2 : C0*(K^9*u^3) ≤ C0*(K^11*u^3) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h9 (by positivity)) hC0
    have a3 : C0*(K*u) ≤ C0*(4*(1+K^11*u^3)) := mul_le_mul_of_nonneg_left hku hC0
    have a4 : (P:ℝ)*(3+C0*(K*u)) ≤ (K^8*u^2+1)*(3+C0*(K*u)) :=
      mul_le_mul_of_nonneg_right hPle (by positivity)
    have a5 : 0 ≤ K^11*u^3 := by positivity
    nlinarith
  have hpos : 0 ≤ ∑ m ∈ range P,(4*AS k)^(m+1) := sum_nonneg fun m _ => by have := hA0 k; positivity
  rw [abs_of_nonneg hpos]
  calc ∑ m ∈ range P,(4*AS k)^(m+1) ≤ P*X^P := hsum
    _ ≤ Real.exp P*Real.exp (P*(2+C0*(K*u))) := mul_le_mul hP hXP (by positivity) (Real.exp_pos _).le
    _ = Real.exp (P*(3+C0*(K*u))) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 hb

theorem negl_nB (hn : Tendsto nS atTop atTop) {BS : ℕ → ℝ} (hB0 : ∀ k,0 ≤ BS k) (hB : Coarse nS BS) :
    Negl nS (fun k => (1+nS k*BS k)^((12:ℝ)/13)/nS k) := by
  refine ((negl_rpow (nS:=nS) (1/13) (by norm_num)).mul_coarse hn ((Coarse.const hn 1).add hn hB)).mono ?_
  filter_upwards [npos_eventually hn] with k hk
  have h0 : (0:ℝ) < nS k := by linarith
  have hB1 : (1:ℝ) ≤ 1+BS k := by linarith [hB0 k]
  have hpos : 0 ≤ (1+nS k*BS k)^((12:ℝ)/13)/nS k := by have := hB0 k; positivity
  rw [abs_of_nonneg hpos,abs_of_nonneg (by positivity)]
  have a : 1+nS k*BS k ≤ nS k*(1+BS k) := by nlinarith [hB0 k]
  have b : (1+nS k*BS k)^((12:ℝ)/13) ≤ (nS k:ℝ)^((12:ℝ)/13)*(1+BS k) := by
    calc (1+nS k*BS k)^((12:ℝ)/13) ≤ (nS k*(1+BS k))^((12:ℝ)/13) :=
          Real.rpow_le_rpow (by have := hB0 k; positivity) a (by norm_num)
      _ = (nS k:ℝ)^((12:ℝ)/13)*(1+BS k)^((12:ℝ)/13) := Real.mul_rpow h0.le (by linarith)
      _ ≤ (nS k:ℝ)^((12:ℝ)/13)*(1+BS k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (1+BS k)^((12:ℝ)/13) ≤ (1+BS k)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
            _ = _ := Real.rpow_one _
  have e : (nS k:ℝ)^(-(1/13:ℝ))=(nS k:ℝ)^((12:ℝ)/13)/nS k := by
    rw [eq_div_iff h0.ne']
    calc (nS k:ℝ)^(-(1/13:ℝ))*nS k=(nS k:ℝ)^(-(1/13:ℝ))*(nS k:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add h0]; norm_num
  rw [e,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right b h0.le

/-- The remainder of the source work, at the horizon `B`. -/
noncomputable def srcRemB (n : ℕ) (b0 G w K L Cχ B Sg : ℝ) : ℝ :=
  2*Cχ*G*(abs b0*w*K*(13/12*(1+n*B)^((12:ℝ)/13))*(L/n+Sg*(Real.exp (b0*B)*Cχ*(b0/n))))

/-- **Pointwise**: for `0\le r\le B`, `|χ(r)|\le C_χ`, the remainder of `src_slab_S` is at most `srcRemB`. -/
theorem src_rem_le {n : ℕ} {b0 G w K L Cχ B Sg r χr : ℝ} (hb0 : 0 ≤ b0) (hG : 0 ≤ G) (hw : 0 ≤ w) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hSg : 0 ≤ Sg) (hr0 : 0 ≤ r) (hrB : r ≤ B) (hχ : abs χr ≤ Cχ) :
    2*abs χr*G*(abs b0*w*K*(13/12*(1+n*r)^((12:ℝ)/13))*(L/n+Sg*(Real.exp (b0*r)*Cχ*(b0/n)))) ≤
      srcRemB n b0 G w K L Cχ B Sg := by
  unfold srcRemB
  have hC : 0 ≤ Cχ := (abs_nonneg _).trans hχ
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : (1+n*r)^((12:ℝ)/13) ≤ (1+n*B)^((12:ℝ)/13) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
  have h2 : Real.exp (b0*r) ≤ Real.exp (b0*B) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hrB hb0)
  have h3 : L/n+Sg*(Real.exp (b0*r)*Cχ*(b0/n)) ≤ L/n+Sg*(Real.exp (b0*B)*Cχ*(b0/n)) := by
    have : Real.exp (b0*r)*Cχ*(b0/n) ≤ Real.exp (b0*B)*Cχ*(b0/n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hC) (by positivity)
    nlinarith
  have h4 : abs b0*w*K*(13/12*(1+n*r)^((12:ℝ)/13))*(L/n+Sg*(Real.exp (b0*r)*Cχ*(b0/n))) ≤
      abs b0*w*K*(13/12*(1+n*B)^((12:ℝ)/13))*(L/n+Sg*(Real.exp (b0*B)*Cχ*(b0/n))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (abs_nonneg _) hw) hK)) h3
      (add_nonneg (div_nonneg hL hn) (mul_nonneg hSg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hC)
        (div_nonneg hb0 hn)))) (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hw) hK)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (by nlinarith) _)))
  calc 2*abs χr*G*_ ≤ 2*Cχ*G*(abs b0*w*K*(13/12*(1+n*r)^((12:ℝ)/13))*(L/n+Sg*(Real.exp (b0*r)*Cχ*(b0/n)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hG) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **The remainder of the source work is negligible.** -/
theorem negl_srcRemB (hn : Tendsto nS atTop atTop) {b0S GS wS KS LS CS BS SgS : ℕ → ℝ}
    (hB0 : ∀ k,0 ≤ BS k) (hb : Coarse nS b0S) (hG : Coarse nS GS) (hw : Coarse nS wS)
    (hK : Coarse nS KS) (hL : Coarse nS LS) (hC : Coarse nS CS) (hB : Coarse nS BS) (hSg : Coarse nS SgS)
    (he : Coarse nS (fun k => Real.exp (b0S k*BS k))) :
    Negl nS (fun k => srcRemB (nS k) (b0S k) (GS k) (wS k) (KS k) (LS k) (CS k) (BS k) (SgS k)) := by
  have X : Coarse nS (fun k => 2*CS k*GS k*(abs (b0S k)*wS k*KS k*(13/12)*(LS k+SgS k*(Real.exp (b0S k*BS k)*CS k*b0S k)))) := by
    have hb' : Coarse nS (fun k => abs (b0S k)) := hb.mono (Eventually.of_forall fun k => by rw [abs_abs])
    exact (((Coarse.const hn 2).mul hn hC).mul hn hG).mul hn (((((hb'.mul hn hw).mul hn hK).mul hn
      (Coarse.const hn (13/12)))).mul hn (hL.add hn (hSg.mul hn ((he.mul hn hC).mul hn hb))))
  refine ((negl_nB hn hB0 hB).mul_coarse hn X).mono (Eventually.of_forall fun k => le_of_eq ?_)
  congr 1
  unfold srcRemB
  rcases eq_or_ne (nS k:ℝ) 0 with h|h
  · rw [h]; simp
  · field_simp

end SlabHeat3D
