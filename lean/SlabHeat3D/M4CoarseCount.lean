import SlabHeat3D.M4RecNorm
import SlabHeat3D.M4Asymp

/-!
# M4: the count of le:gr-coarse for the recursion bound `coarseB`

growing.tex, proof of le:gr-coarse: "The logarithm of the product of all costs […] is at most
`C(m+2)[…+(P_*+1)(d_*+1){ku_*+log(2+B_*+m+P_*)}]≤Ck^{11}u_*^3`". The recursion bound
`coarseB k q X` of `rec_slab_coarse` (rise cost `k_i`, insertion cost `q=b_0pR`) satisfies
`coarseB i l≤2^{i+l}K^iq^lX` when `k_i≤K` (`coarseB_le`). With the paper's scales
`i≤m=k+O(log k)≤C(1+k)`, `l≤P_*=⌈k^8u_*^2⌉`, and `K,q≤e^{C(1+k^2u_*)}` (the cost
`‖𝒫_j‖≤e^{C(j+1)log(2+T_*)}` of `gr_P_cost` at `j=O(k)`, `log T_*=ku_*`), the logarithm is
`≤C(1+k^{10}u_*^3)`, so `coarseB` is a coarse factor times `X` (`coarse_coarseB`).
-/

namespace SlabHeat3D
open Filter
noncomputable section

/-- **`coarseB i l≤2^{i+l}K^iq^lX`.** -/
theorem coarseB_le {k : ℕ → ℝ} {q X K : ℝ} (hq : 0 ≤ q) (hX : 0 ≤ X) (hK : 0 ≤ K) :
    ∀ i l,(∀ i' < i,0 ≤ k i' ∧ k i' ≤ K) → coarseB k q X i l ≤ 2^(i+l)*K^i*q^l*X
  | 0,0,_ => by simp [coarseB]
  | 0,l+1,h => by
      simp only [coarseB]
      have ih := coarseB_le hq hX hK 0 l h
      calc q*coarseB k q X 0 l ≤ q*(2^(0+l)*K^0*q^l*X) := mul_le_mul_of_nonneg_left ih hq
        _ ≤ 2^(0+(l+1))*K^0*q^(l+1)*X := by
          have y0 : (0:ℝ) ≤ 2^l*q^(l+1)*X := by positivity
          have e1 : q*(2^(0+l)*K^0*q^l*X) = 2^l*q^(l+1)*X := by ring
          have e2 : (2:ℝ)^(0+(l+1))*K^0*q^(l+1)*X = 2*(2^l*q^(l+1)*X) := by ring
          rw [e1,e2]; linarith
  | i+1,0,h => by
      simp only [coarseB]
      have hi := h i (by omega)
      have ih := coarseB_le hq hX hK i 0 (fun i' hi' => h i' (by omega))
      have b0 : 0 ≤ 2^(i+0)*K^i*q^0*X := by positivity
      calc k i*coarseB k q X i 0 ≤ k i*(2^(i+0)*K^i*q^0*X) := mul_le_mul_of_nonneg_left ih hi.1
        _ ≤ K*(2^(i+0)*K^i*q^0*X) := mul_le_mul_of_nonneg_right hi.2 b0
        _ ≤ 2^(i+1+0)*K^(i+1)*q^0*X := by
          have y0 : (0:ℝ) ≤ 2^i*K^(i+1)*X := by positivity
          have e1 : K*(2^(i+0)*K^i*q^0*X) = 2^i*K^(i+1)*X := by ring
          have e2 : (2:ℝ)^(i+1+0)*K^(i+1)*q^0*X = 2*(2^i*K^(i+1)*X) := by ring
          rw [e1,e2]; linarith
  | i+1,l+1,h => by
      simp only [coarseB]
      have hi := h i (by omega)
      have ih1 := coarseB_le hq hX hK i (l+1) (fun i' hi' => h i' (by omega))
      have ih2 := coarseB_le hq hX hK (i+1) l h
      have b1 : 0 ≤ 2^(i+(l+1))*K^i*q^(l+1)*X := by positivity
      have t1 : k i*coarseB k q X i (l+1) ≤ K*(2^(i+(l+1))*K^i*q^(l+1)*X) :=
        (mul_le_mul_of_nonneg_left ih1 hi.1).trans (mul_le_mul_of_nonneg_right hi.2 b1)
      have t2 : q*coarseB k q X (i+1) l ≤ q*(2^(i+1+l)*K^(i+1)*q^l*X) := mul_le_mul_of_nonneg_left ih2 hq
      have e1 : K*(2^(i+(l+1))*K^i*q^(l+1)*X) = 2^(i+l+1)*K^(i+1)*q^(l+1)*X := by ring
      have e2 : q*(2^(i+1+l)*K^(i+1)*q^l*X) = 2^(i+l+1)*K^(i+1)*q^(l+1)*X := by ring
      have e3 : (2:ℝ)^(i+1+(l+1)) = 2*2^(i+l+1) := by ring
      rw [e3]; linarith

/-- `k^au_*^b≤8(1+k^{11}u_*^3)` for `a≤11`, `b≤3`. -/
theorem mono_le (n : ℕ) {a b : ℕ} (ha : a ≤ 11) (hb : b ≤ 3) :
    (cutDegree n:ℝ)^a*cutU n^b ≤ 8*(1+(cutDegree n:ℝ)^11*cutU n^3) := by
  have hk := (Nat.cast_nonneg (α:=ℝ) (cutDegree n))
  have hu := cutU_nonneg n
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num); norm_num at this ⊢; linarith
  have hu1 : (1:ℝ)/2 ≤ cutU n := hl.trans (cutU_ge n)
  have hp : (0:ℝ) ≤ (cutDegree n:ℝ)^11*cutU n^3 := by positivity
  rcases Nat.eq_zero_or_pos (cutDegree n) with h0|h0
  · have hu0 : cutU n = Real.log 2 := by unfold cutU; rw [h0]; norm_num
    have l1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    rw [h0,hu0]; push_cast
    rcases Nat.eq_zero_or_pos a with ha0|ha0
    · subst ha0
      have : Real.log 2^b ≤ 1 := pow_le_one₀ (by linarith) l1
      simp; linarith [show (0:ℝ) ≤ 0^11*Real.log 2^3 by positivity]
    · rw [zero_pow (by omega)]; simp
  · have k1 : (1:ℝ) ≤ cutDegree n := by exact_mod_cast h0
    have a1 : (cutDegree n:ℝ)^a ≤ (cutDegree n:ℝ)^11 := pow_le_pow_right₀ k1 ha
    have b1 : cutU n^b ≤ 8*cutU n^3 := by
      rcases le_or_gt 1 (cutU n) with h|h
      · have := pow_le_pow_right₀ h hb; nlinarith [pow_nonneg hu 3]
      · have : cutU n^b ≤ 1 := pow_le_one₀ hu h.le
        have : (1:ℝ)/8 ≤ cutU n^3 := by
          have := pow_le_pow_left₀ (by norm_num) hu1 3; norm_num at this ⊢; linarith
        linarith
    have := mul_le_mul a1 b1 (by positivity) (by positivity)
    nlinarith

/-- The exponent count: `(1+k+k^8u^2)(1+k^2u)≤48(1+k^{11}u^3)`. -/
theorem coarse_count_le (n : ℕ) :
    (1+(cutDegree n:ℝ)+(cutDegree n:ℝ)^8*cutU n^2)*(1+(cutDegree n:ℝ)^2*cutU n) ≤
      48*(1+(cutDegree n:ℝ)^11*cutU n^3) := by
  have m00 := mono_le n (a:=0) (b:=0) (by norm_num) (by norm_num)
  have m21 := mono_le n (a:=2) (b:=1) (by norm_num) (by norm_num)
  have m10 := mono_le n (a:=1) (b:=0) (by norm_num) (by norm_num)
  have m31 := mono_le n (a:=3) (b:=1) (by norm_num) (by norm_num)
  have m82 := mono_le n (a:=8) (b:=2) (by norm_num) (by norm_num)
  have m103 := mono_le n (a:=10) (b:=3) (by norm_num) (by norm_num)
  simp only [pow_zero,pow_one,mul_one] at m00 m21 m10 m31 m82 m103
  have e : (1+(cutDegree n:ℝ)+(cutDegree n:ℝ)^8*cutU n^2)*(1+(cutDegree n:ℝ)^2*cutU n) =
      1+(cutDegree n:ℝ)^2*cutU n+(cutDegree n:ℝ)+(cutDegree n:ℝ)^3*cutU n+(cutDegree n:ℝ)^8*cutU n^2+
        (cutDegree n:ℝ)^10*cutU n^3 := by ring
  rw [e]; linarith

/-- The exponent count of the rises when one rise costs `e^{C(1+k^9u^2)}`: `(1+k)(1+k^9u^2)\le32(1+k^{11}u^3)`. -/
theorem count_k9_le (n : ℕ) :
    (1+(cutDegree n:ℝ))*(1+(cutDegree n:ℝ)^9*cutU n^2) ≤ 32*(1+(cutDegree n:ℝ)^11*cutU n^3) := by
  have m00 := mono_le n (a:=0) (b:=0) (by norm_num) (by norm_num)
  have m10 := mono_le n (a:=1) (b:=0) (by norm_num) (by norm_num)
  have m92 := mono_le n (a:=9) (b:=2) (by norm_num) (by norm_num)
  have m102 := mono_le n (a:=10) (b:=2) (by norm_num) (by norm_num)
  simp only [pow_zero,pow_one,mul_one] at m00 m10 m92 m102
  have e : (1+(cutDegree n:ℝ))*(1+(cutDegree n:ℝ)^9*cutU n^2) =
      1+(cutDegree n:ℝ)+(cutDegree n:ℝ)^9*cutU n^2+(cutDegree n:ℝ)^10*cutU n^2 := by ring
  rw [e]; linarith

variable (nS : ℕ → ℕ)

/-- **le:gr-coarse, the count for the recursion bound**: `coarseB` at `i≤C(1+k)`, `l≤P_*`
with rise and insertion costs `≤e^{C(1+k^2u_*)}` is a coarse factor times `X`. -/
theorem coarse_coarseB (hn : Tendsto nS atTop atTop) (kS : ℕ → ℕ → ℝ) (qS XS : ℕ → ℝ) (iS lS : ℕ → ℕ)
    {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hk0 : ∀ j i,0 ≤ kS j i)
    (hk : ∀ᶠ j in atTop,∀ i < iS j,kS j i ≤ Real.exp (C1*(1+(cutDegree (nS j):ℝ)^2*cutU (nS j))))
    (hq0 : ∀ j,0 ≤ qS j) (hq : ∀ᶠ j in atTop,qS j ≤ Real.exp (C1*(1+(cutDegree (nS j):ℝ)^2*cutU (nS j))))
    (hX0 : ∀ j,0 ≤ XS j) (hX : Coarse nS XS)
    (hi : ∀ᶠ j in atTop,(iS j:ℝ) ≤ C2*(1+(cutDegree (nS j):ℝ)))
    (hl : ∀ᶠ j in atTop,(lS j:ℝ) ≤ (cutDegree (nS j):ℝ)^8*cutU (nS j)^2+1) :
    Coarse nS (fun j => coarseB (kS j) (qS j) (XS j) (iS j) (lS j)) := by
  set E0 := 48*((C2+1)*(1+C1))
  have hg : Coarse nS (fun j => Real.exp (E0*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3))*XS j) :=
    (coarse_of_le_exp hn (C:=E0) (by positivity) (Eventually.of_forall fun j => by
      rw [abs_of_pos (Real.exp_pos _)])).mul hn hX
  refine hg.mono ?_
  filter_upwards [hk,hq,hi,hl] with j hkj hqj hij hlj
  set k := (cutDegree (nS j):ℝ)
  set u := cutU (nS j)
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  have u0 : 0 ≤ u := cutU_nonneg _
  set Kq := Real.exp (C1*(1+k^2*u))
  have Kq0 : 0 ≤ Kq := (Real.exp_pos _).le
  have B0 := coarseB_nonneg (hk0 j) (hq0 j) (hX0 j) (iS j) (lS j)
  rw [abs_of_nonneg B0,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hX0 j))]
  have b1 := coarseB_le (k:=kS j) (hq0 j) (hX0 j) Kq0 (iS j) (lS j) (fun i' hi' => ⟨hk0 j i',hkj i' hi'⟩)
  have b2 : (2:ℝ)^(iS j+lS j)*Kq^(iS j)*qS j^(lS j) ≤ (2*Kq)^(iS j+lS j) := by
    rw [mul_pow,pow_add Kq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hq0 j) hqj _) (by positivity))
      (by positivity)
  have b3 : (2*Kq)^(iS j+lS j) ≤ Real.exp (((iS j+lS j:ℕ):ℝ)*(1+C1*(1+k^2*u))) := by
    have h2 : 2*Kq ≤ Real.exp (1+C1*(1+k^2*u)) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1:ℝ)]) Kq0
    refine (pow_le_pow_left₀ (by positivity) h2 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
  have b4 : ((iS j+lS j:ℕ):ℝ)*(1+C1*(1+k^2*u)) ≤ E0*(1+k^11*u^3) := by
    have hN : ((iS j+lS j:ℕ):ℝ) ≤ (C2+1)*(1+k+k^8*u^2) := by
      push_cast
      have : 0 ≤ k^8*u^2 := by positivity
      nlinarith
    have hF : 1+C1*(1+k^2*u) ≤ (1+C1)*(1+k^2*u) := by nlinarith [mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) u0]
    have c := coarse_count_le (nS j)
    have N0 : (0:ℝ) ≤ ((iS j+lS j:ℕ):ℝ) := Nat.cast_nonneg _
    have F0 : 0 ≤ 1+C1*(1+k^2*u) := by positivity
    calc ((iS j+lS j:ℕ):ℝ)*(1+C1*(1+k^2*u)) ≤ ((C2+1)*(1+k+k^8*u^2))*((1+C1)*(1+k^2*u)) :=
          mul_le_mul hN hF F0 (by positivity)
      _ = ((C2+1)*(1+C1))*((1+k+k^8*u^2)*(1+k^2*u)) := by ring
      _ ≤ ((C2+1)*(1+C1))*(48*(1+k^11*u^3)) := mul_le_mul_of_nonneg_left c (by positivity)
      _ = E0*(1+k^11*u^3) := by simp only [E0]; ring
  have b5 := (b2.trans b3).trans (Real.exp_le_exp.2 b4)
  calc coarseB (kS j) (qS j) (XS j) (iS j) (lS j) ≤ 2^(iS j+lS j)*Kq^(iS j)*qS j^(lS j)*XS j := b1
    _ ≤ Real.exp (E0*(1+k^11*u^3))*XS j := mul_le_mul_of_nonneg_right b5 (hX0 j)

end
end SlabHeat3D
