import SlabHeat3D.M4DescTest
import SlabHeat3D.M4DescENegl
import SlabHeat3D.M4KerIntNegl
import SlabHeat3D.M4LocCutNegl
import SlabHeat3D.M4NeglSup
import SlabHeat3D.M4InsPowCoarse
import SlabHeat3D.M4TwoACoarse
import SlabHeat3D.M4SwitchNegl
import SlabHeat3D.M4LayerNegl
import SlabHeat3D.M4DescNegl
import SlabHeat3D.M4CoarseCount
import SlabHeat3D.M4LastInsSmall

/-!
# M4: the descent error of the test recursion is negligible

`descTestB` (the descent error of `desc_test_pt`) along the sequences, maximized over the levels
`i<m` and the insertion counts `l\le P`, is negligible (`negl_descTest`). The inputs are those of
`negl_descE`: the size `coarseB` of the recursion is at most `e^{E(1+k^{11}u_*^3)}` times its
source on the ranges `i\le C(1+k)`, `l\le P_*` (`pw_exp_le`), the two-leg bound `twoA` is
`ε` times a coarse factor (`twoA_le`, `pow3_exp_le`), and the kernel integrals of `kerG` are
controlled with a coarse mixing cost (`negl_kerG_tail'`, `coarse_kerG_head'`).
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum
noncomputable section

variable {nS : ℕ → ℕ}

/-- **`2^{i+l}K^iq^lX\le e^{E(1+k^{11}u_*^3)}X`** on `i\le C_2(1+k)`, `l\le k^8u_*^2+1`, with a rise
cost `K\le e^{C_1(1+k^9u_*^2)}` and an insertion cost `q\le e^{C_1(1+k^2u_*)}`. -/
theorem pw_exp_le (n : ℕ) {K q X C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hK0 : 0 ≤ K)
    (hK : K ≤ Real.exp (C1*(1+(cutDegree n:ℝ)^9*cutU n^2))) (hq0 : 0 ≤ q)
    (hq : q ≤ Real.exp (C1*(1+(cutDegree n:ℝ)^2*cutU n))) (hX0 : 0 ≤ X) (i l : ℕ)
    (hi : (i:ℝ) ≤ C2*(1+(cutDegree n:ℝ))) (hl : (l:ℝ) ≤ (cutDegree n:ℝ)^8*cutU n^2+1) :
    2^(i+l)*K^i*q^l*X ≤ Real.exp ((80*((C2+1)*(1+C1)))*(1+(cutDegree n:ℝ)^11*cutU n^3))*X := by
  set k := (cutDegree n:ℝ)
  set u := cutU n
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  have u0 : 0 ≤ u := cutU_nonneg _
  have bK : 2*K ≤ Real.exp (1+C1*(1+k^9*u^2)) := by
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (1:ℝ)]) hK hK0 (Real.exp_pos _).le
  have bq : 2*q ≤ Real.exp (1+C1*(1+k^2*u)) := by
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (1:ℝ)]) hq hq0 (Real.exp_pos _).le
  have b2 : (2:ℝ)^(i+l)*K^i*q^l = (2*K)^i*(2*q)^l := by rw [mul_pow,mul_pow,pow_add]; ring
  have b3 : (2*K)^i*(2*q)^l ≤ Real.exp ((i:ℝ)*(1+C1*(1+k^9*u^2))+(l:ℝ)*(1+C1*(1+k^2*u))) := by
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) bK i) (pow_le_pow_left₀ (by positivity) bq l)
      (by positivity) (by positivity)
  have b4 : (i:ℝ)*(1+C1*(1+k^9*u^2))+(l:ℝ)*(1+C1*(1+k^2*u)) ≤ (80*((C2+1)*(1+C1)))*(1+k^11*u^3) := by
    have c1 := count_k9_le n
    have c2 := coarse_count_le n
    have hF1 : 1+C1*(1+k^9*u^2) ≤ (1+C1)*(1+k^9*u^2) := by nlinarith [mul_nonneg (pow_nonneg k0 9) (pow_nonneg u0 2)]
    have hF2 : 1+C1*(1+k^2*u) ≤ (1+C1)*(1+k^2*u) := by nlinarith [mul_nonneg (mul_nonneg k0 k0) u0]
    have F1 : 0 ≤ 1+C1*(1+k^9*u^2) := by positivity
    have F2 : 0 ≤ 1+C1*(1+k^2*u) := by positivity
    have hi' : (i:ℝ) ≤ (C2+1)*(1+k) := by nlinarith
    have hl' : (l:ℝ) ≤ 1+k+k^8*u^2 := by linarith
    have t1 : (i:ℝ)*(1+C1*(1+k^9*u^2)) ≤ ((C2+1)*(1+C1))*(32*(1+k^11*u^3)) :=
      calc (i:ℝ)*(1+C1*(1+k^9*u^2)) ≤ ((C2+1)*(1+k))*((1+C1)*(1+k^9*u^2)) :=
            mul_le_mul hi' hF1 F1 (by positivity)
        _ = ((C2+1)*(1+C1))*((1+k)*(1+k^9*u^2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left c1 (by positivity)
    have t2 : (l:ℝ)*(1+C1*(1+k^2*u)) ≤ (1+C1)*(48*(1+k^11*u^3)) :=
      calc (l:ℝ)*(1+C1*(1+k^2*u)) ≤ (1+k+k^8*u^2)*((1+C1)*(1+k^2*u)) :=
            mul_le_mul hl' hF2 F2 (by positivity)
        _ = (1+C1)*((1+k+k^8*u^2)*(1+k^2*u)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left c2 (by positivity)
    have : 0 ≤ (1+C1)*(1+k^11*u^3) := by positivity
    nlinarith
  rw [b2]
  exact mul_le_mul_of_nonneg_right (b3.trans (Real.exp_le_exp.2 b4)) hX0

theorem Pstar_le' (n : ℕ) : (Pstar n:ℝ) ≤ (cutDegree n:ℝ)^8*cutU n^2+1 := by
  unfold Pstar
  have : 0 ≤ (cutDegree n:ℝ)^8*cutU n^2 := by have := cutU_nonneg n; positivity
  exact (Nat.ceil_lt_add_one this).le

theorem raiseCost_mono (ν : ℝ) {d d' : ℕ} (h : d ≤ d') : raiseCost ν d ≤ raiseCost ν d' := by
  unfold raiseCost
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
  have : (d:ℝ) ≤ d' := by exact_mod_cast h
  have h0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
  gcongr

theorem negl_kerG_tail' (hn : Tendsto nS atTop atTop) {L a σ : ℝ} (hL : 0 ≤ L) {mcS : ℕ → ℝ}
    (hmc0 : ∀ j,0 ≤ mcS j) (hmc : Coarse nS mcS)
    {BS : ℕ → ℝ} (hB : ∀ j,Ustar (nS j) ≤ nS j*BS j) :
    Negl nS (fun j => ∫ t in Ustar (nS j)..nS j*BS j,kerG L (mcS j) a σ t) := by
  refine ((negl_delay_Ustar hn).mul_coarse hn ((hmc.mul hn (Coarse.const hn (L*(a^4*σ^2)*13))))).mono
    (Eventually.of_forall fun j => ?_)
  have h0 := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) (hB j) fun t _ =>
    kerG_nonneg (a:=a) (σ:=σ) hL (hmc0 j) t
  have h1 := kerG_tail_le (a:=a) (σ:=σ) hL (hmc0 j) (Ustar_nonneg (nS j)) (hB j)
  have hd := (delay193_pos (Ustar_nonneg (nS j))).le
  have := hmc0 j
  rw [abs_of_nonneg h0,abs_of_nonneg (mul_nonneg hd (by positivity))]
  unfold delay193 at hd ⊢
  nlinarith

theorem coarse_kerG_head' (hn : Tendsto nS atTop atTop) {L a σ : ℝ} (hL : 0 ≤ L) {mcS : ℕ → ℝ}
    (hmc0 : ∀ j,0 ≤ mcS j) (hmc : Coarse nS mcS) :
    Coarse nS (fun j => ∫ t in (0)..Ustar (nS j),kerG L (mcS j) a σ t) := by
  refine (hmc.mul hn (Coarse.const hn (L*(a^4*σ^2)*13))).mono (Eventually.of_forall fun j => ?_)
  have h0 := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) (Ustar_nonneg (nS j)) fun t _ =>
    kerG_nonneg (a:=a) (σ:=σ) hL (hmc0 j) t
  have h1 := kerG_tail_le (a:=a) (σ:=σ) hL (hmc0 j) le_rfl (Ustar_nonneg (nS j))
  have := hmc0 j
  rw [abs_of_nonneg h0,abs_of_nonneg (by positivity)]
  simp only [add_zero,Real.one_rpow,mul_one] at h1
  nlinarith

/-- `ε n^{9/20}\le\sqrt{ℓ_1}n^{-1/20}` when `nε^2\le ℓ_1`. -/
theorem eps_rpow_le {n : ℕ} (hn : 0<n) {ε ℓ1 : ℝ} (hε : 0 ≤ ε) (h : (n:ℝ)*ε^2 ≤ ℓ1) :
    ε*(n:ℝ)^((9:ℝ)/20) ≤ Real.sqrt ℓ1*(n:ℝ)^(-((1:ℝ)/20)) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have e1 : (n:ℝ)^((9:ℝ)/20) = (n:ℝ)^((1:ℝ)/2)*(n:ℝ)^(-((1:ℝ)/20)) := by
    rw [← Real.rpow_add n0]; norm_num
  have e2 : ε*(n:ℝ)^((1:ℝ)/2) = Real.sqrt ((n:ℝ)*ε^2) := by
    rw [Real.sqrt_mul n0.le,Real.sqrt_sq hε,Real.sqrt_eq_rpow]; ring
  rw [e1,← mul_assoc,e2]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (by positivity)

/-- `|nε|/\sqrt n=\sqrt{nε^2}`. -/
theorem neps_div_sqrt (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : |(n:ℝ)*ε|/Real.sqrt n = Real.sqrt ((n:ℝ)*ε^2) := by
  rw [abs_of_nonneg (by positivity),Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hε]
  rcases Nat.eq_zero_or_pos n with h|h
  · subst h; simp
  · have : (0:ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast h)
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- **The generator bound `recF` by the uniform sizes.** -/
theorem recF_le {n : ℕ} (hn : 1 ≤ n) {ν ε b0 p Xχ S0n XS X'S Ksc Rc : ℝ} {Bc Bc' : ℕ → ℕ → ℝ} {sc : ℕ → ℝ}
    (i l : ℕ) (hε : 0 ≤ ε) (hb0 : 0 ≤ b0) (hp : 0 ≤ p) (hXc : 0 ≤ Xχ*S0n) (hRc : 0 ≤ Rc)
    (h1 : 0 ≤ Bc i l ∧ Bc i l ≤ XS) (h2 : 0 ≤ Bc' i l ∧ Bc' i l ≤ X'S) (h3 : |sc i| ≤ Ksc)
    (h4 : 0 < i → 0 ≤ Bc (i-1) l ∧ Bc (i-1) l ≤ XS) (h5 : 0 < l → 0 ≤ Bc i (l-1) ∧ Bc i (l-1) ≤ XS)
    (h6 : 0 < i → raiseCost ν (2*(i-1)+3) ≤ Rc) :
    0 ≤ recF n ν ε Bc Bc' sc b0 p Xχ S0n i l ∧
    recF n ν ε Bc Bc' sc b0 p Xχ S0n i l ≤
      XS+(X'S+Ksc*XS+Xχ*S0n+Real.sqrt ((n:ℝ)*ε^2)*Rc*XS+b0*p*XS) := by
  have hn1 : (1:ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hs0 : (0:ℝ) < Real.sqrt n := by linarith
  have dl : ∀ x : ℝ,0 ≤ x → x/Real.sqrt n ≤ x := fun x hx => div_le_self hx hn1
  have XS0 : 0 ≤ XS := h1.1.trans h1.2
  have hK : 0 ≤ Ksc := (abs_nonneg _).trans h3
  have hrc : ∀ d,0 ≤ raiseCost ν d := fun d => Real.sqrt_nonneg _
  set I1 := (if i=0 then (if l=0 then Xχ*S0n else 0) else
    abs ((n:ℝ)*ε)*(raiseCost ν (2*(i-1)+3)*Bc (i-1) l)) with hI1
  set I2 := (if l=0 then 0 else b0*(p*Bc i (l-1))) with hI2
  have e1 : 0 ≤ I1 ∧ I1/Real.sqrt n ≤ Xχ*S0n+Real.sqrt ((n:ℝ)*ε^2)*Rc*XS := by
    have q0 : 0 ≤ Real.sqrt ((n:ℝ)*ε^2)*Rc*XS := by positivity
    simp only [I1]
    split_ifs with hi hl
    · exact ⟨hXc,(dl _ hXc).trans (by linarith)⟩
    · exact ⟨le_rfl,by rw [zero_div]; linarith⟩
    · have h4' := h4 (Nat.pos_of_ne_zero hi)
      have h6' := h6 (Nat.pos_of_ne_zero hi)
      refine ⟨by have := hrc (2*(i-1)+3); have := h4'.1; positivity,?_⟩
      rw [mul_div_right_comm,neps_div_sqrt n hε]
      have : raiseCost ν (2*(i-1)+3)*Bc (i-1) l ≤ Rc*XS :=
        mul_le_mul h6' h4'.2 h4'.1 hRc
      have := Real.sqrt_nonneg ((n:ℝ)*ε^2)
      nlinarith
  have e2 : 0 ≤ I2 ∧ I2/Real.sqrt n ≤ b0*p*XS := by
    simp only [I2]
    split_ifs with hl
    · exact ⟨le_rfl,by rw [zero_div]; positivity⟩
    · have h5' := h5 (Nat.pos_of_ne_zero hl)
      have q : b0*(p*Bc i (l-1)) ≤ b0*p*XS := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h5'.2 (by positivity)
      have q0 : 0 ≤ b0*(p*Bc i (l-1)) := by have := h5'.1; positivity
      exact ⟨q0,(dl _ q0).trans q⟩
  have e3 : |sc i| *Bc i l ≤ Ksc*XS := mul_le_mul h3 h1.2 h1.1 hK
  have e30 : 0 ≤ |sc i| *Bc i l := mul_nonneg (abs_nonneg _) h1.1
  unfold recF
  rw [← hI1,← hI2]
  have hsum : (Bc' i l+|sc i| *Bc i l+I1+I2)/Real.sqrt n =
      Bc' i l/Real.sqrt n+(|sc i| *Bc i l)/Real.sqrt n+I1/Real.sqrt n+I2/Real.sqrt n := by
    simp only [add_div]
  have a1 := dl _ h2.1
  have a2 := dl _ e30
  have z0 : 0 ≤ (Bc' i l+|sc i| *Bc i l+I1+I2)/Real.sqrt n := by
    have := h2.1; have := e1.1; have := e2.1; positivity
  constructor
  · linarith [h1.1]
  · rw [hsum] at z0 ⊢
    linarith [h1.2,h2.2,e1.2,e2.2]

/-- **The generator bound `recF` by the uniform sizes**, keeping the level-zero source over `√n`. -/
theorem recF_le' {n : ℕ} (hn : 1 ≤ n) {ν ε b0 p Xχ S0n XS X'S Ksc Rc : ℝ} {Bc Bc' : ℕ → ℕ → ℝ} {sc : ℕ → ℝ}
    (i l : ℕ) (hε : 0 ≤ ε) (hb0 : 0 ≤ b0) (hp : 0 ≤ p) (hXc : 0 ≤ Xχ*S0n) (hRc : 0 ≤ Rc)
    (h1 : 0 ≤ Bc i l ∧ Bc i l ≤ XS) (h2 : 0 ≤ Bc' i l ∧ Bc' i l ≤ X'S) (h3 : |sc i| ≤ Ksc)
    (h4 : 0 < i → 0 ≤ Bc (i-1) l ∧ Bc (i-1) l ≤ XS) (h5 : 0 < l → 0 ≤ Bc i (l-1) ∧ Bc i (l-1) ≤ XS)
    (h6 : 0 < i → raiseCost ν (2*(i-1)+3) ≤ Rc) :
    0 ≤ recF n ν ε Bc Bc' sc b0 p Xχ S0n i l ∧
    recF n ν ε Bc Bc' sc b0 p Xχ S0n i l ≤
      XS+(X'S+Ksc*XS+Xχ*S0n/Real.sqrt n+Real.sqrt ((n:ℝ)*ε^2)*Rc*XS+b0*p*XS) := by
  have hn1 : (1:ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hs0 : (0:ℝ) < Real.sqrt n := by linarith
  have dl : ∀ x : ℝ,0 ≤ x → x/Real.sqrt n ≤ x := fun x hx => div_le_self hx hn1
  have XS0 : 0 ≤ XS := h1.1.trans h1.2
  have hK : 0 ≤ Ksc := (abs_nonneg _).trans h3
  have hrc : ∀ d,0 ≤ raiseCost ν d := fun d => Real.sqrt_nonneg _
  set I1 := (if i=0 then (if l=0 then Xχ*S0n else 0) else
    abs ((n:ℝ)*ε)*(raiseCost ν (2*(i-1)+3)*Bc (i-1) l)) with hI1
  set I2 := (if l=0 then 0 else b0*(p*Bc i (l-1))) with hI2
  have e1 : 0 ≤ I1 ∧ I1/Real.sqrt n ≤ Xχ*S0n/Real.sqrt n+Real.sqrt ((n:ℝ)*ε^2)*Rc*XS := by
    have q0 : 0 ≤ Real.sqrt ((n:ℝ)*ε^2)*Rc*XS := by positivity
    have hd : 0 ≤ Xχ*S0n/Real.sqrt n := div_nonneg hXc (Real.sqrt_nonneg _)
    simp only [I1]
    split_ifs with hi hl
    · exact ⟨hXc,by linarith⟩
    · exact ⟨le_rfl,by rw [zero_div]; linarith⟩
    · have h4' := h4 (Nat.pos_of_ne_zero hi)
      have h6' := h6 (Nat.pos_of_ne_zero hi)
      refine ⟨by have := hrc (2*(i-1)+3); have := h4'.1; positivity,?_⟩
      rw [mul_div_right_comm,neps_div_sqrt n hε]
      have : raiseCost ν (2*(i-1)+3)*Bc (i-1) l ≤ Rc*XS :=
        mul_le_mul h6' h4'.2 h4'.1 hRc
      have := Real.sqrt_nonneg ((n:ℝ)*ε^2)
      nlinarith
  have e2 : 0 ≤ I2 ∧ I2/Real.sqrt n ≤ b0*p*XS := by
    simp only [I2]
    split_ifs with hl
    · exact ⟨le_rfl,by rw [zero_div]; positivity⟩
    · have h5' := h5 (Nat.pos_of_ne_zero hl)
      have q : b0*(p*Bc i (l-1)) ≤ b0*p*XS := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h5'.2 (by positivity)
      have q0 : 0 ≤ b0*(p*Bc i (l-1)) := by have := h5'.1; positivity
      exact ⟨q0,(dl _ q0).trans q⟩
  have e3 : |sc i| *Bc i l ≤ Ksc*XS := mul_le_mul h3 h1.2 h1.1 hK
  have e30 : 0 ≤ |sc i| *Bc i l := mul_nonneg (abs_nonneg _) h1.1
  unfold recF
  rw [← hI1,← hI2]
  have hsum : (Bc' i l+|sc i| *Bc i l+I1+I2)/Real.sqrt n =
      Bc' i l/Real.sqrt n+(|sc i| *Bc i l)/Real.sqrt n+I1/Real.sqrt n+I2/Real.sqrt n := by
    simp only [add_div]
  have a1 := dl _ h2.1
  have a2 := dl _ e30
  have z0 : 0 ≤ (Bc' i l+|sc i| *Bc i l+I1+I2)/Real.sqrt n := by
    have := h2.1; have := e1.1; have := e2.1; positivity
  constructor
  · linarith [h1.1]
  · rw [hsum] at z0 ⊢
    linarith [h1.2,h2.2,e1.2,e2.2]


set_option maxHeartbeats 8000000 in
/-- **The descent error of the test recursion is negligible, uniformly in the level and the
insertion count.** -/
theorem negl_descTest (hn : Tendsto nS atTop atTop) (ν : ℝ) {A σ Cs μs Lk a0 Cl κ μ C1 C2 C3 ℓ1 : ℝ}
    (hσ : 0 ≤ σ) (hLk : 0 ≤ Lk) (ha0 : 0 ≤ a0) (hCl : 0 ≤ Cl) (hκ : 0 ≤ κ) (hμ : 0<μ)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hℓ : 0 ≤ ℓ1)
    (mS PS : ℕ → ℕ) (hm1 : ∀ j,0 < mS j)
    (hk : ∀ᶠ j in atTop,(mS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1))
    (hmk : ∀ᶠ j in atTop,(mS j:ℝ) ≤ C2*(1+(cutDegree (nS j):ℝ)))
    (hP : ∀ j,PS j ≤ Pstar (nS j))
    (εS BS CS pS XχS Xχ'S S0S GS SaS mcS aiS δS KδS Kr0S KscS : ℕ → ℝ) (scS : ℕ → ℕ → ℝ)
    (hε0 : ∀ j,0 ≤ εS j) (hnε : ∀ j,(nS j:ℝ)*εS j^2 ≤ ℓ1)
    (hB0 : ∀ j,0 ≤ BS j) (hB : Coarse nS BS) (he : Coarse nS (fun j => Real.exp ((nS j:ℝ)*εS j^2*BS j)))
    (hUB : ∀ j,Ustar (nS j) ≤ nS j*BS j)
    (hCp : ∀ j,0<CS j) (hC : Coarse nS CS) (hp0 : ∀ j,0 ≤ pS j) (hp : Coarse nS pS)
    (hXχ0 : ∀ j,0 ≤ XχS j) (hXχ'0 : ∀ j,0 ≤ Xχ'S j) (hS00 : ∀ j,0 ≤ S0S j) (hG0 : ∀ j,0 ≤ GS j)
    (hXs : Coarse nS (fun j => x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j)))
    (hXs' : Coarse nS (fun j => x00 (nS j) ν (εS j) (CS j) (BS j) (Xχ'S j) (GS j)))
    (hXc : Coarse nS (fun j => XχS j*S0S j/Real.sqrt (nS j))) (hGc : Coarse nS (fun j => XχS j*GS j))
    (hSa0 : ∀ j,0 ≤ SaS j) (hSa : ∀ᶠ j in atTop,SaS j ≤ Real.exp (C3*((cutDegree (nS j):ℝ)*cutU (nS j))))
    (hmc0 : ∀ j,0 ≤ mcS j) (hmc : Coarse nS mcS) (hai : ∀ j,0 ≤ aiS j ∧ aiS j ≤ a0)
    (hKδ : Coarse nS KδS) (hδ0 : ∀ j,0 ≤ δS j) (hδ : ∀ j,δS j ≤ KδS j/nS j)
    (hKr0 : ∀ j,0 ≤ Kr0S j)
    (hKr0e : ∀ᶠ j in atTop,Kr0S j ≤ Real.exp (C1*(1+(cutDegree (nS j):ℝ)^9*cutU (nS j)^2)))
    (hrise : ∀ᶠ j in atTop,∀ i ≤ mS j,riseK (nS j) ν (εS j) (CS j) (BS j) i ≤ Kr0S j)
    (hq : ∀ᶠ j in atTop,(nS j:ℝ)*εS j^2*pS j*BS j ≤ Real.exp (C1*(1+(cutDegree (nS j):ℝ)^2*cutU (nS j))))
    (hsc : ∀ j i,i ≤ mS j → 0 ≤ scS j i ∧ scS j i ≤ KscS j) (hKsc : Coarse nS KscS)
    (hG1 : ∀ᶠ j in atTop,∀ i' < mS j,εS j*((((2*i'+3:ℕ):ℝ)+1)*Real.sqrt ((2*(physRowConst ν*physRowConst ν)*
      (13*EulerSum.mixedCost44 ν (CS j)))*(nS j*BS j))) ≤ Real.exp (C1*(1+(cutDegree (nS j):ℝ)^9*cutU (nS j)^2)))
    (hG2 : ∀ᶠ j in atTop,∀ i' ≤ mS j,|(nS j:ℝ)*εS j^2| *(BS j*(((2*i'+4:ℕ):ℝ)*SaS j)) ≤
      Real.exp (C1*(1+(cutDegree (nS j):ℝ)^2*cutU (nS j)))) :
    Negl nS (fun j => ((range (mS j)) ×ˢ (range (PS j+1))).sup' ⟨(0,0),by simp [hm1 j]⟩
      (fun il => descTestB ν (nS j) il.1 il.2 (εS j) ((nS j:ℝ)*εS j^2) (BS j) (CS j) (pS j) (XχS j) (Xχ'S j)
        (S0S j) (GS j) (SaS j) σ Cs μs ((nS j:ℝ)^((1:ℝ)/20)) Cl κ μ Lk (mcS j) a0 (aiS j) (δS j) (Kr0S j)
        (scS j))) := by
  refine negl_sup _ _ _ fun σ' hσ' => ?_
  set iS : ℕ → ℕ := fun j => (σ' j).1 with hiSd
  set lS : ℕ → ℕ := fun j => (σ' j).2 with hlSd
  have hiS : ∀ j,iS j < mS j := fun j => mem_range.1 (mem_product.1 (hσ' j)).1
  have hlS : ∀ j,lS j ≤ PS j := fun j => Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (hσ' j)).2)
  have hl8 : ∀ j,(lS j:ℝ) ≤ (cutDegree (nS j):ℝ)^8*cutU (nS j)^2+1 := fun j =>
    (Nat.cast_le.2 ((hlS j).trans (hP j))).trans (Pstar_le' _)
  have hmS : Coarse nS (fun j => (mS j:ℝ)) :=
    ((Coarse.const hn C2).mul hn ((Coarse.const hn 1).add hn (coarse_k hn))).mono (by
      filter_upwards [hmk] with j h
      rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by have := (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS j))); positivity)]
      exact h)
  have hiC : ∀ᶠ j in atTop,(iS j:ℝ) ≤ C2*(1+(cutDegree (nS j):ℝ)) := by
    filter_upwards [hmk] with j h
    exact (Nat.cast_le.2 (hiS j).le).trans h
  set b0S : ℕ → ℝ := fun j => (nS j:ℝ)*εS j^2 with hb0d
  have hb00 : ∀ j,0 ≤ b0S j := fun j => by simp only [b0S]; have := hε0 j; positivity
  have hb0c : Coarse nS b0S := (Coarse.const hn ℓ1).mono (Eventually.of_forall fun j => by
    rw [abs_of_nonneg (hb00 j),abs_of_nonneg hℓ]; exact hnε j)
  set E0 := 80*((C2+1)*(1+C1)) with hE0
  set EE : ℕ → ℝ := fun j => Real.exp (E0*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3)) with hEEd
  have hEE : Coarse nS EE := coarse_of_le_exp hn (C:=E0) (by positivity) (Eventually.of_forall fun j => by
      rw [abs_of_pos (Real.exp_pos _)])
  have hEE0 : ∀ j,0 ≤ EE j := fun j => (Real.exp_pos _).le
  have hq0 : ∀ j,0 ≤ b0S j*pS j*BS j := fun j => mul_nonneg (mul_nonneg (hb00 j) (hp0 j)) (hB0 j)
  set X : ℕ → ℕ → ℕ → ℝ := fun j => coarseB (riseK (nS j) ν (εS j) (CS j) (BS j)) (b0S j*pS j*BS j)
    (x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j)) with hXd
  set X' : ℕ → ℕ → ℕ → ℝ := fun j => coarseB (riseK (nS j) ν (εS j) (CS j) (BS j)) (b0S j*pS j*BS j)
    (x00 (nS j) ν (εS j) (CS j) (BS j) (Xχ'S j) (GS j)) with hX'd
  set XS : ℕ → ℝ := fun j => EE j*x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j) with hXSd
  set X'S : ℕ → ℝ := fun j => EE j*x00 (nS j) ν (εS j) (CS j) (BS j) (Xχ'S j) (GS j) with hX'Sd
  have hsrc0 : ∀ j,0 ≤ x00 (nS j) ν (εS j) (CS j) (BS j) (XχS j) (GS j) := fun j => by
    have := hXχ0 j; have := hG0 j; unfold x00; positivity
  have hsrc0' : ∀ j,0 ≤ x00 (nS j) ν (εS j) (CS j) (BS j) (Xχ'S j) (GS j) := fun j => by
    have := hXχ'0 j; have := hG0 j; unfold x00; positivity
  have hX0 : ∀ j i l,0 ≤ X j i l := fun j => coarseB_nonneg (fun i => riseK_nonneg _ _ _ _ _ i) (hq0 j) (hsrc0 j)
  have hX'0 : ∀ j i l,0 ≤ X' j i l := fun j => coarseB_nonneg (fun i => riseK_nonneg _ _ _ _ _ i) (hq0 j) (hsrc0' j)
  have hXS0 : ∀ j,0 ≤ XS j := fun j => mul_nonneg (hEE0 j) (hsrc0 j)
  have hX'S0 : ∀ j,0 ≤ X'S j := fun j => mul_nonneg (hEE0 j) (hsrc0' j)
  have hXSc : Coarse nS XS := hEE.mul hn hXs
  have hX'Sc : Coarse nS X'S := hEE.mul hn hXs'
  have hXle : ∀ᶠ j in atTop,∀ i l : ℕ,i ≤ mS j → (l:ℝ) ≤ (cutDegree (nS j):ℝ)^8*cutU (nS j)^2+1 →
      X j i l ≤ XS j ∧ X' j i l ≤ X'S j := by
    filter_upwards [hKr0e,hrise,hq,hmk] with j h1 h2 h3 h4 i l hi hl
    have hi' : (i:ℝ) ≤ C2*(1+(cutDegree (nS j):ℝ)) := (Nat.cast_le.2 hi).trans h4
    have hk' : ∀ i' < i,0 ≤ riseK (nS j) ν (εS j) (CS j) (BS j) i' ∧ riseK (nS j) ν (εS j) (CS j) (BS j) i' ≤ Kr0S j :=
      fun i' hi'' => ⟨riseK_nonneg _ _ _ _ _ _,h2 i' (by omega)⟩
    exact ⟨(coarseB_le (hq0 j) (hsrc0 j) (hKr0 j) i l hk').trans
        (pw_exp_le (nS j) hC1 hC2 (hKr0 j) h1 (hq0 j) h3 (hsrc0 j) i l hi' hl),
      (coarseB_le (hq0 j) (hsrc0' j) (hKr0 j) i l hk').trans
        (pw_exp_le (nS j) hC1 hC2 (hKr0 j) h1 (hq0 j) h3 (hsrc0' j) i l hi' hl)⟩
  set Kr : ℕ → ℕ → ℝ := fun j l' => 2^(iS j+l')*Kr0S j^(iS j)*(b0S j*pS j*BS j)^l'*(XχS j*S0S j) with hKrd
  set KS : ℕ → ℝ := fun j => EE j*(XχS j*S0S j) with hKSd
  have hXc0 : ∀ j,0 ≤ XχS j*S0S j := fun j => mul_nonneg (hXχ0 j) (hS00 j)
  have hKr0' : ∀ j l',0 ≤ Kr j l' := fun j l' => by
    have := hKr0 j; have := hq0 j; have := hXc0 j; simp only [Kr]; positivity
  have hKS0 : ∀ j,0 ≤ KS j := fun j => mul_nonneg (hEE0 j) (hXc0 j)
  have hKrle : ∀ᶠ j in atTop,∀ l' ≤ lS j,Kr j l' ≤ KS j := by
    filter_upwards [hKr0e,hq,hiC] with j h1 h3 h4 l' hl'
    exact pw_exp_le (nS j) hC1 hC2 (hKr0 j) h1 (hq0 j) h3 (hXc0 j) (iS j) l' h4
      ((Nat.cast_le.2 hl').trans (hl8 j))
  set c1 : ℕ → ℝ := fun j => √(physRowConst ν^3)*EulerSum.mixedCost44 ν (CS j) with hc1d
  have hc10 : ∀ j,0 ≤ c1 j := fun j => mul_nonneg (Real.sqrt_nonneg _) (EulerSum.mixed_cost_pos (hCp j)).le
  set A00 : ℕ → ℝ := fun j => εS j*(2*(c1 j*(XχS j*GS j)*13)) with hA00d
  set Sb : ℕ → ℝ := fun j => εS j*((((2*mS j+3:ℕ):ℝ)+1)*(c1 j*XS j*13)) with hSbd
  set GGr : ℕ → ℝ := fun j => Real.exp (C1*(1+(cutDegree (nS j):ℝ)^9*cutU (nS j)^2)) with hGGrd
  set GG : ℕ → ℝ := fun j => Real.exp (C1*(1+(cutDegree (nS j):ℝ)^2*cutU (nS j))) with hGGd
  set AS : ℕ → ℝ := fun j => (3*GGr j)^(iS j)*(3*GG j)^(lS j)*(A00 j+Sb j) with hASd
  set Kt : ℕ → ℝ := fun j => 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν (CS j)) with hKtd
  set Aa : ℕ → ℕ → ℝ := fun j l' => twoA (A00 j) (εS j) (b0S j) (BS j) (SaS j) (nS j*BS j) (Kt j) (c1 j) (X j)
    (iS j) l' with hAad
  have hA000 : ∀ j,0 ≤ A00 j := fun j => by
    have := hε0 j; have := hc10 j; have := hXχ0 j; have := hG0 j; simp only [A00]; positivity
  have hSb0 : ∀ j,0 ≤ Sb j := fun j => by
    have := hε0 j; have := hc10 j; have := hXS0 j; simp only [Sb]; positivity
  have hGG1 : ∀ j,1 ≤ GG j := fun j => Real.one_le_exp (by
    have := cutU_nonneg (nS j); have := (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS j))); positivity)
  have hGGr1 : ∀ j,1 ≤ GGr j := fun j => Real.one_le_exp (by
    have := cutU_nonneg (nS j); have := (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS j))); positivity)
  have hAS0 : ∀ j,0 ≤ AS j := fun j => by
    have := hGG1 j; have := hGGr1 j; have := hA000 j; have := hSb0 j; simp only [AS]; positivity
  have hAa0 : ∀ j l',0 ≤ Aa j l' := fun j l' => twoA_nonneg _ _ _ (hA000 j) (hε0 j) (hB0 j) (hSa0 j) (hc10 j)
    (hX0 j) (iS j) l'
  have hAale : ∀ᶠ j in atTop,∀ l' ≤ lS j,Aa j l' ≤ AS j := by
    filter_upwards [hG1,hG2,hXle] with j g1 g2 xl l' hl'
    have t := twoA_le (iS j) (lS j) (hA000 j) (hε0 j) (hB0 j) (hSa0 j) (hc10 j) (hX0 j) (hGGr1 j) (hGG1 j) (hSb0 j)
      (fun i' hi' => g1 i' (hi'.trans (hiS j))) (fun i' hi' => g2 i' (hi'.trans (hiS j).le))
      (fun i' l'' hi' hl'' => by
        have x := (xl i' l'' (by have := hiS j; omega) ((Nat.cast_le.2 hl'').trans (hl8 j))).1
        have hc : (((2*i'+3:ℕ):ℝ)+1) ≤ (((2*mS j+3:ℕ):ℝ)+1) := by
          have : (i':ℝ) ≤ mS j := by have := hiS j; exact_mod_cast (by omega : i' ≤ mS j)
          push_cast; linarith
        have := hε0 j; have := hc10 j; have := hX0 j i' l''
        simp only [Sb]
        gcongr) (iS j) l' le_rfl hl'
    refine t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [hGG1 j]) hl') (by have := hGGr1 j; positivity))
      (by linarith [hA000 j,hSb0 j]))
  -- the two-leg bound is `ε` times a coarse factor
  set W : ℕ → ℝ := fun j => 2*(c1 j*(XχS j*GS j)*13)+(((2*mS j+3:ℕ):ℝ)+1)*(c1 j*XS j*13) with hWd
  have hc1c : Coarse nS c1 := (Coarse.const hn _).mul hn (coarse_mixed hn ν hCp hC)
  have hm4 : Coarse nS (fun j => (((2*mS j+3:ℕ):ℝ)+1)) :=
    ((hmS.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 4)).mono
      (Eventually.of_forall fun j => le_of_eq (by push_cast; ring_nf))
  have hWc : Coarse nS W := ((Coarse.const hn 2).mul hn ((hc1c.mul hn hGc).mul hn (Coarse.const hn 13))).add hn
    (hm4.mul hn ((hc1c.mul hn hXSc).mul hn (Coarse.const hn 13)))
  have hW0 : ∀ j,0 ≤ W j := fun j => by
    have := hc10 j; have := hXχ0 j; have := hG0 j; have := hXS0 j; simp only [W]; positivity
  set E1 := 80*((C2+1)*(2+C1)) with hE1
  have hEE1 : Coarse nS (fun j => Real.exp (E1*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3))) :=
    coarse_of_le_exp hn (C:=E1) (by positivity) (Eventually.of_forall fun j => by rw [abs_of_pos (Real.exp_pos _)])
  have hAneg : Negl nS (fun j => AS j*(nS j:ℝ)^((9:ℝ)/20)) := by
    refine ((negl_rpow (nS:=nS) ((1:ℝ)/20) (by norm_num)).mul_coarse hn
      (((Coarse.const hn (Real.sqrt ℓ1)).mul hn hEE1).mul hn hWc)).mono ?_
    filter_upwards [hiC,npos_eventually hn] with j hi hn1
    have n1 : 0 < nS j := by exact_mod_cast (show (0:ℝ) < nS j by linarith)
    have hN : ((iS j+lS j:ℕ):ℝ) ≤ (C2+1)*(1+(cutDegree (nS j):ℝ)+(cutDegree (nS j):ℝ)^8*cutU (nS j)^2) := by
      have := hl8 j
      have k0 := (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS j)))
      have : 0 ≤ (cutDegree (nS j):ℝ)^8*cutU (nS j)^2 := by have := cutU_nonneg (nS j); positivity
      push_cast; nlinarith
    have p3 := pow3_exp_le2 (nS j) (iS j) (lS j) hC1 hC2 (le_trans zero_le_one (hGGr1 j))
      (le_trans zero_le_one (hGG1 j)) le_rfl le_rfl hi (hl8 j)
    have ee := eps_rpow_le n1 (hε0 j) (hnε j)
    have e : A00 j+Sb j = εS j*W j := by simp only [A00,Sb,W]; ring
    have r0 : 0 ≤ (nS j:ℝ)^((9:ℝ)/20) := by positivity
    rw [abs_of_nonneg (mul_nonneg (hAS0 j) r0),abs_of_nonneg (by have := hW0 j; positivity)]
    simp only [AS]
    rw [e]
    calc (3*GGr j)^(iS j)*(3*GG j)^(lS j)*(εS j*W j)*(nS j:ℝ)^((9:ℝ)/20)
        = (3*GGr j)^(iS j)*(3*GG j)^(lS j)*W j*(εS j*(nS j:ℝ)^((9:ℝ)/20)) := by ring
      _ ≤ Real.exp (E1*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3))*W j*(Real.sqrt ℓ1*(nS j:ℝ)^(-((1:ℝ)/20))) := by
          have := hε0 j; have := hW0 j
          exact mul_le_mul (mul_le_mul_of_nonneg_right p3 (hW0 j)) ee (by positivity)
            (mul_nonneg (Real.exp_pos _).le (hW0 j))
      _ = (nS j:ℝ)^(-((1:ℝ)/20))*(Real.sqrt ℓ1*Real.exp (E1*(1+(cutDegree (nS j):ℝ)^11*cutU (nS j)^3))*W j) := by ring
  -- the generator bound
  set Rc : ℕ → ℝ := fun j => raiseCost ν (2*mS j+3) with hRcd
  have hRc : Coarse nS Rc := coarse_raiseCost hn ν (dS := fun j => 2*mS j+3)
    (((hmS.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 3)).mono
      (Eventually.of_forall fun j => le_of_eq (by push_cast; ring_nf)))
  set KdB : ℕ → ℝ := fun j => XS j+(X'S j+KscS j*XS j+XχS j*S0S j/Real.sqrt (nS j)+Real.sqrt (b0S j)*Rc j*XS j+
    b0S j*pS j*XS j) with hKdBd
  have hKdBc : Coarse nS KdB := hXSc.add hn ((((hX'Sc.add hn (hKsc.mul hn hXSc)).add hn hXc).add hn
    (((Coarse.sqrt' hn hb0c).mul hn hRc).mul hn hXSc)).add hn ((hb0c.mul hn hp).mul hn hXSc))
  set RF : ℕ → ℝ := fun j => recF (nS j) ν (εS j) (X j) (X' j) (scS j) (b0S j) (pS j) (XχS j) (S0S j)
    (iS j) (lS j) with hRFd
  have hRF : ∀ᶠ j in atTop,0 ≤ RF j ∧ RF j ≤ KdB j := by
    filter_upwards [npos_eventually hn,hXle] with j h1 xl
    have n1 : 1 ≤ nS j := by exact_mod_cast h1
    have hs0 := hsc j (iS j) (hiS j).le
    exact recF_le' n1 (iS j) (lS j) (hε0 j) (hb00 j) (hp0 j) (hXc0 j) (Real.sqrt_nonneg _)
      ⟨hX0 j _ _,(xl (iS j) (lS j) (hiS j).le (hl8 j)).1⟩ ⟨hX'0 j _ _,(xl (iS j) (lS j) (hiS j).le (hl8 j)).2⟩
      (by rw [abs_of_nonneg hs0.1]; exact hs0.2)
      (fun _ => ⟨hX0 j _ _,(xl (iS j-1) (lS j) (by have := hiS j; omega) (hl8 j)).1⟩)
      (fun _ => ⟨hX0 j _ _,(xl (iS j) (lS j-1) (hiS j).le ((Nat.cast_le.2 (Nat.sub_le _ _)).trans (hl8 j))).1⟩)
      (fun _ => raiseCost_mono ν (by have := hiS j; omega))
  have hKd : Coarse nS (fun j => |RF j|) := hKdBc.mono (by
    filter_upwards [hRF] with j h
    rw [abs_abs,abs_of_nonneg h.1,abs_of_nonneg (h.1.trans h.2)]; exact h.2)
  have hCd : ∀ j,|RF j|/Real.sqrt (nS j) ≤ |RF j| *(nS j:ℝ)^(-((1:ℝ)/2)) := fun j => le_of_eq (by
    rw [Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg (Nat.cast_nonneg _)])
  have hi' : Coarse nS (fun j => (iS j:ℝ)) := hmS.mono (Eventually.of_forall fun j => by
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (hiS j).le)
  have hk' : ∀ᶠ j in atTop,(iS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1) := by
    filter_upwards [hk] with j h
    have : (iS j:ℝ) ≤ mS j := by exact_mod_cast (hiS j).le
    linarith
  have hs' : Coarse nS (fun j => scS j (iS j+1)) := hKsc.mono (Eventually.of_forall fun j => by
    have h := hsc j (iS j+1) (hiS j)
    rw [abs_of_nonneg h.1,abs_of_nonneg (h.1.trans h.2)]; exact h.2)
  have hZs : Coarse nS (fun j => X j (iS j) (lS j)) := hXSc.mono (by
    filter_upwards [hXle] with j xl
    rw [abs_of_nonneg (hX0 j _ _),abs_of_nonneg (hXS0 j)]; exact (xl _ _ (hiS j).le (hl8 j)).1)
  have hZd : Coarse nS (fun j => X' j (iS j) (lS j)) := hX'Sc.mono (by
    filter_upwards [hXle] with j xl
    rw [abs_of_nonneg (hX'0 j _ _),abs_of_nonneg (hX'S0 j)]; exact (xl _ _ (hiS j).le (hl8 j)).2)
  have hZ1 : Coarse nS (fun j => X j (iS j+1) (lS j)) := hXSc.mono (by
    filter_upwards [hXle] with j xl
    rw [abs_of_nonneg (hX0 j _ _),abs_of_nonneg (hXS0 j)]; exact (xl _ _ (hiS j) (hl8 j)).1)
  have hC0 : Coarse nS (fun j => Lk*mcS j*(a0^4*σ^2)) :=
    ((Coarse.const hn Lk).mul hn hmc).mul hn (Coarse.const hn _)
  have key := negl_descE hn ν iS lS (A:=A) (Cs:=Cs) (μs:=μs) hσ ha0 hk' hi' Cl κ μ hCl hμ
    b0S (fun j => scS j (iS j+1)) BS (fun j => X j (iS j) (lS j)) (fun j => X' j (iS j) (lS j))
    (fun j => |RF j|/Real.sqrt (nS j)) (fun j => |RF j|) (fun j => Lk*mcS j*(a0^4*σ^2)) CS
    (fun j => (nS j:ℝ)^((1:ℝ)/20)) SaS εS δS KδS (fun j => X j (iS j+1) (lS j)) aiS XS AS KS
    (fun j => kerG Lk (mcS j) a0 σ)
    (fun j l' => min (X j (iS j) (min l' (lS j))) (XS j)) (fun j l' => min (Aa j (min l' (lS j))) (AS j))
    (fun j _ => min (Kr j (lS j)) (KS j))
    hb00 hb0c hs' hB0 hB he (fun j => hX0 j _ _) hZs hZd hKd (fun j => by positivity) hCd hC0
    (negl_kerG_tail' hn hLk hmc0 hmc hUB) (coarse_kerG_head' hn hLk hmc0 hmc) hCp hC
    (fun j => by positivity) (Eventually.of_forall fun j => le_rfl) (negl_locCut hn hCl hκ hμ) hXSc
    (fun j l' => ⟨le_min (hX0 j _ _) (hXS0 j),min_le_right _ _⟩)
    (fun j l' => ⟨le_min (hAa0 j _) (hAS0 j),min_le_right _ _⟩) hAneg ((hEE.mul hn hXc).mono (Eventually.of_forall fun j =>
      le_of_eq (congrArg abs (by simp only [KS]; ring))))
    (fun j l' => ⟨le_min (hKr0' j _) (hKS0 j),min_le_right _ _⟩) hSa0
    (coarse_insW hn iS lS hC3 hC2 hSa0 hSa hiC (Eventually.of_forall fun j => (hlS j).trans (hP j)))
    (negl_eps hn hℓ hnε) hKδ hδ0 hδ hZ1 hai
  refine key.mono ?_
  filter_upwards [hXle,hAale,hKrle,hRF] with j xl al kl rf
  refine le_of_eq (congrArg abs ?_)
  have r1 : ∀ l' ≤ lS j,min (X j (iS j) (min l' (lS j))) (XS j) = X j (iS j) l' := fun l' hl' => by
    rw [min_eq_left hl',min_eq_left (xl _ _ (hiS j).le ((Nat.cast_le.2 hl').trans (hl8 j))).1]
  have r2 : ∀ l' ≤ lS j,min (Aa j (min l' (lS j))) (AS j) = Aa j l' := fun l' hl' => by
    rw [min_eq_left hl',min_eq_left (al _ hl')]
  have r3 : min (Kr j (lS j)) (KS j) = Kr j (lS j) := min_eq_left (kl _ le_rfl)
  have r4 : |RF j|  = RF j := abs_of_nonneg rf.1
  have r1m : ∀ m,min (X j (iS j) (min (lS j-(m+1)) (lS j))) (XS j) = X j (iS j) (lS j-(m+1)) :=
    fun m => r1 _ (Nat.sub_le _ _)
  have r2m : ∀ m,min (Aa j (min (lS j-(m+1)) (lS j))) (AS j) = Aa j (lS j-(m+1)) :=
    fun m => r2 _ (Nat.sub_le _ _)
  simp only [r1 _ le_rfl,r2 _ le_rfl,r3,r4,r1m,r2m]
  rfl

end
end SlabHeat3D
