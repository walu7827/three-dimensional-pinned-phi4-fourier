import SlabHeat3D.M4DampTotal
import SlabHeat3D.M4SubExp
import SlabHeat3D.M4K8Sum
import SlabHeat3D.M4TestScales
import SlabHeat3D.M4EnergyScales
import SlabHeat3D.M4GeomExp

/-!
# M4: the artificial damping is small along the sequence

pr:dir-energy, end: "Ignoring additive errors, `L_{k+h-1}^{1/2}\le L_k^{1/2}C_1^h\exp(-\sum(7/5)^{i-1})`,
and passing to `s_{k+h}\int\|Z_{k+h}\|` costs a further `C\sqrt{B_*s_{k+h}}`. … The additive errors are
iterated separately; all factors are bounded, `m=k+O(\log k)` and `s_m\le e^{Ck^8}`, so they stay in
`η_*`."

`damp_term_le`: each read-back `e^{c(i+2)}R_h` (`R_h`=`dampR`, `i=k+h`, `h\le h_*`) is at most
`T_1+T_2`, where `T_1` carries `\sqrt{L_k}` with factors `e^{O(\log k)}` and `T_2` carries `\sqrt e` with
`e^{(7/5)^{h-1}}\le e^{\frac75(k^8+1)}` (`pow75_le`). `damp_seq_small`: if `L_k\le D(1+k)^2e^{-2c_2k}`
(the uniform energy bound) with `c<c_2`, and `e` is `K8Small` (`grsum_seq`), the sum over the levels is
`ExpSmall`.
-/

namespace SlabHeat3D
open Filter Topology Finset FiniteMin

variable {nS : ℕ → ℕ}

/-- **One level of the damping read-back.** -/
theorem damp_term_le (n : ℕ) {C c e B l0 : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (he : 0 ≤ e) (hB : 0 ≤ B) (hl0 : 0 ≤ l0)
    {h : ℕ} (h1 : 1 ≤ h) (hH : h ≤ hStar n) :
    Real.exp (c*((cutDegree n+h+2:ℕ):ℝ))*dampR (penJ n) C e B l0 h ≤
      Real.exp (c*((cutDegree n+hStar n+2:ℕ):ℝ))*Real.sqrt (2*B*((2*(cutDegree n+hStar n)+4:ℕ):ℝ))*
        (max 1 (Real.sqrt (2*C))^(hStar n)*Real.exp (5/2)*Real.sqrt l0+
          Real.exp (7/5*((cutDegree n:ℝ)^8+1))*((hStar n:ℝ)*max 1 (Real.sqrt (2*C))^(hStar n)*Real.sqrt e)) := by
  set Kc := max 1 (Real.sqrt (2*C)) with hKcd
  have hK1 : 1 ≤ Kc := le_max_left _ _
  have hK0 : 0 ≤ Kc := by linarith
  have hhm : h-1 ≤ penN n := by have := hStar_le n; omega
  have hp : (7/5:ℝ)^(h-1) ≤ 7/5*((cutDegree n:ℝ)^8+1) :=
    (pow_le_pow_right₀ (by norm_num) hhm).trans (pow75_le n)
  have hp0 : 0 ≤ (7/5:ℝ)^(h-1) := by positivity
  unfold dampR
  rw [← mul_assoc]
  have hpj : penJ n h ≤ ((2*(cutDegree n+hStar n)+4:ℕ):ℝ) := by
    unfold penJ; exact_mod_cast (by omega : 2*(cutDegree n+h)+4 ≤ 2*(cutDegree n+hStar n)+4)
  have hsk : Real.sqrt (2*C)^(h-1) ≤ Kc^(hStar n) :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _).trans (pow_le_pow_right₀ hK1 (by omega))
  have hhH : (h:ℝ) ≤ hStar n := by exact_mod_cast hH
  have hkh : Kc^h ≤ Kc^(hStar n) := pow_le_pow_right₀ hK1 hH
  have hcc : ((cutDegree n+h+2:ℕ):ℝ) ≤ ((cutDegree n+hStar n+2:ℕ):ℝ) := by
    exact_mod_cast (by omega : cutDegree n+h+2 ≤ cutDegree n+hStar n+2)
  gcongr
  all_goals first | exact hpj | exact hsk | exact hhH | exact hkh | exact hcc | exact hp | linarith
theorem lin_le_k8 {x : ℝ} (hx : 0 ≤ x) : 1+x ≤ 2*(x^8+1) := by
  rcases le_total x 1 with h | h
  · have := pow_nonneg hx 8; linarith
  · have : x ≤ x^8 := by
      calc x = x^1 := (pow_one x).symm
        _ ≤ x^8 := pow_le_pow_right₀ h (by norm_num)
    linarith

/-- **The damping read-back is `ExpSmall` along the sequence.** -/
theorem damp_seq_small (hn : Tendsto nS atTop atTop) {C c c2 D : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hcc : c<c2)
    (hD : 0 ≤ D) (ℓ0S eS : ℕ → ℝ) (hℓ0 : ∀ k,0 ≤ ℓ0S k)
    (hℓ : ∀ᶠ k in atTop,ℓ0S k ≤ D*(1+(cutDegree (nS k):ℝ))^2*Real.exp (-(2*c2*cutDegree (nS k))))
    (he0 : ∀ k,0 ≤ eS k) (he : K8Small nS eS) :
    ExpSmall nS (fun k => ∑ x ∈ range (hStar (nS k)),Real.exp (c*((cutDegree (nS k)+(x+1)+2:ℕ):ℝ))*
      dampR (penJ (nS k)) C (eS k) (testB (nS k)) (ℓ0S k) (x+1)) := by
  set Kc := max 1 (Real.sqrt (2*C)) with hKcd
  have hK1 : 1 ≤ Kc := le_max_left _ _
  have hK0 : 0 ≤ Kc := by linarith
  -- the two parts
  set G1 : ℕ → ℝ := fun k => (34*(1+(cutDegree (nS k):ℝ)))*(Real.exp (2*c)*Real.exp c^(hStar (nS k)))*
    (12*(1+(cutDegree (nS k):ℝ)))*Kc^(hStar (nS k))*Real.exp (5/2)*(Real.sqrt D*(1+(cutDegree (nS k):ℝ))) with hG1d
  set g : ℕ → ℝ := fun k => (hStar (nS k):ℝ)*Real.exp (c*((cutDegree (nS k)+hStar (nS k)+2:ℕ):ℝ))*
    Real.sqrt (2*testB (nS k)*((2*(cutDegree (nS k)+hStar (nS k))+4:ℕ):ℝ))*
    Real.exp (7/5*((cutDegree (nS k):ℝ)^8+1))*((hStar (nS k):ℝ)*Kc^(hStar (nS k))) with hgd
  -- the sizes
  have hH34 : ∀ n,(hStar n:ℝ) ≤ 34*(1+(cutDegree n:ℝ)) := fun n => by
    have := mTest_lin n; unfold mTest at this; push_cast at this
    have := Nat.cast_nonneg (α:=ℝ) (cutDegree n); linarith
  have hHlog : ∀ n,(hStar n:ℝ) ≤ 32*Real.log (1+(cutDegree n:ℝ))+2 := fun n => by
    have h1 : (hStar n:ℝ) ≤ penN n+1 := by exact_mod_cast hStar_le n
    have h2 := penN_le n
    rw [add_comm (cutDegree n:ℝ) 1] at h2; linarith
  have hS : ∀ n,Real.sqrt (2*testB n*((2*(cutDegree n+hStar n)+4:ℕ):ℝ)) ≤ 12*(1+(cutDegree n:ℝ)) := fun n => by
    have hk : (0:ℝ) ≤ cutDegree n := Nat.cast_nonneg _
    have hB := testB_le n
    have hB1 := one_le_testB n
    have hj : ((2*(cutDegree n+hStar n)+4:ℕ):ℝ) ≤ 72*(1+(cutDegree n:ℝ)) := by
      push_cast; linarith [hH34 n]
    rw [Real.sqrt_le_left (by positivity)]
    have : 2*testB n*((2*(cutDegree n+hStar n)+4:ℕ):ℝ) ≤ 2*(1+(cutDegree n:ℝ))*(72*(1+(cutDegree n:ℝ))) :=
      mul_le_mul (by linarith) hj (Nat.cast_nonneg _) (by positivity)
    nlinarith
  -- part 1 is `ExpSmall`
  have hP1 : ExpSmall nS (fun k => G1 k*cutError (c2-c) (nS k)) := by
    refine (expSmall_cutError (nS:=nS) (c2-c) (by linarith)).mul_subExp ?_
    have l1 := subExp_lin hn (g:=fun k => 34*(1+(cutDegree (nS k):ℝ))) (C:=34) (by norm_num)
      (Eventually.of_forall fun k => by rw [abs_of_nonneg (by positivity)])
    have l2 := (SubExp.const hn (Real.exp (2*c))).mul (subExp_pow_log hn (g:=fun k => Real.exp c^(hStar (nS k)))
      (K:=Real.exp c) (A:=32) (A':=2) (Real.one_le_exp hc) (by norm_num) (fun k => hStar (nS k))
      (Eventually.of_forall fun k => hHlog _) (Eventually.of_forall fun k => by rw [abs_of_nonneg (by positivity)]))
    have l3 := subExp_lin hn (g:=fun k => 12*(1+(cutDegree (nS k):ℝ))) (C:=12) (by norm_num)
      (Eventually.of_forall fun k => by rw [abs_of_nonneg (by positivity)])
    have l4 := subExp_pow_log hn (g:=fun k => Kc^(hStar (nS k))) (K:=Kc) (A:=32) (A':=2) hK1 (by norm_num)
      (fun k => hStar (nS k)) (Eventually.of_forall fun k => hHlog _)
      (Eventually.of_forall fun k => by rw [abs_of_nonneg (by positivity)])
    have l5 := SubExp.const hn (nS:=nS) (Real.exp (5/2))
    have l6 := subExp_lin hn (g:=fun k => Real.sqrt D*(1+(cutDegree (nS k):ℝ))) (C:=Real.sqrt D) (Real.sqrt_nonneg _)
      (Eventually.of_forall fun k => by rw [abs_of_nonneg (by positivity)])
    exact (((((l1.mul l2).mul l3).mul l4).mul l5).mul l6).mono (Eventually.of_forall fun k => le_rfl)
  -- part 2 is `K8Small`
  have hP2 : ExpSmall nS (fun k => g k*Real.sqrt |eS k|) := by
    set A := 34+36*c+12+34+34*Real.log Kc with hAd
    have hlK : 0 ≤ Real.log Kc := Real.log_nonneg hK1
    refine (he.sqrt.mul_exp (C0:=2*A+7/5) (by positivity) (Eventually.of_forall fun k => ?_)).expSmall
    set x := (cutDegree (nS k):ℝ)
    have hx : 0 ≤ x := Nat.cast_nonneg _
    set L := 1+x
    have hH := hH34 (nS k)
    have hH0 : (0:ℝ) ≤ hStar (nS k) := Nat.cast_nonneg _
    have e1 : (hStar (nS k):ℝ) ≤ Real.exp (34*L) := hH.trans ((le_of_lt (lt_add_one _)).trans (Real.add_one_le_exp _))
    have e2 : Real.exp (c*((cutDegree (nS k)+hStar (nS k)+2:ℕ):ℝ)) ≤ Real.exp (36*c*L) := by
      refine Real.exp_le_exp.2 ?_
      have : ((cutDegree (nS k)+hStar (nS k)+2:ℕ):ℝ) ≤ 36*L := by push_cast; linarith
      nlinarith
    have e3 : Real.sqrt (2*testB (nS k)*((2*(cutDegree (nS k)+hStar (nS k))+4:ℕ):ℝ)) ≤ Real.exp (12*L) :=
      (hS (nS k)).trans ((le_of_lt (lt_add_one _)).trans (Real.add_one_le_exp _))
    have e4 : Kc^(hStar (nS k)) ≤ Real.exp (34*Real.log Kc*L) := by
      rw [show Kc^(hStar (nS k))=Real.exp ((hStar (nS k):ℝ)*Real.log Kc) by
        rw [Real.exp_nat_mul,Real.exp_log (by linarith)]]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hL8 := lin_le_k8 hx
    rw [abs_of_nonneg (by positivity)]
    calc g k ≤ Real.exp (34*L)*Real.exp (36*c*L)*Real.exp (12*L)*Real.exp (7/5*(x^8+1))*
          (Real.exp (34*L)*Real.exp (34*Real.log Kc*L)) := by
          simp only [g]; gcongr
      _ = Real.exp (A*L+7/5*(x^8+1)) := by simp only [← Real.exp_add]; congr 1; rw [hAd]; ring
      _ ≤ _ := by
        have hA0 : 0 ≤ A := by positivity
        exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hL8 hA0])
  -- the sum is below the two parts
  refine (hP1.add hn hP2).mono ?_
  filter_upwards [hℓ] with k hk
  set x := (cutDegree (nS k):ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hB0 : 0 ≤ testB (nS k) := by linarith [one_le_testB (nS k)]
  have hterm : ∀ y ∈ range (hStar (nS k)),Real.exp (c*((cutDegree (nS k)+(y+1)+2:ℕ):ℝ))*
      dampR (penJ (nS k)) C (eS k) (testB (nS k)) (ℓ0S k) (y+1) ≤
      Real.exp (c*((cutDegree (nS k)+hStar (nS k)+2:ℕ):ℝ))*Real.sqrt (2*testB (nS k)*((2*(cutDegree (nS k)+hStar (nS k))+4:ℕ):ℝ))*
        (Kc^(hStar (nS k))*Real.exp (5/2)*Real.sqrt (ℓ0S k)+
          Real.exp (7/5*(x^8+1))*((hStar (nS k):ℝ)*Kc^(hStar (nS k))*Real.sqrt (eS k))) := fun y hy =>
    damp_term_le (nS k) hC hc (he0 k) hB0 (hℓ0 k) (by omega) (by have := mem_range.1 hy; omega)
  have hnn : ∀ y ∈ range (hStar (nS k)),0 ≤ Real.exp (c*((cutDegree (nS k)+(y+1)+2:ℕ):ℝ))*
      dampR (penJ (nS k)) C (eS k) (testB (nS k)) (ℓ0S k) (y+1) := fun y _ => by
    unfold dampR; have := hℓ0 k; have := he0 k; positivity
  have hsum := sum_le_sum hterm
  rw [sum_const,card_range,nsmul_eq_mul] at hsum
  rw [abs_of_nonneg (sum_nonneg hnn)]
  -- the start bound
  have hsl : Real.exp (c*x)*Real.sqrt (ℓ0S k) ≤ Real.sqrt D*(1+x)*cutError (c2-c) (nS k) := by
    have h1 : Real.sqrt (ℓ0S k) ≤ Real.sqrt D*(1+x)*Real.exp (-(c2*x)) := by
      rw [Real.sqrt_le_left (by positivity),mul_pow,mul_pow,Real.sq_sqrt hD,← Real.exp_nat_mul]
      refine hk.trans (le_of_eq ?_); push_cast; ring_nf
    calc Real.exp (c*x)*Real.sqrt (ℓ0S k) ≤ Real.exp (c*x)*(Real.sqrt D*(1+x)*Real.exp (-(c2*x))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.sqrt D*(1+x)*(Real.exp (c*x)*Real.exp (-(c2*x))) := by ring
      _ = _ := by
        rw [← Real.exp_add]; unfold cutError; congr 2; ring
  have hE : Real.exp (c*((cutDegree (nS k)+hStar (nS k)+2:ℕ):ℝ))=Real.exp (2*c)*Real.exp c^(hStar (nS k))*Real.exp (c*x) := by
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]; congr 1; push_cast; ring
  have hp1 : (hStar (nS k):ℝ)*(Real.exp (c*((cutDegree (nS k)+hStar (nS k)+2:ℕ):ℝ))*
      Real.sqrt (2*testB (nS k)*((2*(cutDegree (nS k)+hStar (nS k))+4:ℕ):ℝ))*(Kc^(hStar (nS k))*Real.exp (5/2)*Real.sqrt (ℓ0S k))) ≤
      G1 k*cutError (c2-c) (nS k) := by
    rw [hE]
    have e : (hStar (nS k):ℝ)*(Real.exp (2*c)*Real.exp c^(hStar (nS k))*Real.exp (c*x)*
        Real.sqrt (2*testB (nS k)*((2*(cutDegree (nS k)+hStar (nS k))+4:ℕ):ℝ))*(Kc^(hStar (nS k))*Real.exp (5/2)*Real.sqrt (ℓ0S k)))=
        (hStar (nS k):ℝ)*(Real.exp (2*c)*Real.exp c^(hStar (nS k)))*
        Real.sqrt (2*testB (nS k)*((2*(cutDegree (nS k)+hStar (nS k))+4:ℕ):ℝ))*Kc^(hStar (nS k))*Real.exp (5/2)*
        (Real.exp (c*x)*Real.sqrt (ℓ0S k)) := by ring
    rw [e]
    have e' : G1 k*cutError (c2-c) (nS k)=(34*(1+x))*(Real.exp (2*c)*Real.exp c^(hStar (nS k)))*
        (12*(1+x))*Kc^(hStar (nS k))*Real.exp (5/2)*(Real.sqrt D*(1+x)*cutError (c2-c) (nS k)) := by
      simp only [G1]; ring
    rw [e']
    have hcE : 0 ≤ Real.exp (c*x)*Real.sqrt (ℓ0S k) := by positivity
    gcongr
    · exact hH34 _
    · exact hS _
  have hp2 : (hStar (nS k):ℝ)*(Real.exp (c*((cutDegree (nS k)+hStar (nS k)+2:ℕ):ℝ))*
      Real.sqrt (2*testB (nS k)*((2*(cutDegree (nS k)+hStar (nS k))+4:ℕ):ℝ))*
      (Real.exp (7/5*(x^8+1))*((hStar (nS k):ℝ)*Kc^(hStar (nS k))*Real.sqrt (eS k)))) =
      g k*Real.sqrt |eS k| := by
    rw [abs_of_nonneg (he0 k)]; simp only [g]; ring
  have hG0 : 0 ≤ G1 k*cutError (c2-c) (nS k) := by
    simp only [G1]; unfold cutError; positivity
  have hg0 : 0 ≤ g k*Real.sqrt |eS k| := by simp only [g]; positivity
  rw [abs_of_nonneg (add_nonneg hG0 hg0)]
  nlinarith

end SlabHeat3D
