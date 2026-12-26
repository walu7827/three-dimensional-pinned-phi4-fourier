import SlabHeat3D.M4LastInsSeq
import SlabHeat3D.M4K8Small

/-!
# M4: the last insertion is below every `e^{-Ck^8}`

pr:dir-energy iterates the additive errors of le:gr-sum through the penalty chain, which costs
`e^{Ck^8}`; growing.tex, le:gr-sum: "This absorbs the later factor `\exp(Ck^8+O(d_*))` because
`P_*/k^8\to\infty`". `k8Small_polyExp_Pstar`: `f2^{-P_*}` is `K8Small` for `f` of degree `\le8`,
since `P_*\ge k^8\log(2+k)^2`. `k8Small_lastInsB`: the last insertion bound `lastInsB` of
`last_ins_slab` is `K8Small` under the hypotheses of `expSmall_lastInsB`.
-/

namespace SlabHeat3D
open Finset Filter Topology

variable {nS : ℕ → ℕ}

theorem kpow8_le {x : ℝ} (hx : 1 ≤ x) : (1+x)^8 ≤ 2^8*x^8 := by
  have : 1+x ≤ 2*x := by linarith
  calc (1+x)^8 ≤ (2*x)^8 := pow_le_pow_left₀ (by linarith) this 8
    _ = _ := by ring

/-- **`f2^{-P_*}` is `K8Small` for `f` of degree `\le8`.** -/
theorem k8Small_polyExp_Pstar (hn : Tendsto nS atTop atTop) {a : ℕ} (ha : a ≤ 8) {f : ℕ → ℝ}
    (hf : PolyExp nS a f) : K8Small nS (fun k => f k*(2:ℝ)^(-(Pstar (nS k):ℤ))) := by
  obtain ⟨C,hC,h1⟩ := hf.deg ha
  intro C' hC'
  have hu : Tendsto (fun k => cutU (nS k)) atTop atTop := by
    unfold cutU
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 (cutDegree_seq hn))
  set A := (2^8*C+2*C'+1)/Real.log 2
  filter_upwards [h1,(cutDegree_seq hn).eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop (max 1 A))] with k hk hk1 hku
  set K := (cutDegree (nS k):ℝ)
  set u := cutU (nS k)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hku
  have huA : A ≤ u := (le_max_right _ _).trans hku
  have hK8 : 1 ≤ K^8 := one_le_pow₀ hk1
  have hP : K^8*u^2 ≤ (Pstar (nS k):ℝ) := Nat.le_ceil _
  have h2 : (2:ℝ)^(-(Pstar (nS k):ℤ))=Real.exp (-(Real.log 2*(Pstar (nS k):ℝ))) := by
    rw [zpow_neg,zpow_natCast,Real.exp_neg,← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num)]
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<(2:ℝ)^(-(Pstar (nS k):ℤ))),h2]
  refine (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e1 : C*(1+K)^8 ≤ 2^8*C*K^8 := by
    have := mul_le_mul_of_nonneg_left (kpow8_le hk1) hC; linarith
  have e2 : (2^8*C+2*C'+1)*K^8 ≤ Real.log 2*(K^8*u^2) := by
    have hA : 2^8*C+2*C'+1 ≤ Real.log 2*u := by
      have := mul_le_mul_of_nonneg_left huA hl2.le
      simp only [A] at this; rwa [mul_div_cancel₀ _ hl2.ne'] at this
    have : Real.log 2*u ≤ Real.log 2*u^2 := mul_le_mul_of_nonneg_left (by nlinarith) hl2.le
    nlinarith
  have e3 : Real.log 2*(K^8*u^2) ≤ Real.log 2*(Pstar (nS k):ℝ) := mul_le_mul_of_nonneg_left hP hl2.le
  nlinarith

theorem k8Small_lastInsB (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) {C2 Cγ b1 σ Bd A0 : ℝ}
    (hC2 : 0 ≤ C2) (hCγ : 0 ≤ Cγ) (hb1 : 0 ≤ b1) (hBd : 0 ≤ Bd) (hA0 : 0 ≤ A0)
    (hi : ∀ᶠ k in atTop,(iS k:ℝ) ≤ C2*(1+(cutDegree (nS k):ℝ))) (him : ∀ᶠ k in atTop,iS k ≤ mStar (nS k)+1)
    {b0S γS c1S ES pS qS BS : ℕ → ℝ}
    (hb0 : ∀ k,0 ≤ b0S k ∧ b0S k ≤ b1) (hγ0 : ∀ k,0 ≤ γS k) (hγ : ∀ᶠ k in atTop,γS k ≤ Cγ*((2*iS k+4:ℕ):ℝ))
    (hp0 : ∀ k,0 ≤ pS k) (hp : ∀ᶠ k in atTop,pS k ≤ ((2*iS k+4:ℕ):ℝ)*Bd) (hq0 : ∀ k,0 ≤ qS k)
    (hq : Negl nS qS)
    (ha0 : ∀ k,0 ≤ lastInsA (b0S k) (c1S k) (ES k) (qS k) (iS k) (Pstar (nS k)))
    (ha : ∀ᶠ k in atTop,lastInsA (b0S k) (c1S k) (ES k) (qS k) (iS k) (Pstar (nS k)) ≤ A0)
    (hB0 : ∀ k,0 ≤ BS k) (hB : ∀ᶠ k in atTop,BS k ≤ cutDegree (nS k)) :
    K8Small nS (fun k => lastInsB (b0S k) σ (c1S k) (γS k) (ES k) (pS k) (qS k) (BS k) (iS k) (Pstar (nS k))) := by
  set Aj := 2*C2+4
  have hAj : 0 ≤ Aj := by positivity
  have hj : ∀ᶠ k in atTop,((2*iS k+4:ℕ):ℝ) ≤ Aj*(1+(cutDegree (nS k):ℝ)) := by
    filter_upwards [hi] with k hk
    have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k))
    push_cast; nlinarith
  set aS := fun k => lastInsA (b0S k) (c1S k) (ES k) (qS k) (iS k) (Pstar (nS k))
  set rS := fun k => lastInsRate (b0S k) (γS k) (pS k)
  set YS := fun k => aS k/rS k*(Real.exp (rS k*BS k)-1)
  have hr1 : ∀ k,1 ≤ rS k := fun k => by
    simp only [rS,lastInsRate]
    have := (hb0 k).1; have := hγ0 k; have := hp0 k
    have : 0 ≤ b0S k*γS k := by positivity
    have : 0 ≤ b0S k*pS k := by positivity
    linarith
  set Ab := (2*b1*Cγ+5*b1*Bd)*Aj+b1+2
  have hAb : 0 ≤ Ab := by positivity
  have hrb : ∀ᶠ k in atTop,rS k ≤ Ab*(1+(cutDegree (nS k):ℝ)) := by
    filter_upwards [hj,hγ,hp] with k hk hg hpk
    have x1 : 1 ≤ 1+(cutDegree (nS k):ℝ) := by have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); linarith
    obtain ⟨hb00,hb01⟩ := hb0 k
    have a1 : b0S k*γS k ≤ b1*Cγ*(Aj*(1+(cutDegree (nS k):ℝ))) := by
      calc b0S k*γS k ≤ b1*(Cγ*((2*iS k+4:ℕ):ℝ)) := mul_le_mul hb01 hg (hγ0 k) hb1
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hCγ) hb1
    have a2 : b0S k*pS k ≤ b1*Bd*(Aj*(1+(cutDegree (nS k):ℝ))) := by
      calc b0S k*pS k ≤ b1*(((2*iS k+4:ℕ):ℝ)*Bd) := mul_le_mul hb01 hpk (hp0 k) hb1
        _ ≤ _ := by
          rw [mul_comm (((2*iS k+4:ℕ):ℝ)) Bd,← mul_assoc]; exact mul_le_mul_of_nonneg_left hk (by positivity)
    have : (b1+2)*1 ≤ (b1+2)*(1+(cutDegree (nS k):ℝ)) := mul_le_mul_of_nonneg_left x1 (by positivity)
    simp only [rS,lastInsRate,Ab]; nlinarith
  have hY0 : ∀ k,0 ≤ YS k := fun k => by
    have := hr1 k
    have h1 : 1 ≤ Real.exp (rS k*BS k) := Real.one_le_exp (mul_nonneg (by linarith) (hB0 k))
    have := ha0 k
    simp only [YS]
    exact mul_nonneg (div_nonneg this (by linarith)) (by linarith)
  have fY : PolyExp nS 2 YS := by
    have fa : PolyExp nS 2 (fun k => aS k/rS k) := by
      refine (PolyExp.const 2 A0).mono ?_
      filter_upwards [ha] with k hk
      have h1 := hr1 k
      rw [abs_div,abs_of_pos (show (0:ℝ) < rS k by linarith),abs_of_nonneg hA0,abs_of_nonneg (ha0 k)]
      exact (div_le_self (ha0 k) h1).trans hk
    have fe : PolyExp nS 2 (fun k => Real.exp (rS k*BS k)-1) := by
      refine (polyExp_exp (g := fun k => rS k*BS k) (C:=Ab) (a:=2) hAb ?_).mono ?_
      · filter_upwards [hrb,hB] with k h1 h2
        have x0 : 0 ≤ (cutDegree (nS k):ℝ) := Nat.cast_nonneg _
        have := hr1 k
        calc _ ≤ Ab*(1+(cutDegree (nS k):ℝ))*(cutDegree (nS k):ℝ) :=
              mul_le_mul h1 h2 (hB0 k) (by positivity)
          _ ≤ _ := by nlinarith
      · refine Eventually.of_forall fun k => ?_
        have hx : 0 ≤ rS k*BS k := mul_nonneg (by linarith [hr1 k]) (hB0 k)
        have h1 := Real.one_le_exp hx
        rw [abs_of_nonneg (by linarith),abs_of_pos (Real.exp_pos _)]
        linarith
    exact (fa.mul fe).mono (Eventually.of_forall fun k => le_of_eq (by simp only [YS]))
  have fσ : PolyExp nS 2 (fun k => σ^(2*iS k+4)) := by
    refine (polyExp_exp (g := fun k => (abs σ)*((2*iS k+4:ℕ):ℝ)) (C:=(abs σ)*Aj) (a:=2) (by positivity) ?_).mono ?_
    · filter_upwards [hj] with k hk
      have x1 : 1 ≤ 1+(cutDegree (nS k):ℝ) := by have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); linarith
      have : Aj*(1+(cutDegree (nS k):ℝ)) ≤ Aj*(1+(cutDegree (nS k):ℝ))^2 := by nlinarith
      calc (abs σ)*((2*iS k+4:ℕ):ℝ) ≤ (abs σ)*(Aj*(1+(cutDegree (nS k):ℝ))) :=
            mul_le_mul_of_nonneg_left hk (abs_nonneg _)
        _ ≤ _ := by nlinarith [abs_nonneg σ]
    · refine Eventually.of_forall fun k => ?_
      rw [abs_pow,abs_of_pos (Real.exp_pos _)]
      calc (abs σ)^(2*iS k+4) ≤ (1+(abs σ))^(2*iS k+4) := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
        _ ≤ (Real.exp (abs σ))^(2*iS k+4) :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (abs σ)]) _
        _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have fb : PolyExp nS 2 (fun k => 4*b0S k) := (PolyExp.const 2 (4*b1)).mono
    (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (by linarith [(hb0 k).1]),abs_of_nonneg (by linarith)]; linarith [(hb0 k).2])
  have fp : PolyExp nS 2 pS := by
    refine polyExp_poly (a:=2) (C:=Aj*Bd) (by positivity) ?_
    filter_upwards [hj,hp] with k hk hpk
    rw [abs_of_nonneg (hp0 k)]
    have x1 : 1 ≤ 1+(cutDegree (nS k):ℝ) := by have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); linarith
    have : (1+(cutDegree (nS k):ℝ)) ≤ (1+(cutDegree (nS k):ℝ))^2 := by nlinarith
    calc pS k ≤ ((2*iS k+4:ℕ):ℝ)*Bd := hpk
      _ ≤ Aj*(1+(cutDegree (nS k):ℝ))*Bd := mul_le_mul_of_nonneg_right hk hBd
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left this (mul_nonneg hAj hBd)
          linarith
  -- the first part
  have h1 : K8Small nS (fun k => 4*b0S k*σ^(2*iS k+4)*(pS k*((2:ℝ)^(-(Pstar (nS k):ℤ))*YS k))) :=
    (k8Small_polyExp_Pstar hn (a:=2) (by norm_num) (((fb.mul fσ).mul fp).mul fY)).mono
      (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
  -- the second part
  have fsq : PolyExp nS 2 (fun k => Real.sqrt (YS k)) := by
    obtain ⟨C,hC,hY⟩ := fY
    refine ⟨C+1,by linarith,?_⟩
    filter_upwards [hY] with k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hy := hY0 k
    rw [abs_of_nonneg hy] at hk
    have hsq : Real.sqrt (YS k) ≤ 1+YS k := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hx := one_le_kpow (nS k) 2
    have : 1+YS k ≤ 1+Real.exp (C*(1+(cutDegree (nS k):ℝ))^2) := by linarith
    have : 1+Real.exp (C*(1+(cutDegree (nS k):ℝ))^2) ≤ Real.exp ((C+1)*(1+(cutDegree (nS k):ℝ))^2) := by
      rw [add_mul,one_mul,Real.exp_add]
      have := Real.add_one_le_exp ((1+(cutDegree (nS k):ℝ))^2)
      have := Real.one_le_exp (mul_nonneg hC (by positivity : (0:ℝ) ≤ (1+(cutDegree (nS k):ℝ))^2))
      nlinarith
    linarith
  have hc2 : Coarse nS (fun k => 4*b0S k*σ^(2*iS k+4)*Real.sqrt (YS k)*facW (iS k)) :=
    (PolyExp.coarse hn (by norm_num) ((fb.mul fσ).mul fsq)).mul hn (coarse_facW hn iS him)
  have h2 : K8Small nS (fun k => 4*b0S k*σ^(2*iS k+4)*(Real.sqrt (YS k)*(facW (iS k)*qS k))) :=
    ((hq.mul_coarse hn hc2).k8Small hn).mono (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
  refine ((h1.add h2)).mono (Eventually.of_forall fun k => le_of_eq ?_)
  congr 1
  simp only [lastInsB,YS,aS,rS]
  ring

end SlabHeat3D
