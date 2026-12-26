import SlabHeat3D.M4LastInsSlab
import SlabHeat3D.M4LastInsSmall
import SlabHeat3D.M4EtaRise

/-!
# M4: the last insertion of the test is small along the sequences

`lastInsB` (`last_ins_slab`) has two parts. The first, `4b_0σ^jp2^{-P_*}Y` with
`Y=(a'/b')(e^{b'B}-1)`, is `e^{C(1+k)^2}2^{-P_*}`, hence `ExpSmall` (`expSmall_polyExp`), once
`p\le jB_d`, `γ\le C_γj`, `0\le a'\le A_0`, `0\le B\le k`, `b_0\le b_1`. The second,
`4b_0σ^j\sqrt Y\,w_iq`, is a coarse factor times the negligible insertion remainder `q`
(`PolyExp.coarse`, `coarse_facW`). This is growing.tex, le:gr-sum: "`\sup_i‖b_0\mathcal P_{j_i}Z_{i,P_*}‖
\le e^{-cP_*}`" (`expSmall_lastInsB`).
-/

namespace SlabHeat3D
open Finset Filter Topology

variable {nS : ℕ → ℕ}

theorem kpow11_le (x : ℝ) (hx : 0 ≤ x) : (1+x)^11 ≤ 2^11*(1+x^11) := by
  rcases le_total x 1 with h|h
  · have : (1+x)^11 ≤ 2^11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
    have : 0 ≤ x^11 := pow_nonneg hx 11
    nlinarith
  · have : (1+x)^11 ≤ (2*x)^11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
    rw [mul_pow] at this
    nlinarith

/-- **`PolyExp` of degree `\le11` is coarse.** -/
theorem PolyExp.coarse (hn : Tendsto nS atTop atTop) {a : ℕ} (ha : a ≤ 11) {f : ℕ → ℝ} (hf : PolyExp nS a f) :
    Coarse nS f := by
  obtain ⟨C,hC,h1⟩ := hf.deg ha
  refine coarse_of_le_exp hn (C:=C*2^13) (by positivity) ?_
  filter_upwards [h1] with k hk
  refine hk.trans (Real.exp_le_exp.2 ?_)
  set x := (cutDegree (nS k):ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hu : (1/4:ℝ) ≤ cutU (nS k)^3 := by
    have h2 := cutU_ge (nS k)
    have hl := Real.log_two_gt_d9
    have : (0.63:ℝ) ≤ cutU (nS k) := by linarith
    have : (0.63:ℝ)^3 ≤ cutU (nS k)^3 := pow_le_pow_left₀ (by norm_num) this 3
    nlinarith
  have h11 := kpow11_le x hx
  have hx11 : 0 ≤ x^11 := pow_nonneg hx 11
  have : x^11 ≤ 4*(x^11*cutU (nS k)^3) := by nlinarith
  have : (1+x)^11 ≤ 2^13*(1+x^11*cutU (nS k)^3) := by nlinarith
  have := mul_le_mul_of_nonneg_left this hC
  linarith

/-- **The last insertion is exponentially small.** -/
theorem expSmall_lastInsB (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) {C2 Cγ b1 σ Bd A0 : ℝ}
    (hC2 : 0 ≤ C2) (hCγ : 0 ≤ Cγ) (hb1 : 0 ≤ b1) (hBd : 0 ≤ Bd) (hA0 : 0 ≤ A0)
    (hi : ∀ᶠ k in atTop,(iS k:ℝ) ≤ C2*(1+(cutDegree (nS k):ℝ))) (him : ∀ᶠ k in atTop,iS k ≤ mStar (nS k)+1)
    {b0S γS c1S ES pS qS BS : ℕ → ℝ}
    (hb0 : ∀ k,0 ≤ b0S k ∧ b0S k ≤ b1) (hγ0 : ∀ k,0 ≤ γS k) (hγ : ∀ᶠ k in atTop,γS k ≤ Cγ*((2*iS k+4:ℕ):ℝ))
    (hp0 : ∀ k,0 ≤ pS k) (hp : ∀ᶠ k in atTop,pS k ≤ ((2*iS k+4:ℕ):ℝ)*Bd) (hq0 : ∀ k,0 ≤ qS k)
    (hq : Negl nS qS)
    (ha0 : ∀ k,0 ≤ lastInsA (b0S k) (c1S k) (ES k) (qS k) (iS k) (Pstar (nS k)))
    (ha : ∀ᶠ k in atTop,lastInsA (b0S k) (c1S k) (ES k) (qS k) (iS k) (Pstar (nS k)) ≤ A0)
    (hB0 : ∀ k,0 ≤ BS k) (hB : ∀ᶠ k in atTop,BS k ≤ cutDegree (nS k)) :
    ExpSmall nS (fun k => lastInsB (b0S k) σ (c1S k) (γS k) (ES k) (pS k) (qS k) (BS k) (iS k) (Pstar (nS k))) := by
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
  have h1 : ExpSmall nS (fun k => 4*b0S k*σ^(2*iS k+4)*(pS k*((2:ℝ)^(-(Pstar (nS k):ℤ))*YS k))) :=
    (expSmall_polyExp hn (a:=2) (by norm_num) (((fb.mul fσ).mul fp).mul fY) (fun k => Pstar (nS k))
      (Eventually.of_forall fun k => Pstar_ge _)).mono (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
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
  have h2 : ExpSmall nS (fun k => 4*b0S k*σ^(2*iS k+4)*(Real.sqrt (YS k)*(facW (iS k)*qS k))) :=
    ((hq.mul_coarse hn hc2).expSmall hn).mono (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
  refine ((h1.add hn h2)).mono (Eventually.of_forall fun k => le_of_eq ?_)
  congr 1
  simp only [lastInsB,YS,aS,rS]
  ring

end SlabHeat3D
