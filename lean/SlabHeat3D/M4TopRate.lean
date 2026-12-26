import SlabHeat3D.M4PolyExp
import SlabHeat3D.M4MStarLin
import SlabHeat3D.M4TestScales
import SlabHeat3D.SlotEstimates

/-!
# M4: the cost of the last rise along the sequence

technical.tex: "For unit input the last uncancelled rise costs `Ck\exp(C(k+1)^5-k^8/2)`."
`expSmall_polyExp_k8`: a factor `e^{O((1+k)^7)}` times `e^{-k^8/2}` is `ExpSmall`.
`toprise_rate`: the bound of `toprise_at` along the sequence, with
`Λ=n^{-1/2}e^{C_w(k+1)^5}` (le:gr-weak), `ερ\le εe^{C_d(m+3)^4}`, `I_0=D(1+k)^2e^{-k^8/2}`
(`top_int_seq`), `nε^2\le\ell_1`, `m=m_{\rm test}\le34(1+k)` and `m_*+1\le C(1+k)`, is `ExpSmall`.
-/

namespace SlabHeat3D
open Filter Topology
noncomputable section

variable {nS : ℕ → ℕ}

/-- **`e^{O((1+k)^7)}e^{-k^8/2}` is `ExpSmall`.** -/
theorem expSmall_polyExp_k8 (hn : Tendsto nS atTop atTop) {a : ℕ} (ha : a ≤ 7) {f : ℕ → ℝ} (hf : PolyExp nS a f) :
    ExpSmall nS (fun k => f k*Real.exp (-((cutDegree (nS k):ℝ)^8/2))) := by
  obtain ⟨C,hC,h1⟩ := hf.deg ha
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h1,(cutDegree_seq hn).eventually (eventually_ge_atTop (512*C+2))] with k h1 hk
  set K := (cutDegree (nS k):ℝ)
  have hK2 : 2 ≤ K := by linarith
  have hp : (1+K)^7 ≤ 128*K^7 := by
    calc (1+K)^7 ≤ (2*K)^7 := pow_le_pow_left₀ (by linarith) (by linarith) 7
      _ = 128*K^7 := by ring
  have hK7 : 4 ≤ K^7 := by
    calc (4:ℝ) ≤ 2^7 := by norm_num
      _ ≤ K^7 := pow_le_pow_left₀ (by norm_num) hK2 7
  have hK70 : 0 ≤ K^7 := by positivity
  have key : C*(1+K)^7+(-(K^8/2)) ≤ -(1*K) := by
    have e8 : K^8=K*K^7 := by ring
    have h2 : C*(1+K)^7 ≤ C*(128*K^7) := mul_le_mul_of_nonneg_left hp hC
    have h3 : 512*C*K^7 ≤ K*K^7 := mul_le_mul_of_nonneg_right (by linarith) hK70
    have h4 : 4*K ≤ K*K^7 := by nlinarith
    nlinarith
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  unfold cutError
  calc |f k| * Real.exp (-(K^8/2)) ≤ Real.exp (C*(1+K)^7)*Real.exp (-(K^8/2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (C*(1+K)^7+(-(K^8/2))) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 key

theorem one_add_le_pow5 (K : ℝ) (hK : 0 ≤ K) : 1+K ≤ (1+K)^5 :=
  le_self_pow₀ (by linarith) (by norm_num)

set_option maxHeartbeats 4000000 in
/-- **The cost of the last rise along the sequence is `ExpSmall`.** -/
theorem toprise_rate (hn : Tendsto nS atTop atTop) (εS : ℕ → ℝ) (hε0 : ∀ k,0 ≤ εS k) {ℓ1 : ℝ} (hℓ1 : 0 ≤ ℓ1)
    (hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) {c Cw Cd D : ℝ} (hc : 0 ≤ c) (hCw : 0 ≤ Cw) (hCd : 0 ≤ Cd) (hD : 0 ≤ D) :
    ExpSmall nS (fun k => |(nS k:ℝ)*εS k| *((((2*(mTest (nS k)+2)+2).factorial:ℝ)*(((2*mTest (nS k)+3:ℕ):ℝ)+1)*((((mStar (nS k)+2:ℕ):ℝ)*Real.exp (c*((mStar (nS k)+1:ℕ):ℝ)))*((Real.sqrt (nS k))⁻¹*Real.exp (Cw*((cutDegree (nS k):ℝ)+1)^5)))+
        Real.sqrt 2*Real.sqrt ((2*(mTest (nS k)+2)+2).factorial:ℝ)*Real.exp (c*((mTest (nS k)+3:ℕ):ℝ))*(εS k*Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4))*raiseCost 1 (2*mTest (nS k)+3))*
        (D*(1+(cutDegree (nS k):ℝ))^2*Real.exp (-((cutDegree (nS k):ℝ)^8/2))))) := by
  -- the sizes
  have hm : ∀ n,((mTest n:ℕ):ℝ) ≤ 34*(1+(cutDegree n:ℝ)) := mTest_lin
  have hk0 : ∀ n,(0:ℝ) ≤ cutDegree n := fun n => Nat.cast_nonneg _
  have hL : ∀ᶠ k in atTop,1 ≤ Real.log (nS k) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 3)] with k hk
    have : (3:ℝ) ≤ nS k := by exact_mod_cast hk
    exact one_le_log_three.trans (Real.log_le_log (by norm_num) this)
  have hn1 : ∀ᶠ k in atTop,(1:ℝ) ≤ nS k := npos_eventually hn
  set G : ℕ → ℝ := fun k => (Real.sqrt ℓ1*((((2*(mTest (nS k)+2)+2).factorial:ℝ)*(((2*mTest (nS k)+3:ℕ):ℝ)+1)*
        (((mStar (nS k)+2:ℕ):ℝ)*Real.exp (c*((mStar (nS k)+1:ℕ):ℝ)))*Real.exp (Cw*((cutDegree (nS k):ℝ)+1)^5)))+
      ℓ1*(Real.sqrt 2*((2*(mTest (nS k)+2)+2).factorial:ℝ)*Real.exp (c*((mTest (nS k)+3:ℕ):ℝ))*
        Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)*raiseCost 1 (2*mTest (nS k)+3)))*
      (D*(1+(cutDegree (nS k):ℝ))^2) with hGd
  -- `G` is `e^{O((1+k)^5)}`
  have hF : PolyExp nS 5 (fun k => ((2*(mTest (nS k)+2)+2).factorial:ℝ)) := by
    refine ⟨74^2,by positivity,Eventually.of_forall fun k => ?_⟩
    rw [abs_of_pos (Nat.cast_pos.2 (Nat.factorial_pos _))]
    refine (fact_le_exp_sq _).trans (Real.exp_le_exp.2 ?_)
    have h1 : ((2*(mTest (nS k)+2)+2:ℕ):ℝ) ≤ 74*(1+(cutDegree (nS k):ℝ)) := by
      push_cast; linarith [hm (nS k),hk0 (nS k)]
    have h2 : (1+(cutDegree (nS k):ℝ))^2 ≤ (1+(cutDegree (nS k):ℝ))^5 :=
      pow_le_pow_right₀ (by linarith [hk0 (nS k)]) (by norm_num)
    calc (((2*(mTest (nS k)+2)+2:ℕ):ℝ))^2 ≤ (74*(1+(cutDegree (nS k):ℝ)))^2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = 74^2*(1+(cutDegree (nS k):ℝ))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hlin : ∀ (A : ℝ),0 ≤ A → ∀ g : ℕ → ℝ,(∀ᶠ k in atTop,|g k| ≤ A*(1+(cutDegree (nS k):ℝ))) →
      PolyExp nS 5 g := fun A hA g hg => polyExp_poly hA (by
    filter_upwards [hg] with k h
    exact h.trans (mul_le_mul_of_nonneg_left (one_add_le_pow5 _ (hk0 _)) hA))
  have hexp : ∀ (A : ℝ),0 ≤ A → ∀ g : ℕ → ℝ,(∀ᶠ k in atTop,g k ≤ A*(1+(cutDegree (nS k):ℝ))^5) →
      PolyExp nS 5 (fun k => Real.exp (g k)) := fun A hA g hg => polyExp_exp hA hg
  have hj : PolyExp nS 5 (fun k => (((2*mTest (nS k)+3:ℕ):ℝ)+1)) := hlin 72 (by norm_num) _
    (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (by positivity)]; push_cast; linarith [hm (nS k),hk0 (nS k)])
  have hms : PolyExp nS 5 (fun k => ((mStar (nS k)+2:ℕ):ℝ)) := hlin 1000012 (by norm_num) _ (by
    filter_upwards [hL] with k hk
    rw [abs_of_nonneg (by positivity)]
    have := mStar_lin (nS k) hk; push_cast; linarith [hk0 (nS k)])
  have hems : PolyExp nS 5 (fun k => Real.exp (c*((mStar (nS k)+1:ℕ):ℝ))) := hexp (c*1000011) (by positivity) _ (by
    filter_upwards [hL] with k hk
    have := mStar_lin (nS k) hk
    have h5 := one_add_le_pow5 _ (hk0 (nS k))
    have : c*((mStar (nS k)+1:ℕ):ℝ) ≤ c*(1000011*(1+(cutDegree (nS k):ℝ))) :=
      mul_le_mul_of_nonneg_left (by push_cast; linarith) hc
    nlinarith)
  have hcw : PolyExp nS 5 (fun k => Real.exp (Cw*((cutDegree (nS k):ℝ)+1)^5)) := hexp Cw hCw _
    (Eventually.of_forall fun k => by rw [add_comm (cutDegree (nS k):ℝ) 1])
  have hm3 : ∀ k,((mTest (nS k)+3:ℕ):ℝ) ≤ 37*(1+(cutDegree (nS k):ℝ)) := fun k => by
    push_cast; linarith [hm (nS k),hk0 (nS k)]
  have he3 : PolyExp nS 5 (fun k => Real.exp (c*((mTest (nS k)+3:ℕ):ℝ))) := hexp (37*c) (by positivity) _
    (Eventually.of_forall fun k => by
      have := mul_le_mul_of_nonneg_left (hm3 k) hc
      have h5 := one_add_le_pow5 _ (hk0 (nS k))
      nlinarith)
  have hed : PolyExp nS 5 (fun k => Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) := hexp (Cd*37^4) (by positivity) _
    (Eventually.of_forall fun k => by
      have h1 : ((mTest (nS k)+3:ℕ):ℝ)^4 ≤ (37*(1+(cutDegree (nS k):ℝ)))^4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hm3 k) 4
      have h2 : (1+(cutDegree (nS k):ℝ))^4 ≤ (1+(cutDegree (nS k):ℝ))^5 :=
        pow_le_pow_right₀ (by linarith [hk0 (nS k)]) (by norm_num)
      have : ((mTest (nS k)+3:ℕ):ℝ)^4 ≤ 37^4*(1+(cutDegree (nS k):ℝ))^5 := by nlinarith
      calc Cd*((mTest (nS k)+3:ℕ):ℝ)^4 ≤ Cd*(37^4*(1+(cutDegree (nS k):ℝ))^5) := mul_le_mul_of_nonneg_left this hCd
        _ = _ := by ring)
  have hrc : PolyExp nS 5 (fun k => raiseCost 1 (2*mTest (nS k)+3)) := by
    refine polyExp_poly (C:=74^2) (by norm_num) (Eventually.of_forall fun k => ?_)
    have hd : ((2*mTest (nS k)+3:ℕ):ℝ)+3 ≤ 74*(1+(cutDegree (nS k):ℝ)) := by
      push_cast; linarith [hm (nS k),hk0 (nS k)]
    have hd0 : (0:ℝ) ≤ ((2*mTest (nS k)+3:ℕ):ℝ) := Nat.cast_nonneg _
    have hK1 : 1 ≤ 1+(cutDegree (nS k):ℝ) := by linarith [hk0 (nS k)]
    unfold raiseCost
    rw [abs_of_nonneg (Real.sqrt_nonneg _),one_pow,div_one]
    have h1 : Real.sqrt ((((2*mTest (nS k)+3:ℕ):ℝ)+1)^2*(((2*mTest (nS k)+3:ℕ):ℝ)+2)*(((2*mTest (nS k)+3:ℕ):ℝ)+3)) ≤
        (((2*mTest (nS k)+3:ℕ):ℝ)+3)^2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have a1 : (((2*mTest (nS k)+3:ℕ):ℝ)+1)^2 ≤ (((2*mTest (nS k)+3:ℕ):ℝ)+3)^2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have a2 : (((2*mTest (nS k)+3:ℕ):ℝ)+2)*(((2*mTest (nS k)+3:ℕ):ℝ)+3) ≤ (((2*mTest (nS k)+3:ℕ):ℝ)+3)^2 := by
        nlinarith
      calc _ ≤ (((2*mTest (nS k)+3:ℕ):ℝ)+3)^2*((((2*mTest (nS k)+3:ℕ):ℝ)+2)*(((2*mTest (nS k)+3:ℕ):ℝ)+3)) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a1 (by positivity)) (by positivity)
        _ ≤ (((2*mTest (nS k)+3:ℕ):ℝ)+3)^2*(((2*mTest (nS k)+3:ℕ):ℝ)+3)^2 := mul_le_mul_of_nonneg_left a2 (by positivity)
        _ = _ := by ring
    have h2 : (((2*mTest (nS k)+3:ℕ):ℝ)+3)^2 ≤ (74*(1+(cutDegree (nS k):ℝ)))^2 := pow_le_pow_left₀ (by positivity) hd 2
    have h3 : (1+(cutDegree (nS k):ℝ))^2 ≤ (1+(cutDegree (nS k):ℝ))^5 := pow_le_pow_right₀ hK1 (by norm_num)
    calc _ ≤ (74*(1+(cutDegree (nS k):ℝ)))^2 := h1.trans h2
      _ = 74^2*(1+(cutDegree (nS k):ℝ))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)
  have hpoly : PolyExp nS 5 (fun k => D*(1+(cutDegree (nS k):ℝ))^2) := polyExp_poly hD
    (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hk0 (nS k)]) (by norm_num)) hD)
  have hG : PolyExp nS 5 G := by
    have t1 := ((((PolyExp.const 5 (Real.sqrt ℓ1)).mul ((hF.mul hj).mul (hms.mul hems))).mul hcw))
    have t2 := ((((PolyExp.const 5 ℓ1).mul (((((PolyExp.const 5 (Real.sqrt 2)).mul hF).mul he3).mul hed).mul hrc))))
    refine ((t1.add t2).mul hpoly).mono (Eventually.of_forall fun k => le_of_eq ?_)
    simp only [G]; ring_nf
  refine (expSmall_polyExp_k8 hn (by norm_num) hG).mono ?_
  -- the bound by `G`
  filter_upwards [hn1] with k hk
  set n := (nS k:ℝ)
  have hn0 : 0 < n := by linarith
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hε := hε0 k
  have h1 : |n*εS k| *(Real.sqrt n)⁻¹ ≤ Real.sqrt ℓ1 := by
    rw [abs_of_nonneg (by positivity),← div_eq_mul_inv,div_le_iff₀ hsn]
    have : n*εS k=Real.sqrt n*Real.sqrt (n*εS k^2) := by
      rw [Real.sqrt_mul hn0.le,Real.sqrt_sq hε,← mul_assoc,Real.mul_self_sqrt hn0.le]
    rw [this,mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hnε1 k)) hsn.le
  have h2 : |n*εS k| *εS k ≤ ℓ1 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [hnε1 k]
  have hF1 : Real.sqrt ((2*(mTest (nS k)+2)+2).factorial:ℝ) ≤ ((2*(mTest (nS k)+2)+2).factorial:ℝ) := by
    have : (1:ℝ) ≤ ((2*(mTest (nS k)+2)+2).factorial:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hE := Real.exp_pos (-((cutDegree (nS k):ℝ)^8/2))
  have hrc0 : 0 ≤ raiseCost 1 (2*mTest (nS k)+3) := Real.sqrt_nonneg _
  set F := ((2*(mTest (nS k)+2)+2).factorial:ℝ)
  have hF0 : 0 ≤ F := Nat.cast_nonneg _
  set j1 := (((2*mTest (nS k)+3:ℕ):ℝ)+1)
  set em := ((mStar (nS k)+2:ℕ):ℝ)*Real.exp (c*((mStar (nS k)+1:ℕ):ℝ))
  set ew := Real.exp (Cw*((cutDegree (nS k):ℝ)+1)^5)
  set e3 := Real.exp (c*((mTest (nS k)+3:ℕ):ℝ))
  set ed := Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)
  set rc := raiseCost 1 (2*mTest (nS k)+3)
  set I := D*(1+(cutDegree (nS k):ℝ))^2
  have hI : 0 ≤ I := by positivity
  have hj1 : 0 ≤ j1 := by positivity
  have hem : 0 ≤ em := by positivity
  have hew : 0 ≤ ew := (Real.exp_pos _).le
  have he3 : 0 ≤ e3 := (Real.exp_pos _).le
  have hed : 0 ≤ ed := (Real.exp_pos _).le
  have hnε0 : 0 ≤ |n*εS k| := abs_nonneg _
  have h0 : 0 ≤ |n*εS k| *((F*j1*(em*((Real.sqrt n)⁻¹*ew))+Real.sqrt 2*Real.sqrt F*e3*(εS k*ed)*rc)*
      (I*Real.exp (-((cutDegree (nS k):ℝ)^8/2)))) := by
    refine mul_nonneg hnε0 (mul_nonneg (add_nonneg (by positivity) ?_) (by positivity))
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hε hed)) hrc0
  rw [abs_of_nonneg h0]
  refine le_trans ?_ (le_abs_self _)
  have key : |n*εS k| *((F*j1*(em*((Real.sqrt n)⁻¹*ew))+Real.sqrt 2*Real.sqrt F*e3*(εS k*ed)*rc)*I) ≤
      (Real.sqrt ℓ1*(F*j1*em*ew)+ℓ1*(Real.sqrt 2*F*e3*ed*rc))*I := by
    have a1 : |n*εS k| *(F*j1*(em*((Real.sqrt n)⁻¹*ew))) ≤ Real.sqrt ℓ1*(F*j1*em*ew) := by
      calc |n*εS k| *(F*j1*(em*((Real.sqrt n)⁻¹*ew))) = (|n*εS k| *(Real.sqrt n)⁻¹)*(F*j1*em*ew) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    have a2 : |n*εS k| *(Real.sqrt 2*Real.sqrt F*e3*(εS k*ed)*rc) ≤ ℓ1*(Real.sqrt 2*F*e3*ed*rc) := by
      calc |n*εS k| *(Real.sqrt 2*Real.sqrt F*e3*(εS k*ed)*rc) = (|n*εS k| *εS k)*(Real.sqrt 2*Real.sqrt F*e3*ed*rc) := by ring
        _ ≤ ℓ1*(Real.sqrt 2*Real.sqrt F*e3*ed*rc) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ ℓ1*(Real.sqrt 2*F*e3*ed*rc) := by gcongr
    calc _ = (|n*εS k| *(F*j1*(em*((Real.sqrt n)⁻¹*ew)))+|n*εS k| *(Real.sqrt 2*Real.sqrt F*e3*(εS k*ed)*rc))*I := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add a1 a2) hI
  calc |n*εS k| *((F*j1*(em*((Real.sqrt n)⁻¹*ew))+Real.sqrt 2*Real.sqrt F*e3*(εS k*ed)*rc)*
        (I*Real.exp (-((cutDegree (nS k):ℝ)^8/2))))
      = (|n*εS k| *((F*j1*(em*((Real.sqrt n)⁻¹*ew))+Real.sqrt 2*Real.sqrt F*e3*(εS k*ed)*rc)*I))*
          Real.exp (-((cutDegree (nS k):ℝ)^8/2)) := by ring
    _ ≤ ((Real.sqrt ℓ1*(F*j1*em*ew)+ℓ1*(Real.sqrt 2*F*e3*ed*rc))*I)*Real.exp (-((cutDegree (nS k):ℝ)^8/2)) :=
        mul_le_mul_of_nonneg_right key hE.le
    _ = _ := by first | rfl | (simp only [G]; ring) | (simp only [G,hGd]; ring_nf)

end
end SlabHeat3D
