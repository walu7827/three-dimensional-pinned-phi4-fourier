import SlabHeat3D.M4TestScales

/-!
# M4: the relative error of le:gr-sum along the sequence

technical.tex: "The tail bound `CT_*^{-1/6}` is a relative estimate on the actual tensor. After norm
conversion it costs `\exp(-ku_*/6+O(k))`." In `gr_sum_slab_coarse` it enters as
`δ_T=D_*(1+T)^{-1/6}` with the conditions `δ_T<1` and `((1-δ_T)/(1+δ_T))^i\ge1/2` for `i\le m`.
At `T=T_*=e^{ku_*}` and `m=m_{\rm test}\le34(1+k)` both hold eventually (`gr_delta_seq`).
-/

namespace SlabHeat3D
open Filter Topology

variable {nS : ℕ → ℕ}

theorem one_sub_div_one_add_ge {δ : ℝ} (h0 : 0 ≤ δ) : 1-2*δ ≤ (1-δ)/(1+δ) := by
  rw [le_div_iff₀ (by linarith)]; nlinarith

/-- **The relative error of le:gr-sum along the sequence.** -/
theorem gr_delta_seq (hn : Tendsto nS atTop atTop) {Ds : ℝ} (hDs : 0 ≤ Ds) :
    ∀ᶠ k in atTop,Ds*(1+Tst (nS k))^(-(1:ℝ)/6) ≤ 1/2 ∧
      ∀ i ≤ mTest (nS k),1/2 ≤ ((1-Ds*(1+Tst (nS k))^(-(1:ℝ)/6))/(1+Ds*(1+Tst (nS k))^(-(1:ℝ)/6)))^i := by
  -- `x e^{-x/12} → 0`
  have hlim : Tendsto (fun x : ℝ => x*Real.exp (-x/12)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.atTop_div_const (r:=12) (by norm_num))
    have h2 := h.const_mul 12
    simp only [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp,id,pow_one]; rw [neg_div]; ring
  have hlim' : Tendsto (fun x : ℝ => 4*Ds*35*(x*Real.exp (-x/12))+4*Ds*35*Real.exp (-x/12)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.exp (-x/12)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (r:=12) (by norm_num)) |>.congr
        fun x => by simp [neg_div]
    simpa using (hlim.const_mul (4*Ds*35)).add (h2.const_mul (4*Ds*35))
  have hev := (hlim'.comp (cutDegree_seq hn)).eventually (Iic_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hev] with k hk
  simp only [Function.comp] at hk
  set K := (cutDegree (nS k):ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  set δ := Ds*(1+Tst (nS k))^(-(1:ℝ)/6)
  -- `(1+T)^{-1/6} ≤ e^{-k/12}`
  have hu : (1:ℝ)/2 ≤ cutU (nS k) := by
    unfold cutU
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log (2+K) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hT : Real.exp (K/2) ≤ 1+Tst (nS k) := by
    unfold Tst
    have : Real.exp (K/2) ≤ Real.exp (K*cutU (nS k)) := Real.exp_le_exp.2 (by nlinarith)
    have := Real.exp_pos (K*cutU (nS k)); linarith
  have hpow : (1+Tst (nS k))^(-(1:ℝ)/6) ≤ Real.exp (-K/12) := by
    have h1 : (1+Tst (nS k))^(-(1:ℝ)/6) ≤ (Real.exp (K/2))^(-(1:ℝ)/6) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hT (by norm_num)
    rw [← Real.exp_mul] at h1
    refine h1.trans (le_of_eq (congrArg Real.exp (by ring)))
  have hδ0 : 0 ≤ δ := mul_nonneg hDs (Real.rpow_nonneg (by have := Real.exp_pos (K*cutU (nS k)); unfold Tst; linarith) _)
  have hm := mTest_lin (nS k)
  have hkey : 4*δ*((mTest (nS k):ℝ)+1) ≤ 1 := by
    have h1 : δ ≤ Ds*Real.exp (-K/12) := mul_le_mul_of_nonneg_left hpow hDs
    have hE := Real.exp_pos (-K/12)
    have h2 : 4*δ*((mTest (nS k):ℝ)+1) ≤ 4*(Ds*Real.exp (-K/12))*(35*(K+1)) := by
      have : (mTest (nS k):ℝ)+1 ≤ 35*(K+1) := by linarith
      have hm0 : (0:ℝ) ≤ (mTest (nS k):ℝ)+1 := by positivity
      calc 4*δ*((mTest (nS k):ℝ)+1) ≤ 4*(Ds*Real.exp (-K/12))*((mTest (nS k):ℝ)+1) := by gcongr
        _ ≤ _ := by gcongr
    nlinarith
  have hm1 : (1:ℝ) ≤ (mTest (nS k):ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) (mTest (nS k)); linarith
  refine ⟨by nlinarith,fun i hi => ?_⟩
  have hi' : (i:ℝ) ≤ mTest (nS k) := by exact_mod_cast hi
  have hb : 0 ≤ 1-2*δ := by nlinarith
  have h1 : (1-2*δ)^i ≤ ((1-δ)/(1+δ))^i := pow_le_pow_left₀ hb (one_sub_div_one_add_ge hδ0) i
  have h2 : 1-(i:ℝ)*(2*δ) ≤ (1-2*δ)^i := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ -(2*δ) by nlinarith) i
    simpa [sub_eq_add_neg,neg_mul,mul_neg] using this
  have h3 : (i:ℝ)*(2*δ) ≤ 1/2 := by nlinarith
  linarith

end SlabHeat3D
