import SlabHeat3D.M4Asymp

/-!
# M4: errors small on the scale `e^{-ck}` of (weak)

The error `δ_n=e^{-bk}` of (weak) (`cutError`) is far larger than `n^{-c}`: `k\le(\log n)^{1/11}`.
The additive error `η_*\le Ce^{-cP_*}` of le:gr-sum (the last insertion) is small only on this
scale. `ExpSmall`: `|f|\le e^{-ck}` eventually for some `c>0`. Negligible errors are `ExpSmall`
(`Negl.expSmall`); so is `e^{C(1+k)^7}2^{-P}` when `P\ge k^8/4` (`expSmall_pow2`), which covers
`e^{-cP_*}` times `e^{C\,\mathrm{poly}(k)}` of degree `<8`.
-/

namespace SlabHeat3D
open Filter Topology

variable (nS : ℕ → ℕ)

/-- `|f|\le e^{-ck}` eventually, `k` the cut degree. -/
def ExpSmall (f : ℕ → ℝ) : Prop := ∃ c : ℝ,0<c ∧ ∀ᶠ k in atTop,|f k| ≤ cutError c (nS k)

variable {nS}

theorem ExpSmall.mono {f g : ℕ → ℝ} (hg : ExpSmall nS g) (h : ∀ᶠ k in atTop,|f k| ≤ |g k|) : ExpSmall nS f := by
  obtain ⟨c,hc,h1⟩ := hg
  exact ⟨c,hc,by filter_upwards [h1,h] with k h1 h2; exact h2.trans h1⟩

theorem cutError_anti {b b' : ℝ} (h : b' ≤ b) (n : ℕ) : cutError b n ≤ cutError b' n := by
  unfold cutError
  exact Real.exp_le_exp.2 (by have := Nat.cast_nonneg (α:=ℝ) (cutDegree n); nlinarith)

theorem cutDegree_seq (hn : Tendsto nS atTop atTop) : Tendsto (fun k => (cutDegree (nS k):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (cutDegree_tendsto.comp hn)

theorem ExpSmall.add (hn : Tendsto nS atTop atTop) {f g : ℕ → ℝ} (hf : ExpSmall nS f) (hg : ExpSmall nS g) :
    ExpSmall nS (fun k => f k+g k) := by
  obtain ⟨c,hc,h1⟩ := hf
  obtain ⟨d,hd,h2⟩ := hg
  set m := min c d
  have hm : 0<m := lt_min hc hd
  refine ⟨m/2,by linarith,?_⟩
  filter_upwards [h1,h2,(cutDegree_seq hn).eventually (eventually_ge_atTop (2*Real.log 2/m))] with k h1 h2 h3
  set K := (cutDegree (nS k):ℝ)
  have K0 : 0 ≤ K := Nat.cast_nonneg _
  have a1 : cutError c (nS k) ≤ cutError m (nS k) := cutError_anti (min_le_left _ _) _
  have a2 : cutError d (nS k) ≤ cutError m (nS k) := cutError_anti (min_le_right _ _) _
  have a3 : 2*cutError m (nS k) ≤ cutError (m/2) (nS k) := by
    unfold cutError
    have : Real.log 2 ≤ m/2*K := by
      have := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ m/2)
      rw [show m/2*(2*Real.log 2/m)=Real.log 2 by field_simp] at this
      exact this
    have e : Real.exp (-(m/2*K))=Real.exp (-(m*K))*Real.exp (m/2*K) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have : 2 ≤ Real.exp (m/2*K) := by
      calc (2:ℝ)=Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.2 this
    have := Real.exp_pos (-(m*K))
    nlinarith
  calc |f k+g k| ≤ |f k|+|g k| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem ExpSmall.const_mul (hn : Tendsto nS atTop atTop) {f : ℕ → ℝ} (hf : ExpSmall nS f) (C : ℝ) :
    ExpSmall nS (fun k => C*f k) := by
  obtain ⟨c,hc,h1⟩ := hf
  refine ⟨c/2,by linarith,?_⟩
  filter_upwards [h1,(cutDegree_seq hn).eventually (eventually_ge_atTop (2*Real.log (|C|+1)/c))] with k h1 h3
  set K := (cutDegree (nS k):ℝ)
  have hC : Real.log (|C|+1) ≤ c/2*K := by
    have := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ c/2)
    rwa [show c/2*(2*Real.log (|C|+1)/c)=Real.log (|C|+1) by field_simp] at this
  have hC1 : |C|+1 ≤ Real.exp (c/2*K) := by
    calc |C|+1=Real.exp (Real.log (|C|+1)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 hC
  unfold cutError at h1 ⊢
  have e : Real.exp (-(c/2*K))=Real.exp (-(c*K))*Real.exp (c/2*K) := by
    rw [← Real.exp_add]; ring_nf
  rw [abs_mul,e]
  have := Real.exp_pos (-(c*K))
  nlinarith [abs_nonneg C,abs_nonneg (f k)]

/-- `k\le\log n` once `\log n\ge1`. -/
theorem cutDegree_le_log {n : ℕ} (hL : 1 ≤ Real.log n) : (cutDegree n:ℝ) ≤ Real.log n := by
  have h1 := cutDegree_le n hL
  have h2 : 1 ≤ Real.log (2+Real.log n) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have h3 : Real.log n^((1:ℝ)/11) ≤ Real.log n := by
    calc Real.log n^((1:ℝ)/11) ≤ Real.log n^(1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = Real.log n := Real.rpow_one _
  calc (cutDegree n:ℝ) ≤ Real.log n^((1:ℝ)/11)/Real.log (2+Real.log n) := h1
    _ ≤ Real.log n^((1:ℝ)/11)/1 := div_le_div_of_nonneg_left (by positivity) one_pos h2
    _ ≤ _ := by rw [div_one]; exact h3

theorem Negl.expSmall (hn : Tendsto nS atTop atTop) {f : ℕ → ℝ} (hf : Negl nS f) : ExpSmall nS f := by
  obtain ⟨c,hc,h1⟩ := hf
  have hL : ∀ᶠ k in atTop,1 ≤ Real.log (nS k) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).eventually (eventually_ge_atTop 1)
  refine ⟨c,hc,?_⟩
  filter_upwards [h1,hL] with k h1 hL
  have hn0 : (0:ℝ)<nS k := by
    by_contra h; push_neg at h
    have : (nS k:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this,Real.log_zero] at hL; linarith
  refine h1.trans ?_
  unfold cutError
  rw [Real.rpow_def_of_pos hn0]
  refine Real.exp_le_exp.2 ?_
  have := cutDegree_le_log hL
  nlinarith

/-- **`e^{C(1+k)^7}2^{-P}` is `ExpSmall` when `P\ge k^8/4`.** -/
theorem expSmall_pow2 (hn : Tendsto nS atTop atTop) {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (P : ℕ → ℕ)
    (hP : ∀ᶠ k in atTop,(cutDegree (nS k):ℝ)^8/4 ≤ P k)
    (hf : ∀ᶠ k in atTop,|f k| ≤ Real.exp (C*(1+(cutDegree (nS k):ℝ))^7)*(2:ℝ)^(-(P k:ℤ))) :
    ExpSmall nS f := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hP,hf,(cutDegree_seq hn).eventually (eventually_ge_atTop (8*(128*C+1)+1))] with k hP hf hK
  set K := (cutDegree (nS k):ℝ)
  have K1 : 1 ≤ K := by linarith
  have hl2 : (1/2:ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have e2 : (2:ℝ)^(-(P k:ℤ))=Real.exp (-(P k*Real.log 2)) := by
    rw [_root_.zpow_neg,zpow_natCast,← Real.exp_log (by positivity : (0:ℝ)<2^(P k)),Real.log_pow,← Real.exp_neg]
  rw [e2,← Real.exp_add] at hf
  refine hf.trans ?_
  unfold cutError
  refine Real.exp_le_exp.2 ?_
  have q1 : (1+K)^7 ≤ 128*K^7 := by
    have : 1+K ≤ 2*K := by linarith
    calc (1+K)^7 ≤ (2*K)^7 := pow_le_pow_left₀ (by linarith) this 7
      _ = 128*K^7 := by ring
  have q2 : K ≤ K^7 := le_self_pow₀ K1 (by norm_num)
  have q3 : (128*C+1)*K^7*8 ≤ K^8 := by
    have : K^8=K*K^7 := by ring
    rw [this]
    have h7 : 0 ≤ K^7 := by positivity
    nlinarith
  have q4 : K^8/8 ≤ P k*Real.log 2 := by
    have : K^8/8 ≤ K^8/4*(1/2) := by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ K) 8]
    have h8 : 0 ≤ K^8/4 := by positivity
    calc K^8/8 ≤ K^8/4*(1/2) := this
      _ ≤ P k*Real.log 2 := mul_le_mul hP hl2 (by norm_num) (Nat.cast_nonneg _)
  have q5 : C*(1+K)^7 ≤ C*(128*K^7) := mul_le_mul_of_nonneg_left q1 hC
  nlinarith

end SlabHeat3D
