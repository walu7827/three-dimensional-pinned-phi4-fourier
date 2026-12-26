import SlabHeat3D.M4ExpSmall

/-!
# M4: sums of `e^{-ck}`-small errors over the levels

The error `η_*` of pr:dir-energy collects one error per level `i\le m` with `m\le C(1+k)`. Each
per-level bound is `ExpSmall` along every choice of level (`expSmall_lastInsB`, …). The sum is
at most `(m+1)` times the largest term, which is attained at some level, and a factor linear in
`k` is absorbed by halving the rate (`ExpSmall.mul_lin`, `expSmall_sum_range`).
-/

namespace SlabHeat3D
open Filter Finset

variable {nS : ℕ → ℕ}

/-- `C(1+K)\le e^{cK/2}` for large `K`. -/
theorem lin_le_exp_half {c C : ℝ} (hc : 0<c) (hC : 0 ≤ C) {K : ℝ} (hK1 : 1 ≤ K) (hK : 32*(C+1)/c^2 ≤ K) :
    C*(1+K) ≤ Real.exp (c/2*K) := by
  have e : Real.exp (c/2*K)=Real.exp (c/4*K)^2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h1 : 1+c/4*K ≤ Real.exp (c/4*K) := by have := Real.add_one_le_exp (c/4*K); linarith
  have h0 : 0 ≤ 1+c/4*K := by positivity
  have h2 : (c/4*K)^2 ≤ Real.exp (c/4*K)^2 := by
    have : c/4*K ≤ Real.exp (c/4*K) := by linarith
    exact pow_le_pow_left₀ (by positivity) this 2
  rw [e]
  refine le_trans ?_ h2
  have hc2 : 0<c^2 := by positivity
  have : 32*(C+1) ≤ c^2*K := by rw [div_le_iff₀ hc2] at hK; linarith
  nlinarith

/-- **An `ExpSmall` error times a factor linear in `k` is `ExpSmall`.** -/
theorem ExpSmall.mul_lin (hn : Tendsto nS atTop atTop) {f g : ℕ → ℝ} (hf : ExpSmall nS f) {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ᶠ k in atTop,|g k| ≤ C*(1+(cutDegree (nS k):ℝ))) :
    ExpSmall nS (fun k => g k*f k) := by
  obtain ⟨c,hc,h1⟩ := hf
  refine ⟨c/2,by linarith,?_⟩
  filter_upwards [h1,hg,(cutDegree_seq hn).eventually (eventually_ge_atTop (max 1 (32*(C+1)/c^2)))]
    with k h1 hg hK
  set K := (cutDegree (nS k):ℝ)
  have hl := lin_le_exp_half hc hC (le_of_max_le_left hK) (le_of_max_le_right hK)
  unfold cutError at h1 ⊢
  have e : Real.exp (-(c/2*K))=Real.exp (-(c*K))*Real.exp (c/2*K) := by
    rw [← Real.exp_add]; ring_nf
  rw [abs_mul,e]
  calc |g k| * |f k| ≤ (C*(1+K))*Real.exp (-(c*K)) :=
        mul_le_mul hg h1 (abs_nonneg _) (hC.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k))]))
    _ ≤ Real.exp (c/2*K)*Real.exp (-(c*K)) := mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le
    _ = _ := by ring

/-- **The sum over the levels `i\le m_k` of errors `ExpSmall` along every choice of level.** -/
theorem expSmall_sum_range (hn : Tendsto nS atTop atTop) (mS : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ᶠ k in atTop,(mS k:ℝ) ≤ C*(1+(cutDegree (nS k):ℝ))) (f : ℕ → ℕ → ℝ)
    (h : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mS k) → ExpSmall nS (fun k => f k (iS k))) :
    ExpSmall nS (fun k => ∑ i ∈ range (mS k+1),f k i) := by
  choose σ hσ hmax using fun k => exists_max_image (range (mS k+1)) (fun i => |f k i|) ⟨0,by simp⟩
  have hσ' : ∀ k,σ k ≤ mS k := fun k => Nat.lt_succ_iff.1 (mem_range.1 (hσ k))
  have h1 := (h σ hσ').mul_lin hn (C:=C+1) (by linarith) (g:=fun k => ((mS k:ℝ)+1)) (by
    filter_upwards [hm] with k hm
    rw [abs_of_nonneg (by positivity)]
    have : (0:ℝ) ≤ cutDegree (nS k) := Nat.cast_nonneg _
    nlinarith)
  refine h1.mono (Eventually.of_forall fun k => ?_)
  calc |∑ i ∈ range (mS k+1),f k i| ≤ ∑ i ∈ range (mS k+1),|f k i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (mS k+1),|f k (σ k)| := sum_le_sum fun i hi => hmax k i hi
    _ = ((mS k:ℝ)+1)*|f k (σ k)| := by simp
    _ ≤ _ := by simp only [abs_mul]; rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (mS k:ℝ)+1)]

end SlabHeat3D
