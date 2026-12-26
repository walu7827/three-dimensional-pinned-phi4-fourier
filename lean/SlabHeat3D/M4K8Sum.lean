import SlabHeat3D.M4K8Small

/-!
# M4: sums over the levels of errors below every `e^{-Ck^8}`

The errors of le:gr-sum carry a level index `i\le m` with `m\le A(1+k)`. A sum over the levels is at
most `m` times its largest term; choosing the largest level `i_k` on each slab reduces the sum to a
single sequence of levels (`k8Small_sum_range`): if `f_k(i_k)` is `K8Small` for every choice of
levels `i_k\le m_k`, so is `\sum_{i<m_k}f_k(i)`.
-/

namespace SlabHeat3D
open Filter Topology Finset

variable {nS : ℕ → ℕ}

theorem count_le_exp {A x : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) {m : ℝ} (hm : m ≤ A*(1+x)) :
    m ≤ Real.exp ((2*A+2)*(x^8+1)) := by
  have h1 : x ≤ x^8+1 := by
    rcases le_or_gt x 1 with h|h
    · nlinarith [pow_nonneg hx 8]
    · have : x ≤ x^8 := by
        calc x = x^1 := (pow_one x).symm
          _ ≤ x^8 := pow_le_pow_right₀ h.le (by norm_num)
      linarith
  have h8 : 1 ≤ x^8+1 := by have := pow_nonneg hx 8; linarith
  have a1 := mul_le_mul_of_nonneg_left h1 hA
  have a2 := mul_le_mul_of_nonneg_left h8 hA
  have e1 : A*(1+x) ≤ (2*A+1)*(x^8+1)+1 := by nlinarith
  have e2 := Real.add_one_le_exp ((2*A+1)*(x^8+1))
  have e3 : Real.exp ((2*A+1)*(x^8+1)) ≤ Real.exp ((2*A+2)*(x^8+1)) := Real.exp_le_exp.2 (by nlinarith)
  linarith

/-- **Sums over the levels.** -/
theorem k8Small_sum_range (mS : ℕ → ℕ) {A : ℝ} (hA : 0 ≤ A) (hm : ∀ k,(mS k:ℝ) ≤ A*(1+(cutDegree (nS k):ℝ)))
    (f : ℕ → ℕ → ℝ) (hf : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mS k) → K8Small nS (fun k => f k (iS k))) :
    K8Small nS (fun k => ∑ i ∈ range (mS k),f k i) := by
  classical
  have hsel : ∀ k,∃ i0 ≤ mS k,∀ i ∈ range (mS k),|f k i| ≤ |f k i0| := by
    intro k
    by_cases h : (range (mS k)).Nonempty
    · obtain ⟨i0,hi0,hmax⟩ := exists_max_image (range (mS k)) (fun i => |f k i|) h
      exact ⟨i0,(mem_range.1 hi0).le,hmax⟩
    · refine ⟨0,Nat.zero_le _,fun i hi => absurd ⟨i,hi⟩ h⟩
  choose iS hiS hmax using hsel
  have h1 := (hf iS hiS).mul_exp (g:=fun k => (mS k:ℝ)) (C0:=2*A+2) (by linarith)
    (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact count_le_exp hA (Nat.cast_nonneg _) (hm k))
  refine h1.mono (Eventually.of_forall fun k => ?_)
  rw [abs_mul,Nat.abs_cast]
  calc |∑ i ∈ range (mS k),f k i| ≤ ∑ i ∈ range (mS k),|f k i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (mS k),|f k (iS k)| := sum_le_sum (hmax k)
    _ = _ := by simp

end SlabHeat3D
