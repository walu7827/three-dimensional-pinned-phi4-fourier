import SlabHeat3D.M4RhoNegl

/-!
# M4: the choices of the cuts `R` and `N` along the sequence

For le:gr-sum: the row cut `R=rgCut(H+T,\max(κ,K),\min(τ_0,c),n)` kills both
`e^{2Hκ}e^{-τ_0R}` and `e^{TK}e^{-cR}` below `1/n` (`rgCut_two`), and the cube cut
`N=\lfloor\min(n,M)/3\rfloor` has `2N<n+1`, `2N<M` and `(12/(N+1))^{1/4}` negligible
(`cubeCut_props`, `negl_cubeCut`).
-/

namespace SlabHeat3D
open Filter Topology
noncomputable section

variable {nS : ℕ → ℕ}

/-- One row cut for both conditions. -/
theorem rgCut_two {H T κ K τ₀ c : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T) (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hτ : 0<τ₀) (hc : 0<c)
    {n : ℕ} (hn : 0 < (n:ℝ)) :
    Real.exp (2*H*κ)*Real.exp (-τ₀*rgCut (H+T) (max κ K) (min τ₀ c) n) ≤ 1/n ∧
    Real.exp (T*K)*Real.exp (-c*rgCut (H+T) (max κ K) (min τ₀ c) n) ≤ 1/n := by
  have h := rgCut_spec (H:=H+T) (κ:=max κ K) (lt_min hτ hc) hn
  set R : ℝ := (rgCut (H+T) (max κ K) (min τ₀ c) n:ℝ)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hm1 : κ ≤ max κ K := le_max_left _ _
  have hm2 : K ≤ max κ K := le_max_right _ _
  have hm0 : 0 ≤ max κ K := hκ.trans hm1
  have hn1 := min_le_left τ₀ c
  have hn2 := min_le_right τ₀ c
  rw [← Real.exp_add] at h ⊢
  rw [← Real.exp_add]
  constructor
  · refine le_trans (Real.exp_le_exp.2 ?_) h
    have : 2*H*κ ≤ 2*(H+T)*max κ K := by nlinarith
    nlinarith
  · refine le_trans (Real.exp_le_exp.2 ?_) h
    have : T*K ≤ 2*(H+T)*max κ K := by nlinarith
    nlinarith

/-- The cube cut fits in the box. -/
theorem cubeCut_props {n M : ℕ} (hM : 1 ≤ M) : 2*(min n M/3) < n+1 ∧ 2*(min n M/3) < M := by
  constructor <;> omega

/-- The cube cut error is negligible. -/
theorem negl_cubeCut (hn : Tendsto nS atTop atTop) (MS : ℕ → ℕ) {a : ℝ} (ha : 0<a)
    (hM : ∀ᶠ k in atTop,a*nS k ≤ MS k) :
    Negl nS (fun k => (12/(((min (nS k) (MS k)/3:ℕ):ℝ)+1))^(1/4:ℝ)) := by
  set b := min 1 a with hb
  have hb0 : 0<b := lt_min one_pos ha
  have hb1 : b ≤ 1 := min_le_left _ _
  have hba : b ≤ a := min_le_right _ _
  refine (((negl_rpow (nS:=nS) (1/4) (by norm_num)).mul_coarse hn (Coarse.const hn ((36/b)^(1/4:ℝ))))).mono ?_
  filter_upwards [hM,npos_eventually hn] with k hk h1
  have hnk : (0:ℝ) < nS k := by linarith
  have hmin : b*nS k ≤ ((min (nS k) (MS k):ℕ):ℝ) := by
    rcases le_total (nS k) (MS k) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith [mul_le_mul_of_nonneg_right hba hnk.le]
  have hN : ((min (nS k) (MS k):ℕ):ℝ) ≤ 3*(((min (nS k) (MS k)/3:ℕ):ℝ)+1) := by
    have : min (nS k) (MS k) ≤ 3*(min (nS k) (MS k)/3+1) := by omega
    exact_mod_cast this
  have hpos : (0:ℝ) < ((min (nS k) (MS k)/3:ℕ):ℝ)+1 := by positivity
  have hq : 12/(((min (nS k) (MS k)/3:ℕ):ℝ)+1) ≤ (36/b)*(nS k:ℝ)^(-1:ℝ) := by
    rw [Real.rpow_neg_one, div_le_iff₀ hpos]
    have : 0 < b*nS k := by positivity
    rw [show 36/b*(nS k:ℝ)⁻¹*(((min (nS k) (MS k)/3:ℕ):ℝ)+1) = 12*(3*(((min (nS k) (MS k)/3:ℕ):ℝ)+1))/(b*nS k) by
      field_simp; norm_num]
    rw [le_div_iff₀ this]; nlinarith
  have h0 : 0 ≤ 12/(((min (nS k) (MS k)/3:ℕ):ℝ)+1) := by positivity
  rw [abs_of_nonneg (Real.rpow_nonneg h0 _),abs_of_nonneg (by positivity)]
  calc (12/(((min (nS k) (MS k)/3:ℕ):ℝ)+1))^(1/4:ℝ) ≤ ((36/b)*(nS k:ℝ)^(-1:ℝ))^(1/4:ℝ) :=
        Real.rpow_le_rpow h0 hq (by norm_num)
    _ = (nS k:ℝ)^(-(1/4:ℝ))*(36/b)^(1/4:ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hnk.le]; ring_nf

end

end SlabHeat3D
