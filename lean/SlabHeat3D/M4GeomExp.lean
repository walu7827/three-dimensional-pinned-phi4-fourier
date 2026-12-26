import SlabHeat3D.M4ExpSmall

/-!
# M4: the geometric decay over `⌊B/(2T_0)⌋-2` windows is `e^{-ck}`-small

`expSmall_geom_floor`: for `0 ≤ ρ < 1`, `T_0>0` and `B ≥ K`, the factor `ρ^{⌊B/(2T_0)⌋-2}C_e` of the
iterated energy bound is `ExpSmall`. Write `ρ ≤ ρ'=\max(ρ,1/2)=e^{-δ}`; then
`ρ^N ≤ e^{-δN} ≤ e^{3δ}e^{-(δ/(2T_0))K}`.
-/

namespace SlabHeat3D
open Filter Topology

variable {nS : ℕ → ℕ}

theorem expSmall_cutError (c : ℝ) (hc : 0<c) : ExpSmall nS (fun k => cutError c (nS k)) :=
  ⟨c,hc,Eventually.of_forall fun k => by rw [abs_of_nonneg (cutError_nonneg _ _)]⟩

/-- **The geometric decay over the windows is `e^{-ck}`-small.** -/
theorem expSmall_geom_floor (hn : Tendsto nS atTop atTop) {ρ T0 Ce : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ<1)
    (hT0 : 0<T0) {BS : ℕ → ℝ} (hB : ∀ᶠ k in atTop,(cutDegree (nS k):ℝ) ≤ BS k) :
    ExpSmall nS (fun k => ρ^(⌊BS k/(2*T0)⌋₊-2)*Ce) := by
  set ρ' : ℝ := max ρ (1/2) with hρ'
  have hρ'0 : 0<ρ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ'1 : ρ'<1 := max_lt hρ1 (by norm_num)
  set δ : ℝ := -Real.log ρ' with hδ
  have hδ0 : 0<δ := by rw [hδ]; exact neg_pos.2 (Real.log_neg hρ'0 hρ'1)
  have hρe : ρ'=Real.exp (-δ) := by rw [hδ,neg_neg,Real.exp_log hρ'0]
  have h := (expSmall_cutError (nS:=nS) (δ/(2*T0)) (by positivity)).const_mul hn (|Ce| * Real.exp (3*δ))
  refine h.mono ?_
  filter_upwards [hB] with k hk
  have hK0 : (0:ℝ) ≤ cutDegree (nS k) := Nat.cast_nonneg _
  set N := ⌊BS k/(2*T0)⌋₊-2 with hN
  have hNr : BS k/(2*T0)-3 ≤ (N:ℝ) := by
    have h1 : BS k/(2*T0) < (⌊BS k/(2*T0)⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
    have h2 : ((⌊BS k/(2*T0)⌋₊:ℝ))-2 ≤ (N:ℝ) := by
      rw [hN]
      have h3 : (⌊BS k/(2*T0)⌋₊:ℝ) ≤ ((⌊BS k/(2*T0)⌋₊-2:ℕ):ℝ)+2 := by
        have : ⌊BS k/(2*T0)⌋₊ ≤ (⌊BS k/(2*T0)⌋₊-2)+2 := by omega
        exact_mod_cast this
      linarith
    linarith
  have hBK : (cutDegree (nS k):ℝ)/(2*T0) ≤ BS k/(2*T0) := div_le_div_of_nonneg_right hk (by positivity)
  have hpow : ρ^N ≤ Real.exp (3*δ)*cutError (δ/(2*T0)) (nS k) := by
    calc ρ^N ≤ ρ'^N := pow_le_pow_left₀ hρ0 (le_max_left _ _) _
      _ = Real.exp (-δ*N) := by rw [hρe,← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (3*δ+-(δ/(2*T0)*cutDegree (nS k))) := Real.exp_le_exp.2 (by
          have : δ/(2*T0)*cutDegree (nS k) = δ*((cutDegree (nS k):ℝ)/(2*T0)) := by ring
          rw [this]; nlinarith)
      _ = _ := by unfold cutError; rw [Real.exp_add]
  have hce := cutError_nonneg (δ/(2*T0)) (nS k)
  rw [abs_mul,abs_of_nonneg (pow_nonneg hρ0 _)]
  rw [abs_of_nonneg (show 0 ≤ |Ce| * Real.exp (3*δ)*cutError (δ/(2*T0)) (nS k) by positivity)]
  calc ρ^N*|Ce| ≤ (Real.exp (3*δ)*cutError (δ/(2*T0)) (nS k))*|Ce| := mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    _ = _ := by ring

end SlabHeat3D
