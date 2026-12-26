import SlabHeat3D.M4KerTail
import SlabHeat3D.M4KerIntNegl

/-!
# M4: the long return window costs a small part of the margin

`interval_energy` passes the level inequalities from the window `[0,T]` to the long window
`[0,T']` (`T'=U_*`), paying `θ\ge 12b_0∫_T^{T'}g_A` with `2θ\le ξ_l/2`. With the uniform kernel bound
`g_A=\mathrm{kerG}` (`sloc_seq` with `B_t=1`), the tail is `\le 13Lc_{mix}a^4σ^2(1+T)^{-1/13}`
(`kerG_tail_le`), so for all large fixed `T`, uniformly in `T'\ge T` and `b_0\in[0,b_+]`,
`θ=ξ_l/4` works (`long_window`).
-/

namespace SlabHeat3D
open Filter Topology

theorem long_window {L mc a σ bp ξl : ℝ} (hL : 0 ≤ L) (hmc : 0 ≤ mc) (hbp : 0 ≤ bp) (hξ : 0<ξl) :
    ∀ᶠ T in atTop,0 ≤ T ∧ ∀ T' ≥ T,∀ b0,0 ≤ b0 → b0 ≤ bp →
      12*b0*(∫ t in T..T',kerG L mc a σ t) ≤ ξl/4 := by
  set K := L*mc*(a^4*σ^2) with hK
  have K0 : 0 ≤ K := by positivity
  set δ := ξl/(4*12*(bp+1)*(13*K+1)) with hδ
  have δ0 : 0<δ := by positivity
  have ht : Tendsto (fun T : ℝ => (1+T)^(-((1:ℝ)/13))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/13)).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  filter_upwards [ht (gt_mem_nhds δ0),eventually_ge_atTop (0:ℝ)] with T hT hT0
  refine ⟨hT0,fun T' hT' b0 hb0 hb0p => ?_⟩
  have h1 := kerG_tail_le (a:=a) (σ:=σ) hL hmc hT0 hT'
  have r0 : 0 ≤ (1+T)^(-((1:ℝ)/13)) := Real.rpow_nonneg (by linarith) _
  have hI0 : 0 ≤ ∫ t in T..T',kerG L mc a σ t :=
    intervalIntegral.integral_nonneg hT' fun t _ => kerG_nonneg hL hmc t
  have e1 : 12*b0*(∫ t in T..T',kerG L mc a σ t) ≤ 12*(bp+1)*((13*K+1)*(1+T)^(-((1:ℝ)/13))) := by
    have : ∫ t in T..T',kerG L mc a σ t ≤ (13*K+1)*(1+T)^(-((1:ℝ)/13)) := by
      rw [← hK] at h1; nlinarith
    have := mul_le_mul (by linarith : 12*b0 ≤ 12*(bp+1)) this hI0 (by positivity)
    linarith
  have e2 : 12*(bp+1)*((13*K+1)*(1+T)^(-((1:ℝ)/13))) ≤ 12*(bp+1)*((13*K+1)*δ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT.le (by positivity)) (by positivity)
  have e3 : 12*(bp+1)*((13*K+1)*δ) = ξl/4 := by
    simp only [δ]; field_simp
  linarith

end SlabHeat3D
