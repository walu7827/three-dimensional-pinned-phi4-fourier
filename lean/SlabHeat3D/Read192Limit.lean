import SlabHeat3D.Read192Cut
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

open MeasureTheory

theorem vanish192 {f : ℕ → ℝ} {A B : ℝ} (ap : 0≤A)
    (nonneg : ∀ᶠ n in atTop,0≤f n)
    (h : ∀ δ : ℝ,0<δ → ∃ K : ℝ,∀ᶠ n in atTop,f n≤K*(B/Real.sqrt n)+δ*A) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact nonneg.mono (fun _ hn => hb.trans_le hn)
  intro b hb
  let δ := b/2/(A+1)
  have pos : 0<δ := by unfold δ; positivity
  have err : δ*A≤b/2 := by
    calc
      _ ≤ δ*(A+1) := mul_le_mul_of_nonneg_left (by linarith) pos.le
      _ = _ := div_mul_cancel₀ _ (by linarith : A+1≠0)
  obtain ⟨K,hk⟩ := h δ pos
  have z : Tendsto (fun n : ℕ => B/Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have w := z.const_mul K
  rw [mul_zero] at w
  filter_upwards [hk,w.eventually_lt_const (half_pos hb)] with n v r
  exact v.trans_lt ((add_lt_add_of_lt_of_le r err).trans_le (by linarith))

theorem short_limit192 {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ} {A B : ℝ}
    (point : ∀ t,0≤t → Tendsto (fun n => F n t) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop,Continuous (F n) ∧ (∀ t,0≤t → 0≤F n t ∧ F n t≤A) ∧
      0≤g n ∧ ∀ D : ℝ,0≤D → g n≤(∫ t in Icc 0 D,F n t)+B*delay193 D) :
    Tendsto g atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact h.mono (fun _ hn => hb.trans_le hn.2.2.1)
  intro b hb
  have w := delay193_atTop.const_mul B
  rw [mul_zero] at w
  obtain ⟨D,hd,tail⟩ := ((eventually_ge_atTop 0).and (w.eventually_lt_const (half_pos hb))).exists
  have z := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Icc (0:ℝ) D)) (F:=F) (f:=fun _ => (0:ℝ)) (fun _ => A)
    (by filter_upwards [h] with n v; exact v.1.aestronglyMeasurable)
    (by
      filter_upwards [h] with n v
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (v.2.1 t ht.1).1]
      exact (v.2.1 t ht.1).2)
    (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact point t ht.1)
  simp only [integral_zero] at z
  filter_upwards [h,z.eventually_lt_const (half_pos hb)] with n v r
  exact (v.2.2.2 D hd).trans_lt ((add_lt_add r tail).trans_le (by linarith))

end
end SlabHeat3D.EulerSum
