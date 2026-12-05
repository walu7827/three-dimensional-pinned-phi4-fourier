import SlabHeat3D.EnvelopeSample
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap Interval
variable {n : ℕ}

theorem packet_small_of_uniform {u : ∀ n,Fin (n+1) → ℂ} {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(a n)^2) atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop,∀ r,‖u n r‖≤a n) :
    Tendsto (fun n => cLength (u n)) atTop (𝓝 0) := by
  have t : Tendsto (fun n => cMass (u n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by rw [←c_length_sq]; positivity) ?_ ha
    filter_upwards [hu] with n h
    unfold cMass
    apply (sum_le_sum (fun r _ => pow_le_pow_left₀ (norm_nonneg _) (h r) 2)).trans_eq
    simp
  simpa only [Real.sqrt_zero] using t.sqrt

theorem packet_far_small {u : ∀ n,Fin (n+1) → ℂ} (C : ℝ)
    (hu : ∀ᶠ n : ℕ in atTop,∀ r,
      ‖u n r‖≤C*(packetWidth n/((n:ℝ)+1))^2/Real.sqrt (packetWidth n)) :
    Tendsto (fun n => cLength (u n)) atTop (𝓝 0) := by
  apply packet_small_of_uniform _ hu
  have h := (packet_relative_width.pow 3).const_mul (C^2)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have w := packet_width_pos hn
  rw [div_pow (_*_ : ℝ) (Real.sqrt _),Real.sq_sqrt w.le]
  field_simp

theorem packet_length_transfer {u v : ∀ n,Fin (n+1) → ℂ}
    (h : Tendsto (fun n => cLength (u n-v n)) atTop (𝓝 0))
    (t : Tendsto (fun n => cLength (v n)) atTop (𝓝 1)) :
    Tendsto (fun n => cLength (u n)) atTop (𝓝 1) := by
  have z : Tendsto (fun n => cLength (u n)-cLength (v n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) _ h
    intro n
    simp only [coeff_length,WithLp.toLp_sub]
    exact abs_norm_sub_norm_le _ _
  simpa only [sub_add_cancel,zero_add] using z.add t

theorem packet_error_trans {u v w : ∀ n,Fin (n+1) → ℂ}
    (h : Tendsto (fun n => cLength (u n-v n)) atTop (𝓝 0))
    (t : Tendsto (fun n => cLength (v n-w n)) atTop (𝓝 0)) :
    Tendsto (fun n => cLength (u n-w n)) atTop (𝓝 0) := by
  have z := h.add t
  rw [zero_add] at z
  apply squeeze_zero (fun _ => coeff_nonneg _) _ z
  intro n
  simpa only [sub_add_sub_cancel] using coeff_add (u n-v n) (v n-w n)

end
end SlabHeat3D
