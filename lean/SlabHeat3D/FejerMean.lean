import SlabHeat3D.FejerInterior
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

def frameMean (f : PacketPoint → ℂ) (n : ℕ) (x : PacketPoint) :=
  ∫ t,(frameKernel n x t:ℂ)*f (framePoint t) ∂frameLaw

theorem frame_mean_bound {f : PacketPoint → ℂ} {C : ℝ} (hf : ∀ y,‖f y‖≤C)
    (n : ℕ) (x : PacketPoint) : ‖frameMean f n x‖≤C := by
  have h := frame_fejer_weight n x
  apply (norm_integral_le_of_norm_le (h.integrable.mul_const C) _).trans_eq
  · rw [integral_mul_const,h.mass,one_mul]
  · filter_upwards with t
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg _)]
    exact mul_le_mul_of_nonneg_left (hf _) (h.nonneg _)

/-- Fejér convergence at interior continuity points of the original
symbol. The constants here may depend on the point. -/
theorem frame_mean_limit {f : PacketPoint → ℂ} {C : ℝ} (hc : 0≤C) (hf : ∀ y,‖f y‖≤C)
    (mf : AEStronglyMeasurable (fun t => f (framePoint t)) frameLaw)
    {x : PacketPoint} (hx : x.1 ∈ Ioo (0:ℝ) 1) (c : ContinuousAt f x) :
    Tendsto (frameMean f · x) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  obtain ⟨L,p⟩ := interior_chord_bound hc hf hx c (half_pos hd)
  have u : Tendsto (fun n : ℕ => 16/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have v := (u.const_mul |L|).const_add (δ/2)
  rw [mul_zero,add_zero] at v
  filter_upwards [v.eventually (gt_mem_nhds (half_lt_self hd))] with n hn
  rw [dist_comm,dist_eq_norm]
  have h := frame_fejer_weight n x
  have i : Integrable (fun t => (frameKernel n x t:ℂ)*f (framePoint t)) frameLaw :=
    (h.integrable.mul_const C).mono' (h.integrable.ofReal.aestronglyMeasurable.mul mf)
      (ae_of_all _ fun t => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg _)]
        exact mul_le_mul_of_nonneg_left (hf _) (h.nonneg _))
  have e : f x=(∫ t,(frameKernel n x t:ℂ)*f x ∂frameLaw) := by
    rw [integral_mul_const,integral_complex_ofReal,h.mass,Complex.ofReal_one,one_mul]
  have ix : Integrable (fun t => (frameKernel n x t:ℂ)*f x) frameLaw := h.integrable.ofReal.mul_const _
  rw [e,frameMean,←integral_sub ix i]
  refine lt_of_le_of_lt ((norm_integral_le_of_norm_le
    ((h.integrable.mul_const (δ/2)).add (h.moment.const_mul |L|)) ?_).trans ?_) hn
  · filter_upwards [frame_interior] with t ht
    simp only [Pi.add_apply,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (h.nonneg t)]
    have a := p (framePoint t) (Ioo_subset_Icc_self ht.1)
    have b := mul_le_mul_of_nonneg_right (le_abs_self L) (packet_chord_nonneg x (framePoint t))
    exact (mul_le_mul_of_nonneg_left (a.trans (add_le_add le_rfl b)) (h.nonneg t)).trans_eq (by ring)
  · simp only [Pi.add_apply]
    rw [integral_add (h.integrable.mul_const (δ/2)) (h.moment.const_mul |L|),
      integral_mul_const,integral_const_mul,h.mass,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.small (abs_nonneg _))

end
end SlabHeat3D
