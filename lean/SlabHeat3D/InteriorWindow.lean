import SlabHeat3D.WrappedWindow
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap Interval
variable {n : ℕ}
variable (g : 𝓢(ℝ, ℂ))

open Fin.CommRing
variable {b : ∀ n,Fin (n+1)} {X : ℝ}

theorem open_fixed_shift (b : ℕ → ℝ) (h : ℤ) :
    Tendsto (fun n => cLength (openPacket g n (b n-h)-openPacket g n (b n)))
      atTop (𝓝 0) := by
  let C := SchwartzMap.seminorm ℝ 0 1 g*|(h:ℝ)|
  apply packet_small_of_uniform (a:=fun n => C/packetWidth n/Real.sqrt (packetWidth n))
  · have t := (packet_mesh_cost.mul packet_width_top.inv_tendsto_atTop).const_mul (C^2)
    rw [mul_zero,mul_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have w := packet_width_pos hn
    rw [Pi.inv_apply,div_pow (_/_ : ℝ) (Real.sqrt _),Real.sq_sqrt w.le]
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    intro r
    have w := packet_width_pos hn
    simp only [Pi.sub_apply,openPacket,layerSample,←sub_div,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply (envelope_lipschitz g _ _).trans_eq
    rw [←sub_div,sub_sub_sub_cancel_left,sub_sub_cancel,abs_div,abs_of_pos w]
    exact (mul_div_assoc _ _ _).symm

/-- R6 after (51). Includes h=0 and the fixed normal translations
in the trigonometric test. The centre hypothesis has denominator n. -/
theorem interior_window (hg : (∫ x,‖g x‖^2)=1) (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X)) (h : ℤ) :
    Tendsto (fun n => cLength ((fun r : Fin (n+1) => wrappedWindow g n (r+h-b n))-
      openPacket g n (b n).val)) atTop (𝓝 0) := by
  have l := (tendsto_const_nhds (x:=(h:ℝ))).div_atTop packet_layers_top
  have q := (packet_center_ratio (b:=fun n => (b n).val) hb).sub l
  simp only [sub_zero,←sub_div] at q
  apply packet_error_trans _ (open_fixed_shift g (fun n => (b n).val) h)
  apply packet_error_trans _ (period_interior g hx q)
  apply (wrapped_normalization_error g hg).congr
  intro n
  unfold cLength cMass
  simp only [Pi.sub_apply,←wrapped_shift]
  exact congrArg Real.sqrt ((((Equiv.addRight (h:Fin (n+1))).trans
    (Equiv.subRight (b n))).sum_comp (fun r => ‖wrappedWindow g n r-wrapped g n r‖^2)).symm)

end
end SlabHeat3D
