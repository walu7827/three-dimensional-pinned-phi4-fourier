import SlabHeat3D.PacketDensityInput
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Interval
/-- R6 §2, in lattice layers. -/
def packetWidth (n : ℕ) := (n:ℝ)^(3/4:ℝ)

variable {n : ℕ}
local notation "W" => packetWidth n

theorem packet_width_pos (hn : 0<n) : 0<W := by unfold packetWidth; positivity

theorem packet_width_top : Tendsto packetWidth atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp tendsto_natCast_atTop_atTop

theorem packet_layers_ratio : Tendsto (fun n : ℕ => ((n:ℝ)+1)/n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have t := h.const_add 1
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [add_div,div_self (by positivity : (n:ℝ)≠0)]

theorem packet_span_top : Tendsto (fun n : ℕ => ((n:ℝ)+1)/packetWidth n) atTop atTop := by
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1-3/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply (Tendsto.pos_mul_atTop zero_lt_one packet_layers_ratio t).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,packetWidth,Real.rpow_sub (by positivity : (0:ℝ)<n),Real.rpow_one]
  field_simp

theorem packet_relative_width :
    Tendsto (fun n : ℕ => packetWidth n/((n:ℝ)+1)) atTop (𝓝 0) := by
  apply packet_span_top.inv_tendsto_atTop.congr'
  filter_upwards with n
  change (((n:ℝ)+1)/packetWidth n)⁻¹=_
  simp [div_eq_mul_inv,mul_comm]

theorem packet_mesh_cost :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)/packetWidth n^2) atTop (𝓝 0) := by
  have t := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4*2-1)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := packet_layers_ratio.mul t
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (0:ℝ)<n := by positivity
  rw [Function.comp_apply,neg_sub,Real.rpow_sub p,Real.rpow_one,packetWidth,
    ←Real.rpow_mul_natCast p.le]
  norm_num
  field_simp

variable {X : ℝ} {b : ℕ → ℝ}

theorem packet_center_ratio (hb : Tendsto (fun n => b n/(n:ℝ)) atTop (𝓝 X)) :
    Tendsto (fun n => b n/((n:ℝ)+1)) atTop (𝓝 X) := by
  have t := hb.div packet_layers_ratio one_ne_zero
  rw [div_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  field_simp

theorem packet_interior_margin (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n => b n/((n:ℝ)+1)) atTop (𝓝 X)) :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ n : ℕ in atTop,
      δ*((n:ℝ)+1)≤b n ∧ b n≤(1-δ)*((n:ℝ)+1) := by
  let δ := min X (1-X)/2
  have a := min_le_left X (1-X)
  have c := min_le_right X (1-X)
  have p := lt_min hx.1 (sub_pos.mpr hx.2)
  refine ⟨δ,by unfold δ; linarith,?_⟩
  filter_upwards [hb.eventually_const_lt (show δ<X by unfold δ; linarith),
    hb.eventually_lt_const (show X<1-δ by unfold δ; linarith)] with n l r
  exact ⟨(le_div_iff₀ (by positivity)).mp l.le,(div_le_iff₀ (by positivity)).mp r.le⟩

end
end SlabHeat3D
