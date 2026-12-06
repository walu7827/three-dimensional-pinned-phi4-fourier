import SlabHeat3D.OmittedLayerBound
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

theorem omitted_cost_small (c H L : ℝ) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ p : ℕ in atTop,∀ᶠ n : ℕ in atTop,L*omittedCost c H p n<δ := by
  filter_upwards [((growing_majorant_tail c H).const_mul (L*3)).eventually
    (gt_mem_nhds (show (L*3)*0<δ/2 by linarith))] with p hp
  filter_upwards [((last_ratio_zero c H).const_mul L).eventually
    (gt_mem_nhds (show L*0<δ/2 by linarith))] with n hn
  unfold omittedCost
  linarith

theorem unit_weight_mass {B : ℝ} {n : ℕ} (hb : 0<B) (hn : 0<n) {w : ℝ → ℂ}
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) (B*n))))
    (unit : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (B*n)),‖w t‖≤1) :
    markIntegral (B*n) w+timeSize (B*n) w/Real.sqrt n≤13+Real.sqrt B := by
  have ht : 0<B*n := by positivity
  apply add_le_add (mark_integral_le ht.le hw unit)
  rw [div_le_iff₀ (by positivity : 0<Real.sqrt n),←Real.sqrt_mul hb.le]
  exact time_size_le ht hw unit

end
end SlabHeat3D
