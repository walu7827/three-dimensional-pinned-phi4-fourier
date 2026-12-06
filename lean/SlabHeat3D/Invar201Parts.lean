import SlabHeat3D.Invar201Time
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "H" => harmonicAction U
local notation "z" => ((Real.sqrt n:ℂ)⁻¹)
variable {B : ℝ}
local notation "R₀" => growingWindows B n
local notation "w₀" => fun ξ => paperWeights R₀ (fun _ => 1) ξ

/-- R23 (201). The first layer has two boundary values. Later layers
have the phase average and the lower endpoint. Neither costs elapsed time. -/
theorem parts201 (hn : 0<n) (hb : 0<B) (ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    let y := layerY U R₀ (w₀ ξ) x (j+1)
    let u := nextLayerX U R₀ (w₀ ξ) x j
    layerSize (H y + ((ξ:ℂ)*Complex.I) • y) ≤ 2*layerSize u := by
  have hr := (window193 hb hn j ξ).1
  dsimp only
  rw [two_mul]
  rcases j.eq_zero_or_pos with rfl|hj
  · let u := nextLayerX U R₀ (w₀ ξ) x 0
    have e : layerY U R₀ (w₀ ξ) x (0+1)=layerIntegral U (R₀ 0) (portPhase ξ) u := by
      rw [layerY]
      rw [show (w₀ ξ) 0=portPhase ξ by funext t; simp [paperWeights] ]
      rfl
    rw [e,first_parts201 U hr.le]
    refine (sub201 _ _).trans (add_le_add_left ?_ _)
    rw [smul_layer_size,port_phase_unit,one_mul]
    exact div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt (propagate_contract p zero_le_one a s hr.le u)) (Real.sqrt_nonneg _)
  · rw [later_triangle p zero_le_one a ξ s R₀ (fun _ => 1) x hj,triangle_generator U hr]
    exact (sub201 _ _).trans (add_le_add (phase_mean201 p a s hr ξ _) le_rfl)

theorem tensor_parts201 (hn : 0<n) (hb : 0<B) (ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    let v := (slabV195 U B ξ x j).val
    layerSize (H v) ≤
      2*(Real.sqrt n)⁻¹*layerSize (z^j • nextLayerX U R₀ (w₀ ξ) x j)+|ξ| *layerSize v := by
  let y := layerY U R₀ (w₀ ξ) x (j+1)
  let c := (ξ:ℂ)*Complex.I
  let v := z^(j+1) • y
  have h : H v+c • v=z^(j+1) • (H y+c • y) := by
    rw [smul_add,smul_comm _ c]
    exact congrArg (fun u => u+c • v) (harmonic_complex_scale U _ y)
  change layerSize (H v)≤_+|ξ| *layerSize v
  have r := sub201 (H v+c • v) (c • v)
  rw [add_sub_cancel_right,h,smul_layer_size,smul_layer_size,show ‖c‖=|ξ| by simp [c] ] at r
  refine r.trans (add_le_add (le_trans
    (mul_le_mul_of_nonneg_left (parts201 p a s hn hb ξ x j) (norm_nonneg _)) ?_) le_rfl)
  rw [smul_layer_size,pow_succ',norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact le_of_eq (by ring)

end
end SlabHeat3D.EulerSum
