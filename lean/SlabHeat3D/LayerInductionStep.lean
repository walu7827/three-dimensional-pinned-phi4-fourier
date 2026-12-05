import SlabHeat3D.LayerBudget
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


theorem layer_product_step {L P D S R : ℝ} (hl : 0≤L) (hp : 0≤P) (hd : 0≤D) (hs : 0≤S)
    (j : ℕ) :
    ((layerPred j:ℝ)+1)*(L*Real.sqrt R*(layerBudget L j*(P*(D*S))))≤
      layerBudget L (j+1)*(P*Real.sqrt R*(D*S)) := by
  apply le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (layer_budget_mul hl j)
    (show 0≤P*Real.sqrt R*(D*S) by positivity))

theorem layer_fresh_gain {r R A D : ℝ} (hr : 0<r) (le : r≤R) (hd : 0≤D) :
    D≤Real.sqrt R*max A (D/Real.sqrt r) := by
  have p := Real.sqrt_pos.mpr hr
  have q := (div_le_iff₀ p).mp (le_max_right A (D/Real.sqrt r))
  rw [mul_comm] at q
  exact q.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt le)
    (le_max_of_le_right (div_nonneg hd p.le)))

theorem layer_pair_step {L P D S R r A F G x H : ℝ} (hl : 0≤L) (hp : 0≤P) (hd : 0≤D)
    (hs : 0≤S) (hr : 0<r) (le : r≤R) (f : F≤L) (g : G≤L)
    (hx : 0≤x) (hh : 0≤H) (j : ℕ)
    (size : x≤layerBudget L j*(P*(D*S)))
    (pair : H≤layerBudget L j*(P*(max A (D/Real.sqrt r)*S))) :
    ((layerPred j:ℝ)+1)*max (F*x) (G*Real.sqrt R*H)≤
      layerBudget L (j+1)*(P*Real.sqrt R*(max A (D/Real.sqrt r)*S)) := by
  have p := (layer_budget_pos L j).le
  have v : 0≤max A (D/Real.sqrt r) := le_max_of_le_right (by positivity)
  apply le_trans _ (layer_product_step hl hp v hs j)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le
  · apply (mul_le_mul f size hx hl).trans
    have a := mul_le_mul_of_nonneg_left
      (layer_fresh_gain (A:=A) hr le hd) (show 0≤L*layerBudget L j*P*S by positivity)
    linarith only [a]
  · exact mul_le_mul (mul_le_mul_of_nonneg_right g (Real.sqrt_nonneg _)) pair hh (by positivity)

end
end SlabHeat3D
