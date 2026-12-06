import SlabHeat3D.LayerSequence
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


/-- A common one-step constant. The degree multiplier is still local
to the layer at which it occurs. -/
def layerRate (ν g C : ℝ) := 13*freshCost ν g C+threeCost ν C+Real.sqrt ((1/ν^2)^3)

theorem layer_rate_bounds {ν g C : ℝ} (hg : 0≤g) (hc : 0<C) :
    0≤layerRate ν g C ∧ freshCost ν g C≤layerRate ν g C ∧
    13*freshCost ν g C≤layerRate ν g C ∧ threeCost ν C≤layerRate ν g C ∧
    Real.sqrt ((1/ν^2)^3)≤layerRate ν g C := by
  have f := fresh_cost_pos (ν:=ν) hg hc
  have t : 0≤threeCost ν C := Real.sqrt_nonneg _
  have s := Real.sqrt_nonneg ((1/ν^2)^3)
  unfold layerRate
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def layerBudget (L : ℝ) (j : ℕ) := Real.exp ((L+6)*(j:ℝ)^2)

theorem layer_budget_pos (L : ℝ) (j : ℕ) : 0<layerBudget L j := Real.exp_pos _

theorem layer_budget_step {L : ℝ} (hl : 0≤L) (j : ℕ) :
    (1+((layerPred j:ℝ)+1)*L)*layerBudget L j≤layerBudget L (j+1) := by
  have d : (layerPred j:ℝ)+1=2*(j:ℝ)+2 := by exact_mod_cast layer_degree j
  let x := 2*(j:ℝ)+2
  have a : 1+x*L≤Real.exp x*Real.exp L := by
    have h := mul_le_mul (Real.add_one_le_exp x) (Real.add_one_le_exp L)
      (by linarith) (Real.exp_pos x).le
    have p : 0≤x := by unfold x; positivity
    linarith
  rw [d,layerBudget,layerBudget,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  unfold x
  nlinarith [mul_nonneg hl (Nat.cast_nonneg (α:=ℝ) j)]

theorem layer_budget_mul {L : ℝ} (hl : 0≤L) (j : ℕ) :
    ((layerPred j:ℝ)+1)*L*layerBudget L j≤layerBudget L (j+1) := by
  have h := layer_budget_step hl j
  linarith only [h,layer_budget_pos L j]

theorem layer_budget_six {L : ℝ} (hl : 0≤L) (j : ℕ) :
    layerBudget L (j+1)≤Real.exp ((L+6)*((j:ℝ)+1)^6) := by
  rw [layerBudget,Nat.cast_add,Nat.cast_one,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)

end
end SlabHeat3D
