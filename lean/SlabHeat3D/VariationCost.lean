import SlabHeat3D.RawGramGrowth
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


/-- A common base for the ordinary and inserted cumulants in R21 §2.
The rank argument counts the original labels in the entire partition. -/
def variationBase (ν g : ℝ) :=
  1+|2*summedRankBase ν g 4|+|2*summedRankBase ν g (max 4 (1+6*(1/ν^2)))|

def variationFactor (ν g : ℝ) (r : ℕ) := variationBase ν g*((r:ℝ)+2)^13

def variationCost (ν g : ℝ) (r : ℕ) :=
  ((r:ℝ)+2)^r*(((r:ℝ)+2)^2*variationFactor ν g r^(r+2))

def variationExponent (ν g : ℝ) := 2*(variationBase ν g+28)

theorem variation_base_one (ν g : ℝ) : 1≤variationBase ν g :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem variation_factor_one (ν g : ℝ) (r : ℕ) : 1≤variationFactor ν g r :=
  one_le_mul_of_one_le_of_one_le (variation_base_one _ _)
    (one_le_pow₀ (by have : 0≤(r:ℝ) := Nat.cast_nonneg _; linarith))

theorem variation_cost_nonneg (ν g : ℝ) (r : ℕ) : 0≤variationCost ν g r := by
  have a := zero_le_one.trans (variation_factor_one ν g r)
  unfold variationCost
  positivity

theorem variation_cost_growth (ν g : ℝ) {r L : ℕ} (hr : r≤2*L) :
    variationCost ν g r≤Real.exp (variationExponent ν g*((L:ℝ)+1)^2) := by
  let B := variationBase ν g
  have hb : 0≤B := zero_le_one.trans (variation_base_one _ _)
  have e (x : ℝ) : x≤Real.exp x := by linarith only [Real.add_one_le_exp x]
  have h : (r:ℝ)+2≤2*((L:ℝ)+1) := by
    have a : (r:ℝ)≤2*(L:ℝ) := by exact_mod_cast hr
    linarith
  calc
    _=(B*((r:ℝ)+2)^14)^(r+2) := by
      rw [variationCost,←mul_assoc,←pow_add,←mul_pow,variationFactor]
      unfold B
      ring
    _≤(Real.exp B*Real.exp ((r:ℝ)+2)^14)^(r+2) :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul (e B) (pow_le_pow_left₀ (by positivity) (e _) _) (by positivity)
          (Real.exp_pos _).le) _
    _≤_ := by
      rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp]
      push_cast
      have a : B+14*((r:ℝ)+2)≤(B+28)*((L:ℝ)+1) := by
        nlinarith only [h,mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) L)]
      exact (mul_le_mul h a (by positivity) (by positivity)).trans_eq (by unfold variationExponent B; ring)

end
end SlabHeat3D
