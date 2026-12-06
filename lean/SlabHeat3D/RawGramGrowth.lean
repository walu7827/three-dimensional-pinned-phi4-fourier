import SlabHeat3D.RawAppellGram
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {ν g : ℝ} (hν : 0<ν) (hg : 0≤g)

def rawGramExponent (ν g : ℝ) := 2*(2*summedRankBase ν g 4+28)

include hν hg

theorem raw_gram_cost_nonneg (r : ℕ) : 0≤rawGramCost ν g r := by
  have hn := summed_rank_base_nonneg hν hg (by norm_num : (0:ℝ)≤4)
  unfold rawGramCost componentRankCost
  positivity

/-- R21 §2, before the tensor change of coordinates. The same constant
works simultaneously for all pairs of orders at most L. -/
theorem raw_gram_growth {r L : ℕ} (hr : r≤2*L) :
    rawGramCost ν g r≤Real.exp (rawGramExponent ν g*((L:ℝ)+1)^2) := by
  let B := 2*summedRankBase ν g 4
  have hn := summed_rank_base_nonneg hν hg (by norm_num : (0:ℝ)≤4)
  have hb : 0≤B := by unfold B; positivity
  have e (x : ℝ) : x≤Real.exp x := by linarith only [Real.add_one_le_exp x]
  have h : (r:ℝ)≤2*((L:ℝ)+1) := by
    have a : (r:ℝ)≤2*(L:ℝ) := by exact_mod_cast hr
    linarith
  calc
    _=(B*(r:ℝ)^14)^r := by unfold rawGramCost componentRankCost B; ring
    _≤(Real.exp B*Real.exp (r:ℝ)^14)^r :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul (e B) (pow_le_pow_left₀ (by positivity) (e _) _) (by positivity)
          (Real.exp_pos _).le) _
    _≤_ := by
      rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp]
      push_cast
      have a : B+14*(r:ℝ)≤(B+28)*((L:ℝ)+1) := by
        nlinarith only [h,mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) L)]
      exact (mul_le_mul h a (by positivity) (by positivity)).trans_eq (by unfold rawGramExponent B; ring)

end
end SlabHeat3D
