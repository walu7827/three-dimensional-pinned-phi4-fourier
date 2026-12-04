import SlabHeat3D.AnchoredSum

namespace SlabHeat3D
open Finset Matrix Filter
open scoped Matrix Real Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false


/-- All but one of r labels are summed. -/
def summedRankCost (ν g D : ℝ) (r : ℕ) :=
  rankPrefactor ν g D r*tailCost ν g r^(r-1)

def summedRankBase (ν g D : ℝ) :=
  rankBase ν D (slabGreenBound ν g)*(2*(1+1/slabDecayRate ν g))^3

variable {ν g D : ℝ} (hν : 0<ν) (hg : 0≤g) (hd : 0≤D) {r : ℕ} (hr : 0<r)

include hν hg hr
theorem tail_cost_growth :
    1≤tailCost ν g r ∧
    tailCost ν g r≤(2*(1+1/slabDecayRate ν g))^3*(r:ℝ)^6 := by
  have a := slab_decay_pos hν hg
  have p : (1:ℝ)≤r := by exact_mod_cast hr
  have q : 1≤(r:ℝ)^2 := one_le_pow₀ p
  have t := rank_rate_pos hν hg hr
  constructor
  · unfold tailCost
    apply one_le_pow₀
    have u : 0≤1/rankRate ν g r := by positivity
    linarith
  · unfold tailCost rankRate
    rw [div_div_eq_mul_div,one_mul]
    have u : 1+(r:ℝ)^2/slabDecayRate ν g≤(1+1/slabDecayRate ν g)*r^2 := by
      rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
      exact add_le_add_left q _
    calc
      _≤(2*((1+1/slabDecayRate ν g)*r^2))^3 := by gcongr
      _=_ := by ring

include hd
/-- R21 §2, step 2. The coefficient is independent of the rank,
both slab dimensions and the interpolation parameter. -/
theorem summed_rank_growth :
    summedRankCost ν g D r≤(summedRankBase ν g D*(r:ℝ)^13)^r := by
  obtain ⟨a,b⟩ := tail_cost_growth hν hg hr
  unfold summedRankCost
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ a (Nat.sub_le r 1)).trans
    (pow_le_pow_left₀ (zero_le_one.trans a) b r)) (rank_prefactor_nonneg hν hg hd r)).trans_eq
  unfold rankPrefactor summedRankBase
  rw [←mul_pow]
  congr 1
  ring


end
end SlabHeat3D
