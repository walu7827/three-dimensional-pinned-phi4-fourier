import SlabHeat3D.StSymbolWard
import SlabHeat3D.OddGreen
import SlabHeat3D.StaticPairBound
import SlabHeat3D.SlabWeightedGreen

/-! # M3, Lemma st-symbol: `Σ` and `N_3` are exponentially banded

Paper (proof of Lemma st-symbol): "Both `Σ` and `N_3` … are exponentially
banded in physical distance."

The Gibbs comparison `small_odd_green` gives `0 ≤ Σ_{ij} ≤ (K^{-1})_{ij}`
and `0 ≤ μ[q_j^3q_i] ≤ 3ν^{-2}(K^{-1})_{ij}`, and the weighted row sums of
`K^{-1}` (`slab_green_weighted_row`) give its exponential decay in the slab
distance, uniformly in `n`, `M` and `ε`.
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)

include hν hg in
/-- `0 ≤ (K^{-1})_{ij} ≤ (C+1)e^{-a·dist(i,j)}`. -/
theorem bare_green_decay (i j : I) :
    0 ≤ K⁻¹ i j ∧ K⁻¹ i j ≤ (slabGreenBound ν g+1)*Real.exp (-slabDecayRate ν g*slabDistance i j) := by
  refine ⟨bare_green_positive hν hg i j,?_⟩
  have green := slab_green_weighted_row hν hg (le_refl (0:ℝ)) (v:=(0 : Field n M)) (fun _ => le_rfl)
  have := separated_green hν hg slabDistance slab_distance_self (slab_decay_pos hν hg).le green i j
    (slabDistance i j) le_rfl
  have : (0:ℝ) ≤ if i=j then (1:ℝ) else 0 := by split_ifs <;> norm_num
  linarith

include hν hg he in
/-- **`Σ` is exponentially banded.** -/
theorem gibbs_cov_decay (i j : I) :
    0 ≤ gibbsCov n M ν g ε i j ∧
      gibbsCov n M ν g ε i j ≤ (slabGreenBound ν g+1)*Real.exp (-slabDecayRate ν g*slabDistance i j) := by
  obtain ⟨⟨a,b⟩,_⟩ := small_odd_green hν hg he i j
  exact ⟨a,b.trans (bare_green_decay hν hg i j).2⟩

include hν hg he in
/-- **`N_3` is exponentially banded.** -/
theorem gibbsN3_decay (i j : I) :
    0 ≤ gibbsN3 n M ν g ε i j ∧
      gibbsN3 n M ν g ε i j ≤ 3/ν^2*((slabGreenBound ν g+1)*Real.exp (-slabDecayRate ν g*slabDistance i j)) := by
  obtain ⟨_,⟨a,b⟩,_⟩ := small_odd_green hν hg he i j
  have sw : gibbsN3 n M ν g ε i j=positionMoment ν g ε i j 3 1 := by
    exact position_moment_swap ν g ε i j 3 1
  rw [sw]
  exact ⟨a,b.trans (mul_le_mul_of_nonneg_left (bare_green_decay hν hg i j).2 (by positivity))⟩

end
end SlabHeat3D
