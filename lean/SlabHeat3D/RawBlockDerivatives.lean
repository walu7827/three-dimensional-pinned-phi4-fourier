import SlabHeat3D.BlockProductDerivatives
import SlabHeat3D.VariationCost
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
local notation "W" => Set.Icc (0:ℝ) 1
variable {α δ : Type*} [DecidableEq α] [Fintype δ]

theorem raw_block_derivatives (b : Finset α) (hb : b.Nonempty) (a : α → J) :
    let f := rawCumulant ν g ε v b a
    TwiceAlong f (derivWithin f W) (iteratedDerivWithin 2 f W) := by
  obtain ⟨x,hx⟩ := hb
  exact twice_along_canonical (inserted_derivatives hν hg he hs
    (fun i => componentSite (a i)) (fun i z => energyChart 1 z (a i))
    (fun _ => raw_component_test _) b hx)

include hν hg in
theorem component_variation_cost {D : ℝ} (hd : 0≤D)
    (hle : 2*summedRankBase ν g D≤variationBase ν g) {b r : ℕ} (hb : b≤r+2) :
    componentRankCost ν g D b≤variationFactor ν g r^b := by
  have hn := summed_rank_base_nonneg hν hg hd
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul hle (pow_le_pow_left₀ (by positivity : (0:ℝ)≤b)
    (by exact_mod_cast hb) 13) (by positivity) (zero_le_one.trans (variation_base_one _ _))

include hν hg he in
theorem raw_block_order_cost {f : δ → ℝ → ℝ} {b r : ℕ} (hb : b≤r)
    (a : rawBlockSums ν g ε h b f) {k : ℕ} (hk : k≤2) :
    (∑ j,|iteratedDerivWithin k (f j) W h|)≤ε^k*variationFactor ν g r^(b+k) := by
  let E := max 4 (1+6*(1/ν^2))
  have d : 0≤E := le_trans (by norm_num : (0:ℝ)≤4) (le_max_left _ _)
  have c : 2*summedRankBase ν g 4≤variationBase ν g := by
    unfold variationBase
    exact (le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (abs_nonneg _)))
  have p : 2*summedRankBase ν g E≤variationBase ν g := by
    unfold variationBase E
    exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))
  interval_cases k
  · simp only [iteratedDerivWithin_zero,pow_zero,one_mul,Nat.add_zero]
    exact a.1.trans (component_variation_cost hν hg (by norm_num) c (by omega))
  · simp only [iteratedDerivWithin_one,pow_one]
    exact a.2.1.trans (mul_le_mul_of_nonneg_left
      (component_variation_cost hν hg d p (by omega)) he)
  · exact a.2.2.trans (mul_le_mul_of_nonneg_left
      (component_variation_cost hν hg d p (by omega)) (sq_nonneg ε))

end
end SlabHeat3D
