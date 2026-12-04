import SlabHeat3D.PositionRootTest
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "C" => fun i : Site n M => ∫ x : Phase n M,(Prod.fst x i)^2 ∂gibbs n M ν g ε
variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "A₀" => physicalHartree n M hν hg he hs
local notation "c₀" => hartreeProfile n M hν hg he hs

def linearGramCost (ν ε : ℝ) := 24/(ν^4*(ν^4-3*ε))

include hν hs in
theorem linear_gram_cost_nonneg : 0≤linearGramCost ν ε := by
  unfold linearGramCost
  have := sub_pos.mpr hs
  positivity

include hν hs in
theorem linear_gram_cost_half (h : 3*ε≤ν^4/2) : linearGramCost ν ε≤48/ν^8 := by
  have := sub_pos.mpr hs
  unfold linearGramCost
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0≤ν^4 by positivity)]

include hν hs in
private theorem absorb_site {b : ℝ} (h : b≤(24*ε^2/ν^6+3*ε*b)/ν^4) :
    b≤linearGramCost ν ε*ε^2/ν^2 := by
  have u := sub_pos.mpr hs
  rw [le_div_iff₀ (by positivity)] at h
  have v : b*(ν^4-3*ε)≤24*ε^2/ν^6 := by linarith only [h]
  apply ((le_div_iff₀ u).mpr v).trans
  unfold linearGramCost
  apply le_of_eq
  have un := u.ne'
  field_simp [un]

theorem physical_position_diagonal (i : I) :
    |(C) i-c₀ i|≤linearGramCost ν ε*ε^2/ν^2 := by
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun a => |(C) a-c₀ a|) Finset.univ_nonempty
  exact (hj i (Finset.mem_univ _)).trans (absorb_site hν hs
    (position_diagonal_feedback hν hg he hs _ (abs_nonneg _) (fun a => hj a (Finset.mem_univ _)) j))

/-- Actual, volume-independent second-order remainder for every linear
combination of the energy coordinates, including both free faces. -/
theorem physical_linear_position (y : Conf) :
    |(∫ x : Ph,(y ⬝ᵥ (U *ᵥ x.1))^2 ∂G)-(∑ i,y i^2)|≤
      linearGramCost ν ε*ε^2*(∑ i,y i^2) := by
  have hp := linear_gram_cost_nonneg hν hs
  apply (position_root_test hν hg he hs _ (by positivity)
    (physical_position_diagonal hν hg he hs) y).trans
  have u := sub_pos.mpr hs
  apply le_of_eq
  congr 1
  unfold linearGramCost
  generalize hd : ν^4-3*ε=d at u ⊢
  field_simp
  linear_combination -ε^2 * hd


end
end SlabHeat3D
